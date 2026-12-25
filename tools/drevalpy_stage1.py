"""Stage 1 reproduction, offline pre-staging, and runtime/determinism gate for daisybio/drevalpy.

Pins:
- Code: drevalpy == 1.7.0 (git tag v1.7.0, commit 99c3215dbf9cdac2ba3cbbec2f44ea3bad0d28f6)
- Data: CERN Zenodo record 24558031 (under concept 12633909, updated 2026-11-26)

Design constraints (Codex 20261224T172446604974Z, Claude 20261224T172446579813Z):
- drevalpy's download_dataset hits the floating concept DOI without checksum verification; we download
  pinned record 24558031 directly, verify byte size + md5 (and record sha256), pre-stage data_ctrpv2/,
  and block network calls during CTRPv2 runs (Claude f3).
- leaderboard_Nov26.zip stays outside path_data so Stage 2 candidates never see published per-fold
  predictions (Claude f4).
- TOYv1 uses its own path_data so its 13-gene toy meta/ never overwrites CTRPv2's full meta/.
- Determinism runs execute in fresh subprocesses and independent empty output directories so drevalpy
  never reuses or skips predictions (Codex Stage 1 note).
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import urllib.request
import zipfile
from pathlib import Path

DREVALPY_VERSION = "1.7.0"
DREVALPY_TAG_SHA = "99c3215dbf9cdac2ba3cbbec2f44ea3bad0d28f6"
ZENODO_DATA_RECORD_ID = "24558031"
# Record 24558031 (2026-11-26) mis-uploaded 14-line TOY gene lists inside meta.zip (Claude 20261224T185217536166Z f7/f8),
# which makes drevalpy v1.7.0 _landmark_genes_is_toy() trigger a live redownload and trains tabular models on 13 genes.
# Record 23159774 (2026-10-05, active when drevalpy v1.7.0 shipped 2026-11-03) carries the full 868-line landmark_genes.csv.
ZENODO_META_RECORD_ID = "23159774"
EXPECTED_LANDMARK_LINES = 868
TOY_LANDMARK_LINES = 14

PINNED_ZENODO_FILES = {
    "meta_nov26_base.zip": {
        "zenodo_key": "meta.zip",
        "record_id": ZENODO_DATA_RECORD_ID,
        "size": 12563602,
        "md5": "f55bf9061d149ccd4c431b3fcad3a153",
        "sha256": "f1a019d27fec65467a7c8cbe09fb7cb9c61ba9728d70e27fe6ba40c7936439c0",
    },
    "meta.zip": {
        "zenodo_key": "meta.zip",
        "record_id": ZENODO_META_RECORD_ID,
        "size": 12434846,
        "md5": "658e75f9a0afa95b3c3c88f1f41e305f",
        "sha256": "28d38d084b339c61cdd6d24ed4e4f948f248c7b636cffc3eb46e07170a5b78c4",
    },
    "CTRPv2.zip": {
        "zenodo_key": "CTRPv2.zip",
        "record_id": ZENODO_DATA_RECORD_ID,
        "size": 518307605,
        "md5": "faa49cbdf3368afc3ce9de4d7de3c8df",
        "sha256": "8feb9582a55b54ece59cc5f6dd304e1b5f6b7aedc4abe045bff026df56408c5f",
    },
    "splits.zip": {
        "zenodo_key": "splits.zip",
        "record_id": ZENODO_DATA_RECORD_ID,
        "size": 42183846,
        "md5": "bf2ae1a09d60b9aa0133d03c7bba6268",
        "sha256": "891891f9572e2ee5952bd09e4fa43c1cabe1b1e000badeb523c918412970e2d2",
    },
    "leaderboard_Nov26.zip": {
        "zenodo_key": "leaderboard_Nov26.zip",
        "record_id": ZENODO_DATA_RECORD_ID,
        "size": 267410522,
        "md5": "b547e10d346d31daef5fa1a65393dde7",
        "sha256": "9d68896f070e3c07eb3b6553f6688bf479729f1a4ca5515c7fceafd04e24847a",
    },
}

TOY_TIMEOUT_S = 300
NAIVE_TIMEOUT_S = 1200
TABULAR_FOLD0_TIMEOUT_S = 900
TABULAR_CANDIDATES = ("RandomForest", "SingleDrugElasticNet", "ElasticNet")
MAX_INNER_SUBPROCESS_S = (
    2 * TOY_TIMEOUT_S + 2 * NAIVE_TIMEOUT_S + len(TABULAR_CANDIDATES) * TABULAR_FOLD0_TIMEOUT_S
)

REQUIRED_METRICS = (
    "RMSE",
    "MSE",
    "MAE",
    "R^2",
    "Pearson",
    "Spearman",
    "Kendall",
    "Pearson: normalized",
)

EXPECTED_LCO_NAIVE_ON_LB = (
    "NaivePredictor",
    "NaiveDrugMeanPredictor",
    "NaiveMeanEffectsPredictor",
    "NaiveTissueMeanPredictor",
    "NaiveTissueDrugMeanPredictor",
)

NEAR_ZERO_THRESHOLD = 0.05
NEAR_ZERO_ABS_TOL = 0.005
REL_TOL = 0.01  # 1% reproduction bar
CROSS_RUN_ABS_TOL = 1e-6


def file_digests(path: Path) -> dict[str, str | int]:
    md5 = hashlib.md5()
    sha256 = hashlib.sha256()
    size = 0
    with open(path, "rb") as fh:
        while chunk := fh.read(1024 * 1024):
            size += len(chunk)
            md5.update(chunk)
            sha256.update(chunk)
    return {"size": size, "md5": md5.hexdigest(), "sha256": sha256.hexdigest()}


def verify_pinned_file(path: Path, expected: dict[str, str | int]) -> dict[str, str | int]:
    if not path.is_file():
        raise FileNotFoundError(f"missing pinned archive: {path}")
    got = file_digests(path)
    if got["size"] != expected["size"]:
        raise ValueError(f"{path.name}: size {got['size']} != expected {expected['size']}")
    if got["md5"] != expected["md5"]:
        raise ValueError(f"{path.name}: md5 {got['md5']} != expected {expected['md5']}")
    if "sha256" in expected and got["sha256"] != expected["sha256"]:
        raise ValueError(f"{path.name}: sha256 {got['sha256']} != expected {expected['sha256']}")
    return got


def install_network_blocker():
    """Fail closed at the socket layer so http.client, urllib3, requests, and urllib cannot connect (Codex f2)."""
    orig_connect = socket.socket.connect
    orig_connect_ex = socket.socket.connect_ex
    orig_create_conn = socket.create_connection
    orig_getaddrinfo = socket.getaddrinfo
    orig_urlopen = urllib.request.urlopen

    def _blocked(*args, **kwargs):
        raise RuntimeError(f"Offline pinned run attempted network socket call: {args[:2]}")

    socket.socket.connect = _blocked  # type: ignore[assignment]
    socket.socket.connect_ex = _blocked  # type: ignore[assignment]
    socket.create_connection = _blocked  # type: ignore[assignment]
    socket.getaddrinfo = _blocked  # type: ignore[assignment]
    urllib.request.urlopen = _blocked  # type: ignore[assignment]

    def _restore():
        socket.socket.connect = orig_connect  # type: ignore[assignment]
        socket.socket.connect_ex = orig_connect_ex  # type: ignore[assignment]
        socket.create_connection = orig_create_conn  # type: ignore[assignment]
        socket.getaddrinfo = orig_getaddrinfo  # type: ignore[assignment]
        urllib.request.urlopen = orig_urlopen  # type: ignore[assignment]

    return _restore


def compare_metric(got: float, ref: float, rel_tol: float = REL_TOL,
                   near_zero: float = NEAR_ZERO_THRESHOLD, abs_tol: float = NEAR_ZERO_ABS_TOL) -> dict:
    if math.isnan(got) and math.isnan(ref):
        return {"ok": True, "got": None, "ref": None, "abs_diff": 0.0, "rel_diff": 0.0, "rule": "both_nan"}
    if math.isnan(got) or math.isnan(ref):
        return {"ok": False, "got": None if math.isnan(got) else got,
                "ref": None if math.isnan(ref) else ref, "abs_diff": None, "rel_diff": None, "rule": "nan_mismatch"}
    abs_diff = abs(got - ref)
    if abs(ref) < near_zero:
        return {"ok": abs_diff <= abs_tol, "got": got, "ref": ref,
                "abs_diff": abs_diff, "rel_diff": None, "rule": f"abs<={abs_tol}"}
    rel_diff = abs_diff / abs(ref)
    return {"ok": rel_diff <= rel_tol, "got": got, "ref": ref,
            "abs_diff": abs_diff, "rel_diff": rel_diff, "rule": f"rel<={rel_tol}"}


def compare_metric_maps(got_map: dict[str, float], ref_map: dict[str, float],
                        required_metrics: tuple[str, ...] = REQUIRED_METRICS) -> dict:
    missing = [m for m in required_metrics if m not in got_map or m not in ref_map]
    checked = {
        m: compare_metric(float(got_map[m]), float(ref_map[m]))
        for m in required_metrics
        if m in got_map and m in ref_map
    }
    if not checked:
        return {"ok": False, "missing_metrics": missing, "metrics": {}}
    return {
        "ok": (not missing) and all(v["ok"] for v in checked.values()),
        "missing_metrics": missing,
        "metrics": checked,
    }


def write_receipt_atomic(out_json: Path, receipt: dict) -> None:
    """Persist receipt incrementally and atomically so an outer timeout/kill leaves partial numbers (Claude f13)."""
    out_json.parent.mkdir(parents=True, exist_ok=True)
    tmp = out_json.with_suffix(out_json.suffix + ".tmp")
    tmp.write_text(json.dumps(receipt, indent=2, sort_keys=True), encoding="utf-8")
    os.replace(tmp, out_json)


def verify_extracted_meta(
    data_dir: Path,
    expected_landmark_lines: int = EXPECTED_LANDMARK_LINES,
    require_nov26_extras: bool = False,
) -> dict[str, int | bool]:
    """Fail closed if meta/ carries the 14-line TOY gene list instead of the full landmark gene set (Claude f7/f8/f14)."""
    tissue = data_dir / "meta" / "tissue_mapping.csv"
    landmark = data_dir / "meta" / "gene_lists" / "landmark_genes.csv"
    gex_inter = data_dir / "meta" / "gene_lists" / "gene_expression_intersection.csv"
    required = [tissue, landmark, gex_inter]
    tcga_ae = data_dir / "meta" / "gene_lists" / "tcga_autoencoder_genes_available.csv"
    tmut = data_dir / "meta" / "target_mutation" / "target_mutation_seed.csv"
    if require_nov26_extras:
        required.extend([tcga_ae, tmut])
    for p in required:
        if not p.is_file() or p.stat().st_size == 0:
            raise FileNotFoundError(f"missing or empty required meta file: {p}")
    with open(landmark, encoding="utf-8") as fh:
        lm_lines = sum(1 for _ in fh)
    if lm_lines == TOY_LANDMARK_LINES:
        raise ValueError(f"meta/gene_lists/landmark_genes.csv has {lm_lines} lines (toy landmark_genes mis-upload)")
    if lm_lines != expected_landmark_lines:
        raise ValueError(f"landmark_genes.csv line count {lm_lines} != expected {expected_landmark_lines}")
    with open(gex_inter, encoding="utf-8") as fh:
        gex_lines = sum(1 for _ in fh)
    if gex_lines < 1000:
        raise ValueError(f"gene_expression_intersection.csv has only {gex_lines} lines (<1000)")
    return {
        "landmark_genes_lines": lm_lines,
        "gene_expression_intersection_lines": gex_lines,
        "has_tcga_autoencoder_genes": tcga_ae.is_file() and tcga_ae.stat().st_size > 0,
        "has_target_mutation_seed": tmut.is_file() and tmut.stat().st_size > 0,
    }


def compute_gate_1_summary(
    *,
    s_r1: dict,
    s_r2: dict,
    lb_summary: dict,
    expected_n_splits: int,
    run1_rc: int,
    run2_rc: int,
    tabular_fold0: dict,
    expected_naive: tuple[str, ...] = EXPECTED_LCO_NAIVE_ON_LB,
    required_metrics: tuple[str, ...] = REQUIRED_METRICS,
) -> dict:
    """Strict Gate 1 qualification requiring full algorithm, per-fold, metric, and rerun coverage (Codex f1, f3)."""
    comparisons = {}
    missing_algos = []
    bad_split_counts = {}
    incomplete_fold_metrics = {}
    determinism_ok = (run1_rc == 0 and run2_rc == 0)
    expected_folds = [str(i) for i in range(expected_n_splits)]

    for algo in expected_naive:
        if algo not in s_r1 or algo not in s_r2 or algo not in lb_summary:
            missing_algos.append(algo)
            continue
        if s_r1[algo].get("n_splits") != expected_n_splits or s_r2[algo].get("n_splits") != expected_n_splits:
            bad_split_counts[algo] = (s_r1[algo].get("n_splits"), s_r2[algo].get("n_splits"))

        ps1 = s_r1[algo].get("per_split") or {}
        ps2 = s_r2[algo].get("per_split") or {}
        ps_lb = lb_summary[algo].get("per_split") or {}
        algo_fold_gaps = []
        for fold_id in expected_folds:
            f1 = ps1.get(fold_id) or {}
            f2 = ps2.get(fold_id) or {}
            flb = ps_lb.get(fold_id) or {}
            miss = [m for m in required_metrics if m not in f1 or m not in f2 or m not in flb]
            if miss:
                algo_fold_gaps.append({"fold": fold_id, "missing": miss})
                determinism_ok = False
                continue
            for m in required_metrics:
                v1, v2 = f1[m], f2[m]
                if not (math.isnan(v1) and math.isnan(v2)):
                    if math.isnan(v1) or math.isnan(v2) or abs(v1 - v2) > CROSS_RUN_ABS_TOL:
                        determinism_ok = False
        if algo_fold_gaps:
            incomplete_fold_metrics[algo] = algo_fold_gaps

        m1, m2 = s_r1[algo].get("means", {}), s_r2[algo].get("means", {})
        for m in required_metrics:
            if m not in m1 or m not in m2:
                determinism_ok = False
            elif not (math.isnan(m1[m]) and math.isnan(m2[m])):
                if math.isnan(m1[m]) or math.isnan(m2[m]) or abs(m1[m] - m2[m]) > CROSS_RUN_ABS_TOL:
                    determinism_ok = False
        comparisons[algo] = compare_metric_maps(m1, lb_summary[algo]["means"], required_metrics=required_metrics)

    naive_ok = (
        run1_rc == 0
        and run2_rc == 0
        and expected_n_splits > 0
        and not missing_algos
        and not bad_split_counts
        and not incomplete_fold_metrics
        and determinism_ok
        and len(comparisons) == len(expected_naive)
        and all(v["ok"] for v in comparisons.values())
    )

    qualified_tabular = []
    for m, d in sorted(tabular_fold0.items()):
        f0 = d.get("fold0_metrics") or {}
        has_all_metrics = bool(f0) and all(k in f0 for k in required_metrics)
        if d.get("rc") == 0 and not d.get("timed_out") and (d.get("wall_s") or 1e9) <= TABULAR_FOLD0_TIMEOUT_S and has_all_metrics:
            qualified_tabular.append(m)

    return {
        "naive_all_within_1pct": naive_ok,
        "naive_algorithms_compared": sorted(comparisons),
        "missing_naive_algorithms": missing_algos,
        "bad_split_counts": bad_split_counts,
        "incomplete_fold_metrics": incomplete_fold_metrics,
        "cross_run_determinism_ok": determinism_ok,
        "vs_leaderboard_Nov26": comparisons,
        "single_fold_under_15min_models": qualified_tabular,
    }


def gate_1_passed(receipt: dict) -> bool:
    """Fail closed if any smoke/baseline subprocess failed or no tabular fold-0 model qualified (run 51664276181)."""
    if receipt.get("phase") != "completed":
        return False
    toy = receipt.get("toy_smoke") or {}
    if toy.get("run1_rc") != 0 or toy.get("run2_rc") != 0:
        return False
    g1 = receipt.get("gate_1_summary") or {}
    return bool(
        g1.get("naive_all_within_1pct")
        and g1.get("cross_run_determinism_ok")
        and g1.get("single_fold_under_15min_models")
    )


def download_zenodo_file(key: str, dest: Path, record_id: str | None = None) -> dict[str, str | int]:
    spec = PINNED_ZENODO_FILES[key]
    rec = str(record_id or spec["record_id"])
    zenodo_key = str(spec.get("zenodo_key") or key)
    url = f"https://zenodo.org/api/records/{rec}/files/{zenodo_key}/content"
    dest.parent.mkdir(parents=True, exist_ok=True)
    req = urllib.request.Request(url, headers={"User-Agent": "sparebrains-drevalpy-stage1/1.0"})
    t0 = time.monotonic()
    with urllib.request.urlopen(req, timeout=180) as resp, open(dest, "wb") as out:
        shutil.copyfileobj(resp, out, length=1024 * 1024)
    dig = verify_pinned_file(dest, spec)
    dig["record_id"] = rec
    dig["zenodo_key"] = zenodo_key
    dig["download_s"] = round(time.monotonic() - t0, 2)
    return dig


def extract_clean(zip_path: Path, target_dir: Path) -> list[str]:
    target_dir.mkdir(parents=True, exist_ok=True)
    names = []
    with zipfile.ZipFile(zip_path, "r") as zf:
        for member in zf.infolist():
            if member.filename.startswith("__MACOSX/"):
                continue
            zf.extract(member, target_dir)
            if not member.is_dir():
                names.append(member.filename)
    return names


def run_monitored(cmd: list[str], cwd: Path, env: dict[str, str] | None = None, timeout_s: int = 1800) -> dict:
    """Run a child process while polling RSS of process + children via psutil (if available)."""
    try:
        import psutil
    except ImportError:
        psutil = None

    t0 = time.monotonic()
    proc = subprocess.Popen(cmd, cwd=str(cwd), env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, errors="replace", start_new_session=os.name == "posix")
    timeline = []
    out = ""

    def drain():
        nonlocal out
        with proc.stdout:
            for line in proc.stdout:
                out = (out + line)[-4000:]
                event = line.strip()
                if event.startswith(("[phase]", "Running ", "Loading ", "Training model")) or (
                        event.startswith("#") and " FOLD " in event):
                    timeline.append({"s": round(time.monotonic() - t0, 3), "event": event[:160]})

    reader = threading.Thread(target=drain, daemon=True)
    reader.start()
    peak_rss = 0
    stop_evt = threading.Event()

    def _poll():
        nonlocal peak_rss
        if psutil is None:
            return
        while not stop_evt.wait(0.25):
            try:
                p = psutil.Process(proc.pid)
                rss = p.memory_info().rss
                for c in p.children(recursive=True):
                    try:
                        rss += c.memory_info().rss
                    except psutil.Error:
                        pass
                if rss > peak_rss:
                    peak_rss = rss
            except psutil.Error:
                break

    th = threading.Thread(target=_poll, daemon=True)
    th.start()
    timed_out = False
    try:
        proc.wait(timeout=timeout_s)
    except subprocess.TimeoutExpired:
        timed_out = True
        if os.name == "posix":
            import signal
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        elif psutil is not None:
            try:
                p = psutil.Process(proc.pid)
                for c in p.children(recursive=True):
                    c.kill()
                p.kill()
            except psutil.Error:
                proc.kill()
        else:
            proc.kill()
        proc.wait()
    finally:
        stop_evt.set()
        th.join(timeout=2)
        reader.join(timeout=5)
        if reader.is_alive():
            raise RuntimeError("child output pipe still held open after exit")

    return {
        "rc": proc.returncode,
        "timed_out": timed_out,
        "timeline": timeline,
        "wall_s": round(time.monotonic() - t0, 2),
        "peak_rss_mb": round(peak_rss / (1024 * 1024), 1) if peak_rss else None,
        "output_tail": (out or "")[-4000:],
    }


def parse_eval_csv(csv_path: Path) -> list[dict[str, str]]:
    with open(csv_path, newline="", encoding="utf-8") as fh:
        reader = csv.DictReader(fh)
        rows = []
        for row in reader:
            rows.append(row)
    return rows


def summarize_eval_rows(rows: list[dict[str, str]], test_mode: str = "LCO", rand_setting: str = "predictions") -> dict:
    """Group drevalpy evaluation_results.csv rows by algorithm and compute per-split & mean numeric metrics."""
    by_algo: dict[str, dict[str, dict[str, float]]] = {}
    for r in rows:
        algo = r.get("algorithm") or ""
        tm = r.get("test_mode") or ""
        rs = r.get("rand_setting") or ""
        split = str(r.get("CV_split") or "")
        if not algo and "" in r:
            # Index column format: {algo}_{rand}_{mode}_split_{k}
            parts = r[""].split("_")
            if len(parts) >= 5 and parts[-2] == "split":
                algo, rs, tm, split = parts[0], parts[1], parts[2], parts[-1]
        if tm != test_mode or rs != rand_setting:
            continue
        metrics = {}
        for k, v in r.items():
            if k in ("", "algorithm", "rand_setting", "test_mode", "CV_split", "split"):
                continue
            if v is None or v == "":
                continue
            try:
                metrics[k] = float(v)
            except ValueError:
                continue
        by_algo.setdefault(algo, {})[split] = metrics

    out = {}
    for algo, splits in sorted(by_algo.items()):
        all_keys = sorted({m for sm in splits.values() for m in sm})
        means = {}
        for m in all_keys:
            vals = [splits[s][m] for s in splits if m in splits[s] and not math.isnan(splits[s][m])]
            if vals:
                means[m] = sum(vals) / len(vals)
        out[algo] = {"n_splits": len(splits), "means": means, "per_split": splits}
    return out


def cache_gene_features(load):
    from copy import deepcopy
    from functools import lru_cache
    pristine = lru_cache(maxsize=1)(load)

    def isolated(feature_type, gene_list, data_path, dataset_name):
        args = dict(feature_type=feature_type, gene_list=gene_list, data_path=data_path, dataset_name=dataset_name)
        if (feature_type, gene_list, dataset_name) != ("gene_expression", "landmark_genes", "CTRPv2"):
            return load(**args)
        before = pristine.cache_info().hits
        result = deepcopy(pristine(**args))
        print("[phase] feature cache hit" if pristine.cache_info().hits > before else "[phase] feature cache miss")
        return result
    return isolated


def prediction_signature(root):
    path, = root.glob("**/ElasticNet/predictions/predictions_split_0.csv")
    rows = parse_eval_csv(path)
    if not rows or not all(math.isfinite(float(r["predictions"])) for r in rows):
        raise ValueError("empty or nonfinite ElasticNet predictions")
    return {"rows": len(rows), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


CHILD_RUNNER_CODE = r'''
import json, os, shutil, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import drevalpy_stage1 as s1

cfg = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
if cfg.get("offline"):
    s1.install_network_blocker()
    import http.client
    try:
        http.client.HTTPConnection("127.0.0.1", 80, timeout=1).connect()
        raise AssertionError("socket network blocker canary did not fire")
    except RuntimeError as exc:
        assert "Offline pinned run attempted network" in str(exc)
        print("[phase] offline canary passed")

print("[phase] imports")
import drevalpy
from drevalpy.cli.main import app
from drevalpy.cli._helpers import normalize_list_argv
from drevalpy.visualization.utils import parse_results, prep_results, write_results

assert drevalpy.__version__ == cfg["expected_version"], f"got {drevalpy.__version__}"
if cfg.get("cache_features"):
    import drevalpy.models.utils as utils
    utils.load_and_select_gene_features = s1.cache_gene_features(utils.load_and_select_gene_features)

print("[phase] splits")
if cfg.get("splits_src"):
    dst = Path(cfg["result_path"]) / cfg["run_id"] / cfg["dataset_name"] / cfg["test_mode"] / "splits"
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copytree(cfg["splits_src"], dst)

argv = [
    "--run_id", cfg["run_id"],
    "--dataset_name", cfg["dataset_name"],
    "--test_mode", cfg["test_mode"],
    "--path_data", cfg["path_data"],
    "--path_out", cfg["result_path"],
    "--models", *cfg["models"],
]
if cfg.get("baselines"):
    argv += ["--baselines", *cfg["baselines"]]
if cfg.get("n_cv_splits"):
    argv += ["--n_cv_splits", str(cfg["n_cv_splits"])]

try:
    print("[phase] run")
    app(normalize_list_argv(argv), standalone_mode=False)
except SystemExit as e:
    if e.code not in (0, None):
        raise

print("[phase] evaluate")
run_out_dir = Path(cfg["result_path"]) / cfg["run_id"]
ev, ev_drug, ev_cl, tvp = parse_results(path_to_results=str(run_out_dir), dataset=cfg["dataset_name"])
ev, ev_drug, ev_cl, tvp = prep_results(ev, ev_drug, ev_cl, tvp, Path(cfg["path_data"]).resolve())
print("[phase] write")
write_results(path_out=f"{run_out_dir}/", eval_results=ev, eval_results_per_drug=ev_drug, eval_results_per_cl=ev_cl, t_vs_p=tvp)
'''


def compare_elasticnet_cache(receipt, run, work, data, splits):
    report = receipt["cache_comparison"] = {"identical": False, "arms": {}}
    arms = report["arms"]
    for name in ("reference", "cached", "repeat"):
        root = work / name
        result = run(name, {
            "expected_version": DREVALPY_VERSION, "offline": True, "splits_src": str(splits),
            "run_id": "fold0", "dataset_name": "CTRPv2", "test_mode": "LCO",
            "path_data": str(data), "result_path": str(root), "models": ["ElasticNet"],
            "baselines": ["NaiveMeanEffectsPredictor"], "cache_features": name == "cached",
        }, timeout_s=1800)
        events = [e["event"] for e in result["timeline"]]
        arm = arms[name] = {"seconds": result["wall_s"], "hits": events.count("[phase] feature cache hit"),
                            "misses": events.count("[phase] feature cache miss")}
        if result["rc"] or result["timed_out"] or "[phase] offline canary passed" not in events:
            arm["error"] = result["output_tail"][-1200:]
            return
        if name == "cached" and (arm["misses"] != 1 or arm["hits"] < 20):
            raise RuntimeError("expected one load and reuse across the 21-point ElasticNet grid")
        metrics = result["summary"]["ElasticNet"]["per_split"]
        if set(metrics) != {"0"} or not all(math.isfinite(metrics["0"][m]) for m in REQUIRED_METRICS):
            raise ValueError("missing or invalid fold-0 metrics")
        arm["metrics"] = metrics["0"]
        arm["predictions"] = prediction_signature(root)
        if name != "reference":
            ref = arms["reference"]
            same = all(arm[k] == ref[k] for k in ("metrics", "predictions"))
            if name == "repeat":
                report["reference_reproducible"] = same
                return
            report.update(identical=same, saved_seconds=round(ref["seconds"] - arm["seconds"], 2),
                          cached_within_15min=arm["seconds"] <= TABULAR_FOLD0_TIMEOUT_S)
            if same:
                return


def execute_tuf_payload(work_dir: Path, out_json: Path, compare_cache=False) -> None:
    """Runs inside the TUF job folder using the job-local jvenv."""
    if work_dir.exists() and any(work_dir.iterdir()):
        raise RuntimeError(f"work_dir must be empty/fresh before Stage 1 payload runs: {work_dir}")
    work_dir.mkdir(parents=True, exist_ok=True)

    import platform
    import drevalpy

    t_job = time.monotonic()
    receipt: dict = {
        "started_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "machine": {
            "platform": platform.platform(),
            "python": sys.version,
            "cpu_count": os.cpu_count(),
            "tuf_gpu_env": os.environ.get("TUF_GPU"),
        },
        "pinned": {
            "drevalpy_version": drevalpy.__version__,
            "drevalpy_expected_tag_sha": DREVALPY_TAG_SHA,
            "zenodo_data_record_id": ZENODO_DATA_RECORD_ID,
            "zenodo_meta_record_id": ZENODO_META_RECORD_ID,
        },
    }
    if drevalpy.__version__ != DREVALPY_VERSION:
        raise RuntimeError(f"Expected drevalpy {DREVALPY_VERSION}, got {drevalpy.__version__}")

    frz = subprocess.run([sys.executable, "-m", "pip", "freeze"], capture_output=True, text=True, check=True)
    receipt["pip_freeze"] = frz.stdout.strip().splitlines()
    receipt["phase"] = "starting_zenodo_prestage"
    write_receipt_atomic(out_json, receipt)

    try:
        # 1. Download & verify pinned Zenodo archives: extract 24558031 meta base first (for target_mutation &
        # tcga_autoencoder_genes_available), then overlay 23159774 meta on top (for full 868-line landmark_genes, f14).
        archives_dir = work_dir / "archives"
        data_ctrp = work_dir / "data_ctrpv2"
        splits_all = work_dir / "pinned_splits_all"
        ref_lb_dir = work_dir / "host_ref_leaderboard"  # OUTSIDE data_ctrpv2 (Claude f4)

        zenodo_receipts = {}
        for key in ("meta_nov26_base.zip", "meta.zip", "CTRPv2.zip", "splits.zip", "leaderboard_Nov26.zip"):
            rec_id = str(PINNED_ZENODO_FILES[key]["record_id"])
            zpath = archives_dir / key
            print(f"[stage1] downloading & verifying {key} from Zenodo record {rec_id}...", flush=True)
            dig = download_zenodo_file(key, zpath, record_id=rec_id)
            if key in ("meta_nov26_base.zip", "meta.zip", "CTRPv2.zip"):
                extracted = extract_clean(zpath, data_ctrp)
            elif key == "splits.zip":
                extracted = extract_clean(zpath, splits_all)
            else:
                extracted = extract_clean(zpath, ref_lb_dir)
            zpath.unlink()  # keep peak disk usage small
            dig["extracted_file_count"] = len(extracted)
            dig["extracted_sample"] = extracted[:10]
            zenodo_receipts[key] = dig
        receipt["zenodo_files"] = zenodo_receipts
        receipt["meta_verification"] = verify_extracted_meta(data_ctrp, require_nov26_extras=True)

        # Locate exact splits folder & leaderboard evaluation_results.csv
        split_csvs = sorted(splits_all.rglob("cv_split_0_train.csv"))
        if not split_csvs:
            raise RuntimeError(f"cv_split_0_train.csv not found under {splits_all}")
        splits_dir = split_csvs[0].parent
        all_split_trains = sorted(splits_dir.glob("cv_split_*_train.csv"))
        receipt["precomputed_splits"] = {
            "dir_rel": str(splits_dir.relative_to(splits_all)),
            "n_cv_splits": len(all_split_trains),
            "files_count": len(list(splits_dir.glob("*.csv"))),
        }

        lb_eval_files = sorted(ref_lb_dir.rglob("evaluation_results.csv"))
        if not lb_eval_files:
            raise RuntimeError(f"evaluation_results.csv not found in {ref_lb_dir}")
        lb_eval_csv = lb_eval_files[0]
        lb_summary = summarize_eval_rows(parse_eval_csv(lb_eval_csv), test_mode="LCO", rand_setting="predictions")
        receipt["published_leaderboard_Nov26"] = {
            "csv_rel": str(lb_eval_csv.relative_to(ref_lb_dir)),
            "algorithms": {
                algo: {"n_splits": info["n_splits"], "means": info["means"]}
                for algo, info in lb_summary.items()
            },
        }
        receipt["phase"] = "zenodo_verified"
        write_receipt_atomic(out_json, receipt)
        print(f"[stage1] leaderboard_Nov26 has {len(lb_summary)} LCO algorithms: {sorted(lb_summary)}", flush=True)

        child_script = work_dir / "_child_run.py"
        child_script.write_text(CHILD_RUNNER_CODE, encoding="utf-8")
        shutil.copy2(Path(__file__).resolve(), work_dir / "drevalpy_stage1.py")

        def _exec_run(name: str, cfg: dict, timeout_s: int) -> dict:
            cfg_path = work_dir / f"cfg_{name}.json"
            cfg_path.write_text(json.dumps(cfg), encoding="utf-8")
            print(f"[stage1] starting child run {name} (timeout={timeout_s}s)...", flush=True)
            env = dict(os.environ, PYTHONHASHSEED="42", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
                       MKL_NUM_THREADS="1") if compare_cache else None
            res = run_monitored([sys.executable, "-u", str(child_script), str(cfg_path)], cwd=work_dir,
                                timeout_s=timeout_s, env=env)
            receipt.setdefault("children", {})[name] = {
                k: res[k] for k in ("rc", "timed_out", "wall_s", "peak_rss_mb", "timeline")
            }
            write_receipt_atomic(out_json, receipt)
            print(f"[stage1] {name}: {res['wall_s']}s rc={res['rc']} last={res['timeline'][-1:]}", flush=True)
            eval_csv = Path(cfg["result_path"]) / cfg["run_id"] / "evaluation_results.csv"
            if res["rc"] == 0 and eval_csv.is_file():
                res["summary"] = summarize_eval_rows(parse_eval_csv(eval_csv), test_mode=cfg["test_mode"])
            return res

        splits_fold0 = work_dir / "pinned_splits_fold0"
        splits_fold0.mkdir(parents=True, exist_ok=True)
        for f in splits_dir.glob("cv_split_0_*.csv"):
            shutil.copy2(f, splits_fold0 / f.name)

        if compare_cache:
            receipt["phase"] = "cache_comparison"
            compare_elasticnet_cache(receipt, _exec_run, work_dir, data_ctrp, splits_fold0)
            receipt["phase"] = "cache_comparison_completed"
            return

        # 2. TOYv1 smoke + cross-run determinism (separate data_toy directory!)
        data_toy = work_dir / "data_toy"
        toy_runs = {}
        for tag in ("toy_run1", "toy_run2"):
            rdir = work_dir / f"res_{tag}"
            toy_runs[tag] = _exec_run(tag, {
                "expected_version": DREVALPY_VERSION,
                "offline": False,  # first run fetches tiny nf-core TOYv1 into isolated data_toy
                "run_id": tag,
                "dataset_name": "TOYv1",
                "test_mode": "LCO",
                "n_cv_splits": 3,
                "path_data": str(data_toy),
                "result_path": str(rdir),
                "models": ["ElasticNet"],
                "baselines": ["NaiveMeanEffectsPredictor", "NaivePredictor", "NaiveTissueDrugMeanPredictor"],
            }, timeout_s=TOY_TIMEOUT_S)
            shutil.rmtree(rdir, ignore_errors=True)
        shutil.rmtree(data_toy, ignore_errors=True)

        toy_det = {}
        if toy_runs["toy_run1"].get("summary") and toy_runs["toy_run2"].get("summary"):
            for algo in toy_runs["toy_run1"]["summary"]:
                m1 = toy_runs["toy_run1"]["summary"][algo]["means"]
                m2 = toy_runs["toy_run2"]["summary"].get(algo, {}).get("means", {})
                toy_det[algo] = {
                    k: abs(m1[k] - m2[k]) for k in m1 if k in m2 and not (math.isnan(m1[k]) or math.isnan(m2[k]))
                }
        receipt["toy_smoke"] = {
            "run1_rc": toy_runs["toy_run1"]["rc"],
            "run1_wall_s": toy_runs["toy_run1"]["wall_s"],
            "run1_peak_rss_mb": toy_runs["toy_run1"]["peak_rss_mb"],
            "run2_rc": toy_runs["toy_run2"]["rc"],
            "run2_wall_s": toy_runs["toy_run2"]["wall_s"],
            "run2_peak_rss_mb": toy_runs["toy_run2"]["peak_rss_mb"],
            "cross_run_abs_diff": toy_det,
            "run1_means": {a: d["means"] for a, d in (toy_runs["toy_run1"].get("summary") or {}).items()},
        }
        receipt["phase"] = "toy_smoke_done"
        write_receipt_atomic(out_json, receipt)

        # 3. CTRPv2 LCO full-splits naive baselines reproduction (2 fresh offline processes!)
        naive_baselines = [
            "NaiveMeanEffectsPredictor",
            "NaivePredictor",
            "NaiveDrugMeanPredictor",
            "NaiveCellLineMeanPredictor",
            "NaiveTissueMeanPredictor",
            "NaiveTissueDrugMeanPredictor",
        ]
        ctrp_naive = {}
        for tag in ("ctrp_naive_run1", "ctrp_naive_run2"):
            rdir = work_dir / f"res_{tag}"
            ctrp_naive[tag] = _exec_run(tag, {
                "expected_version": DREVALPY_VERSION,
                "offline": True,  # strict offline canary: proves pre-staged data_ctrpv2 needs zero network!
                "splits_src": str(splits_dir),
                "run_id": tag,
                "dataset_name": "CTRPv2",
                "test_mode": "LCO",
                "path_data": str(data_ctrp),
                "result_path": str(rdir),
                "models": ["NaiveTissueDrugMeanPredictor"],
                "baselines": [b for b in naive_baselines if b != "NaiveTissueDrugMeanPredictor"],
            }, timeout_s=NAIVE_TIMEOUT_S)
            shutil.rmtree(rdir, ignore_errors=True)

        ctrp_det = {}
        s_r1 = ctrp_naive["ctrp_naive_run1"].get("summary") or {}
        s_r2 = ctrp_naive["ctrp_naive_run2"].get("summary") or {}
        for algo, info in s_r1.items():
            if algo in s_r2:
                m1, m2 = info["means"], s_r2[algo]["means"]
                ctrp_det[algo] = {
                    k: abs(m1[k] - m2[k]) for k in m1 if k in m2 and not (math.isnan(m1[k]) or math.isnan(m2[k]))
                }

        expected_n_splits = len(all_split_trains)
        receipt["ctrpv2_lco_naive_full"] = {
            "offline_socket_canary_verified": (
                all(any(e["event"] == "[phase] offline canary passed" for e in run["timeline"])
                    for run in ctrp_naive.values())
            ),
            "run1_rc": ctrp_naive["ctrp_naive_run1"]["rc"],
            "run1_wall_s": ctrp_naive["ctrp_naive_run1"]["wall_s"],
            "run1_peak_rss_mb": ctrp_naive["ctrp_naive_run1"]["peak_rss_mb"],
            "run2_rc": ctrp_naive["ctrp_naive_run2"]["rc"],
            "run2_wall_s": ctrp_naive["ctrp_naive_run2"]["wall_s"],
            "run2_peak_rss_mb": ctrp_naive["ctrp_naive_run2"]["peak_rss_mb"],
            "run1_n_splits": {a: d["n_splits"] for a, d in s_r1.items()},
            "run2_n_splits": {a: d["n_splits"] for a, d in s_r2.items()},
            "run1_means": {a: d["means"] for a, d in s_r1.items()},
            "cross_run_abs_diff": ctrp_det,
            "run1_tail": ctrp_naive["ctrp_naive_run1"]["output_tail"][-1500:] if ctrp_naive["ctrp_naive_run1"]["rc"] else "",
        }
        receipt["phase"] = "ctrpv2_naive_done"
        write_receipt_atomic(out_json, receipt)

        # 4. Tabular feature-using baseline 1-fold (cv_split_0) timing, RAM, and fold-0 leaderboard comparison
        tabular_fold0 = {}
        receipt["ctrpv2_lco_tabular_fold0"] = tabular_fold0
        for model_name in TABULAR_CANDIDATES:
            tag = f"ctrp_fold0_{model_name}"
            rdir = work_dir / f"res_{tag}"
            res = _exec_run(tag, {
                "expected_version": DREVALPY_VERSION,
                "offline": True,
                "splits_src": str(splits_fold0),
                "run_id": tag,
                "dataset_name": "CTRPv2",
                "test_mode": "LCO",
                "path_data": str(data_ctrp),
                "result_path": str(rdir),
                "models": [model_name],
                "baselines": ["NaiveMeanEffectsPredictor"],
            }, timeout_s=TABULAR_FOLD0_TIMEOUT_S)
            shutil.rmtree(rdir, ignore_errors=True)
            entry = {
                "rc": res["rc"],
                "timed_out": res["timed_out"],
                "wall_s": res["wall_s"],
                "peak_rss_mb": res["peak_rss_mb"],
            }
            s_tab = (res.get("summary") or {}).get(model_name)
            if s_tab:
                f0_got = s_tab["per_split"].get("0") or s_tab["means"]
                entry["fold0_metrics"] = f0_got
                if model_name in lb_summary and "0" in lb_summary[model_name]["per_split"]:
                    # Claude f10: informational only; single-fold tuned near-zero normalized metrics are not a Gate 1 bar
                    entry["vs_leaderboard_fold0_informational"] = {
                        "note": "informational only; not a Gate 1 pass/fail criterion",
                        **compare_metric_maps(f0_got, lb_summary[model_name]["per_split"]["0"]),
                    }
            else:
                entry["output_tail"] = res["output_tail"][-1500:]
            tabular_fold0[model_name] = entry
            receipt["phase"] = f"tabular_{model_name}_done"
            write_receipt_atomic(out_json, receipt)

        gate1 = compute_gate_1_summary(
            s_r1=s_r1,
            s_r2=s_r2,
            lb_summary=lb_summary,
            expected_n_splits=expected_n_splits,
            run1_rc=ctrp_naive["ctrp_naive_run1"]["rc"],
            run2_rc=ctrp_naive["ctrp_naive_run2"]["rc"],
            tabular_fold0=tabular_fold0,
        )
        receipt["ctrpv2_lco_naive_full"]["vs_leaderboard_Nov26"] = gate1.pop("vs_leaderboard_Nov26")
        receipt["gate_1_summary"] = gate1
        receipt["phase"] = "completed"
    finally:
        receipt["total_wall_s"] = round(time.monotonic() - t_job, 2)
        write_receipt_atomic(out_json, receipt)
        print(f"[stage1] flushed receipt to {out_json} (phase={receipt.get('phase')}) at {receipt['total_wall_s']}s", flush=True)


def launch_on_tuf(offload_dir: Path) -> dict:
    sys.path.insert(0, os.path.expanduser("~/Desktop/code/rog_gateway/tools"))
    from tuf import run_job

    with tempfile.TemporaryDirectory() as stage:
        stage_p = Path(stage)
        shutil.copy2(Path(__file__).resolve(), stage_p / "drevalpy_stage1.py")
        shutil.copy2(Path(__file__).resolve().parent / "sandbox" / "drevalpy-stage1-constraints.txt",
                     stage_p / "drevalpy-stage1-constraints.txt")
        bootstrap = stage_p / "bootstrap_and_run.py"
        bootstrap.write_text(
            r'''
import os, shutil, subprocess
from pathlib import Path

root = Path.cwd()
store_base = Path(os.environ.get("TUF_STORE") or root)
jvenv = store_base / f"jvenv_{root.name}"
work = store_base / f"work_{root.name}"
uv_cache = store_base / "uv_cache"
out = root / "stage1_receipt.json"
constraints = str(root / "code" / "drevalpy-stage1-constraints.txt")
env = {**os.environ, "UV_CACHE_DIR": str(uv_cache)}
try:
    subprocess.run([r"C:\tuf_assist\env\python311\python.exe", "-m", "venv", str(jvenv)], check=True, env=env)
    jpy = str(jvenv / "Scripts" / "python.exe")
    uv = r"C:\tuf_assist\env\venv_studio\Scripts\uv.exe"
    subprocess.run([uv, "pip", "install", "--python", jpy,
                    "--extra-index-url", "https://download.pytorch.org/whl/cpu",
                    "--index-strategy", "unsafe-best-match",
                    "-c", constraints, "torch==2.15.0", "drevalpy==1.7.0", "psutil"],
                   check=True, env=env)
    subprocess.run([jpy, "-u", str(root / "code" / "drevalpy_stage1.py"), "--run-payload",
                    "--work-dir", str(work), "--out", str(out)], check=True, env=env)
finally:
    if store_base != root:
        for p in (work, jvenv):
            if p.exists():
                shutil.rmtree(p, ignore_errors=True)
''',
            encoding="utf-8",
        )
        cmd = r"C:\tuf_assist\env\python311\python.exe -u code\bootstrap_and_run.py"
        return run_job(
            "drevalpy_stage1",
            cmd=cmd,
            inputs=[("mac", str(stage_p), "code")],
            keep=["stage1_receipt.json"],
            offload=str(offload_dir),
            timeout=7200,
            gpu="off",
            store="sparebrains_drevalpy_stage1",
            input_bytes=200_000,
            output_bytes=8_000_000_000,  # Claude f9/f15: jvenv + uv_cache + work all sit under %TUF_STORE% on D:
        )


def main() -> int:
    ap = argparse.ArgumentParser(description="Stage 1 drevalpy v1.7.0 reproduction & timing smoke")
    ap.add_argument("--run-payload", "--tuf-payload", dest="run_payload", action="store_true",
                    help="run Stage 1 reproduction payload inside an isolated work directory")
    ap.add_argument("--launch-tuf", action="store_true", help="launch ghost job on TUF from Mac")
    ap.add_argument("--compare-cache", action="store_true")
    ap.add_argument("--work-dir", type=Path, default=Path("work"))
    ap.add_argument("--out", type=Path, default=Path("stage1_receipt.json"))
    ap.add_argument("--offload", type=Path, default=Path("ledger/experiments/drevalpy-stage1"))
    args = ap.parse_args()

    if args.run_payload:
        out_p = args.out.resolve()
        execute_tuf_payload(args.work_dir.resolve(), out_p, args.compare_cache)
        rec = json.loads(out_p.read_text(encoding="utf-8"))
        if args.compare_cache:
            return 0 if rec.get("cache_comparison", {}).get("identical") else 1
        if not gate_1_passed(rec):
            print(f"[stage1] Gate 1 FAILED: {json.dumps(rec.get('gate_1_summary', {}), sort_keys=True)}", file=sys.stderr)
            return 1
        return 0
    if args.launch_tuf:
        res = launch_on_tuf(args.offload.resolve())
        print(json.dumps({k: v for k, v in res.items() if k != "log_tail"}, indent=2, default=str))
        if res["rc"] != 0:
            print(res.get("log_tail", ""), file=sys.stderr)
            return res["rc"]
        return 0
    ap.error("specify --launch-tuf or --tuf-payload")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
