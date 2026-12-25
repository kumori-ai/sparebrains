import hashlib
import math
import tempfile
import unittest
import urllib.request
from pathlib import Path

import drevalpy_stage1 as s1


class DrevalpyStage1Tests(unittest.TestCase):
    def test_cache_diagnostic_separates_speed_from_identity(self):
        def run(name, cfg, timeout_s):
            path = Path(cfg["result_path"]) / "fold0/CTRPv2/LCO/ElasticNet/predictions"
            path.mkdir(parents=True)
            events = ["[phase] offline canary passed"]
            changed = cfg["cache_features"] and mismatch
            if cfg["cache_features"]:
                events += ["[phase] feature cache miss"] + ["[phase] feature cache hit"] * 21
            (path / "predictions_split_0.csv").write_text("predictions\n" + ("2" if changed else "1") + "\n")
            return dict(rc=0, timed_out=False, wall_s=901, timeline=[{"event": e} for e in events],
                        summary={"ElasticNet": {"per_split": {"0": dict.fromkeys(s1.REQUIRED_METRICS, 1.)}}})

        for mismatch in (False, True):
            receipt = {}
            with tempfile.TemporaryDirectory() as td:
                s1.compare_elasticnet_cache(receipt, run, Path(td), "data", "splits")
            report = receipt["cache_comparison"]
            self.assertEqual(report["identical"], not mismatch)
            self.assertFalse(report["cached_within_15min"])
            self.assertEqual("repeat" in report["arms"], mismatch)
            if mismatch:
                self.assertTrue(report["reference_reproducible"])

    def test_cached_features_isolate_mutating_fits(self):
        calls = []
        def load(**kwargs):
            calls.append(kwargs)
            return {"row": [1]}
        cached = s1.cache_gene_features(load)
        params = dict(feature_type="gene_expression", gene_list="landmark_genes",
                      data_path="pinned", dataset_name="CTRPv2")
        cached(**params)["row"][0] = 99
        self.assertEqual(cached(**params)["row"], [1])
        self.assertEqual(len(calls), 1)
        cached(**dict(params, gene_list=None))
        self.assertEqual(len(calls), 2)

    def test_cache_comparison_requires_real_matching_predictions(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "ElasticNet/predictions/predictions_split_0.csv"
            p.parent.mkdir(parents=True)
            for content in ("", "predictions\n", "predictions\nnan\n"):
                p.write_text(content)
                with self.assertRaises(ValueError):
                    s1.prediction_signature(Path(td))
            p.write_text("predictions\n1.2\n")
            first = s1.prediction_signature(Path(td))
            p.write_text("predictions\n1.3\n")
            self.assertNotEqual(first, s1.prediction_signature(Path(td)))

    def test_budget_and_child_timeline(self):
        import sys
        self.assertEqual(s1.TABULAR_FOLD0_TIMEOUT_S, 900)
        with tempfile.TemporaryDirectory() as td:
            result = s1.run_monitored([sys.executable, "-u", "-c",
                                       "print('Running Example'); print('### FOLD 1/10 ###'); exit(1)"], Path(td))
        self.assertEqual(result["rc"], 1)
        self.assertEqual([e["event"] for e in result["timeline"]], ["Running Example", "### FOLD 1/10 ###"])
        with tempfile.TemporaryDirectory() as td:
            result = s1.run_monitored([sys.executable, "-u", "-c",
                                       "import time; print('[phase] run'); time.sleep(30)"], Path(td), timeout_s=1)
        self.assertTrue(result["timed_out"])
        self.assertEqual(result["timeline"][-1]["event"], "[phase] run")

    def test_verify_pinned_file_accepts_exact_and_rejects_tampered_bytes(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "demo.zip"
            payload = b"ctrpv2-pinned-payload"
            p.write_bytes(payload)
            expected = {
                "size": len(payload),
                "md5": hashlib.md5(payload).hexdigest(),
                "sha256": hashlib.sha256(payload).hexdigest(),
            }
            got = s1.verify_pinned_file(p, expected)
            self.assertEqual(got["sha256"], expected["sha256"])

            # Canary 1: altered byte with same size must fail md5
            p.write_bytes(b"ctrpv2-pinned-payloaX")
            with self.assertRaisesRegex(ValueError, "md5"):
                s1.verify_pinned_file(p, expected)

            # Canary 2: appended byte must fail size
            p.write_bytes(payload + b"!")
            with self.assertRaisesRegex(ValueError, "size"):
                s1.verify_pinned_file(p, expected)

    def test_compare_metric_maps_enforces_1pct_relative_near_zero_absolute_and_full_coverage(self):
        base = {m: 0.5000 for m in s1.REQUIRED_METRICS}
        ref = {**base, "RMSE": 1.2500, "Pearson": 0.6000, "Pearson: normalized": 0.0010}
        good = {**base, "RMSE": 1.2550, "Pearson": 0.5960, "Pearson: normalized": -0.0020}
        res = s1.compare_metric_maps(good, ref)
        self.assertTrue(res["ok"])

        # Canary 1: >1% drift on away-from-zero metric must fail
        bad_rel = {**good, "RMSE": 1.2700}
        self.assertFalse(s1.compare_metric_maps(bad_rel, ref)["ok"])

        # Canary 2: near-zero metric drifting >0.005 absolute must fail
        bad_zero = {**good, "Pearson: normalized": 0.0120}
        self.assertFalse(s1.compare_metric_maps(bad_zero, ref)["ok"])

        # Canary 3 (Codex f1): partial coverage (RMSE alone while other required metrics missing) MUST fail
        self.assertFalse(s1.compare_metric_maps({"RMSE": 1.2500}, ref)["ok"])

        # Canary 4: NaN mismatch fails
        self.assertFalse(s1.compare_metric(math.nan, 0.5)["ok"])

    def test_gate_1_summary_rejects_partial_algos_missing_splits_failed_run2_or_empty_tabular_csv(self):
        full_metrics = {m: 0.5 for m in s1.REQUIRED_METRICS}
        per_split_10 = {str(i): dict(full_metrics) for i in range(10)}
        lb = {a: {"n_splits": 10, "means": dict(full_metrics), "per_split": dict(per_split_10)} for a in s1.EXPECTED_LCO_NAIVE_ON_LB}
        s_r1 = {a: {"n_splits": 10, "means": dict(full_metrics), "per_split": dict(per_split_10)} for a in s1.EXPECTED_LCO_NAIVE_ON_LB}
        s_r2 = {a: {"n_splits": 10, "means": dict(full_metrics), "per_split": dict(per_split_10)} for a in s1.EXPECTED_LCO_NAIVE_ON_LB}
        tab_ok = {"ElasticNet": {"rc": 0, "timed_out": False, "wall_s": 120.0, "fold0_metrics": dict(full_metrics)}}

        good = s1.compute_gate_1_summary(
            s_r1=s_r1, s_r2=s_r2, lb_summary=lb, expected_n_splits=10,
            run1_rc=0, run2_rc=0, tabular_fold0=tab_ok,
        )
        self.assertTrue(good["naive_all_within_1pct"])
        self.assertEqual(good["single_fold_under_15min_models"], ["ElasticNet"])

        # Codex Round 2 f1 canary: 10 splits exist and means have all 8 keys, but folds 1..9 only contain RMSE
        sparse_splits = {"0": dict(full_metrics), **{str(i): {"RMSE": 0.5} for i in range(1, 10)}}
        sparse_r1 = {
            **s_r1,
            "NaivePredictor": {"n_splits": 10, "means": dict(full_metrics), "per_split": sparse_splits},
        }
        sparse_res = s1.compute_gate_1_summary(
            s_r1=sparse_r1, s_r2=s_r2, lb_summary=lb, expected_n_splits=10,
            run1_rc=0, run2_rc=0, tabular_fold0=tab_ok,
        )
        self.assertFalse(sparse_res["naive_all_within_1pct"], "partial per-fold metrics must fail closed")

        # Codex f1a: missing one expected naive algorithm -> False
        partial_r1 = {k: v for k, v in s_r1.items() if k != "NaivePredictor"}
        self.assertFalse(s1.compute_gate_1_summary(
            s_r1=partial_r1, s_r2=s_r2, lb_summary=lb, expected_n_splits=10,
            run1_rc=0, run2_rc=0, tabular_fold0=tab_ok,
        )["naive_all_within_1pct"])

        # Codex f1b: fewer than 10 splits -> False
        short_splits = {**s_r1, "NaivePredictor": {"n_splits": 1, "means": dict(full_metrics), "per_split": {"0": dict(full_metrics)}}}
        self.assertFalse(s1.compute_gate_1_summary(
            s_r1=short_splits, s_r2=s_r2, lb_summary=lb, expected_n_splits=10,
            run1_rc=0, run2_rc=0, tabular_fold0=tab_ok,
        )["naive_all_within_1pct"])

        # Codex f1c: failed run2 or cross-run drift -> False
        self.assertFalse(s1.compute_gate_1_summary(
            s_r1=s_r1, s_r2=s_r2, lb_summary=lb, expected_n_splits=10,
            run1_rc=0, run2_rc=1, tabular_fold0=tab_ok,
        )["naive_all_within_1pct"])

        # Codex f3: rc=0 tabular run with no fold0_metrics CSV must NOT qualify
        tab_empty = {"ElasticNet": {"rc": 0, "timed_out": False, "wall_s": 5.0}}
        self.assertEqual(s1.compute_gate_1_summary(
            s_r1=s_r1, s_r2=s_r2, lb_summary=lb, expected_n_splits=10,
            run1_rc=0, run2_rc=0, tabular_fold0=tab_empty,
        )["single_fold_under_15min_models"], [])

    def test_verify_extracted_meta_rejects_14_line_toy_landmark_list_and_accepts_full_868_lines(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            gl = root / "meta" / "gene_lists"
            gl.mkdir(parents=True)
            (root / "meta" / "tissue_mapping.csv").write_text("cell_line,tissue\nA,Lung\n", encoding="utf-8")
            # Claude f7/f8 canary: 14-line TOY landmark_genes.csv from mis-uploaded record 24558031 must fail closed
            (gl / "landmark_genes.csv").write_text("\n".join(["Symbol"] + [f"G{i}" for i in range(13)]) + "\n", encoding="utf-8")
            (gl / "gene_expression_intersection.csv").write_text("\n".join(["Symbol"] + [f"G{i}" for i in range(13)]) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "toy|landmark_genes"):
                s1.verify_extracted_meta(root)

            # Full 868-line landmark_genes.csv + >1000-line gene_expression_intersection.csv from record 23159774 passes
            (gl / "landmark_genes.csv").write_text("\n".join(["Symbol"] + [f"G{i}" for i in range(867)]) + "\n", encoding="utf-8")
            (gl / "gene_expression_intersection.csv").write_text("\n".join(["Symbol"] + [f"G{i}" for i in range(2270)]) + "\n", encoding="utf-8")
            info = s1.verify_extracted_meta(root)
            self.assertEqual(info["landmark_genes_lines"], 868)
            self.assertEqual(s1.PINNED_ZENODO_FILES["meta.zip"]["record_id"], "23159774")
            self.assertEqual(s1.PINNED_ZENODO_FILES["CTRPv2.zip"]["record_id"], "24558031")

    def test_stage1_workflow_is_dispatch_only_read_only_secret_free_and_timed(self):
        import yaml
        wf_path = Path(__file__).resolve().parent.parent / ".github" / "workflows" / "drevalpy_stage1.yml"
        raw = wf_path.read_text(encoding="utf-8")
        self.assertNotIn("secrets.", raw)
        doc = yaml.safe_load(raw)
        triggers = doc.get("on") or doc.get(True)
        self.assertEqual(list(triggers.keys()), ["workflow_dispatch"])
        self.assertEqual(doc.get("permissions"), {"contents": "read"})
        job = doc["jobs"]["stage1"]
        self.assertEqual(job["runs-on"], "ubuntu-24.04", "pin exact Ubuntu LTS rather than floating ubuntu-latest")
        self.assertLessEqual(job["timeout-minutes"], 120)
        self.assertGreater(job["timeout-minutes"] * 60, s1.MAX_INNER_SUBPROCESS_S + 1200,
                           "outer workflow timeout must exceed sum of inner child timeouts + 20m download headroom (Claude f13)")
        checkout = next(s for s in job["steps"] if str(s.get("uses", "")).startswith("actions/checkout@"))
        self.assertIs(checkout["with"]["persist-credentials"], False)
        setup_idx, setup_py = next(
            ((i, s) for i, s in enumerate(job["steps"]) if str(s.get("uses", "")).startswith("actions/setup-python@")),
            (-1, None),
        )
        self.assertIsNotNone(setup_py, "ubuntu-latest defaults to Python 3.14; drevalpy 1.7.0 requires >=3.11,<3.14")
        self.assertIn(str(setup_py["with"]["python-version"]), ("3.11", "3.12", "3.13"))
        venv_step = next(s for s in job["steps"] if "python3 -m venv" in str(s.get("run", "")))
        venv_idx = job["steps"].index(venv_step)
        self.assertLess(setup_idx, venv_idx, "setup-python must run before python3 -m venv (Codex 20261224T202204011866Z f1)")
        venv_run = str(venv_step["run"])
        self.assertIn("torch==2.15.0", venv_run, "torch 2.16 removed torch.jit.script, breaking torch_geometric 2.8.1")
        self.assertIn("-c tools/sandbox/drevalpy-stage1-constraints.txt", venv_run)

        import subprocess
        for step in job["steps"]:
            if "run" in step:
                chk = subprocess.run(["bash", "-n"], input=str(step["run"]), text=True, capture_output=True)
                self.assertEqual(chk.returncode, 0, f"bash -n failed on step {step.get('name')!r}: {chk.stderr}")

        constraints_path = Path(__file__).resolve().parent / "sandbox" / "drevalpy-stage1-constraints.txt"
        self.assertTrue(constraints_path.is_file())
        pins: dict[str, set[str]] = {}
        for line in constraints_path.read_text(encoding="utf-8").splitlines():
            line = line.split(";", 1)[0].strip()
            if line and not line.startswith("#") and "==" in line:
                k, v = line.split("==", 1)
                pins.setdefault(k.lower().replace("_", "-"), set()).add(v.strip())
        for pkg, ver in (
            ("drevalpy", "1.7.0"),
            ("torch", "2.15.0"),
            ("torch-geometric", "2.8.1"),
            ("numpy", "2.5.4"),
            ("scipy", "1.18.1"),
            ("pandas", "2.3.3"),
            ("scikit-learn", "1.9.1"),
        ):
            self.assertIn(ver, pins.get(pkg, set()), f"expected {pkg}=={ver} from upstream poetry.lock")

    def test_gate_1_passed_fails_closed_on_crashed_receipt_or_empty_tabular(self):
        gha_failed_rec = {
            "phase": "completed",
            "toy_smoke": {"run1_rc": 1, "run2_rc": 1},
            "gate_1_summary": {
                "naive_all_within_1pct": False,
                "cross_run_determinism_ok": False,
                "single_fold_under_15min_models": [],
            },
        }
        self.assertFalse(s1.gate_1_passed(gha_failed_rec))

        good_rec = {
            "phase": "completed",
            "toy_smoke": {"run1_rc": 0, "run2_rc": 0},
            "gate_1_summary": {
                "naive_all_within_1pct": True,
                "cross_run_determinism_ok": True,
                "single_fold_under_15min_models": ["ElasticNet"],
            },
        }
        self.assertTrue(s1.gate_1_passed(good_rec))
        self.assertFalse(s1.gate_1_passed({**good_rec, "toy_smoke": {"run1_rc": 0, "run2_rc": 1}}))
        self.assertFalse(s1.gate_1_passed({
            **good_rec,
            "gate_1_summary": {**good_rec["gate_1_summary"], "single_fold_under_15min_models": []},
        }))

    def test_atomic_receipt_writer_persists_partial_state_on_crash(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "stage1_receipt.json"
            rec = {"phase": "zenodo_done", "zenodo_files": {"CTRPv2.zip": {"ok": True}}}
            try:
                s1.write_receipt_atomic(out, rec)
                rec["phase"] = "mid_tabular_kill"
                raise RuntimeError("simulated outer timeout kill")
            except RuntimeError:
                s1.write_receipt_atomic(out, rec)
            saved = __import__("json").loads(out.read_text(encoding="utf-8"))
            self.assertEqual(saved["phase"], "mid_tabular_kill")
            self.assertTrue(saved["zenodo_files"]["CTRPv2.zip"]["ok"])

    def test_network_blocker_blocks_raw_socket_and_http_client(self):
        import http.client
        restore = s1.install_network_blocker()
        try:
            with self.assertRaisesRegex(RuntimeError, "Offline pinned run attempted network"):
                conn = http.client.HTTPConnection("127.0.0.1", 80, timeout=1)
                conn.connect()
        finally:
            restore()

    def test_execute_tuf_payload_refuses_nonempty_work_dir(self):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "work"
            wd.mkdir()
            (wd / "preexisting.txt").write_text("do not touch")
            with self.assertRaisesRegex(RuntimeError, "work_dir must be empty"):
                s1.execute_tuf_payload(wd, Path(td) / "out.json")


if __name__ == "__main__":
    unittest.main()
