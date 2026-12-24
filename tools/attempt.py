"""The loop. Ask the free pool for proofs, let the kernel grade them, keep every receipt.

    python3 tools/attempt.py --ladder --jobs 2 --max-minutes 320          # what the schedule runs
    python3 tools/attempt.py --ladder --plan                                # print the queue, call nothing
    python3 tools/attempt.py --sample 5 --seed 1 --order asc --stop-on-accept --max-calls 300
    python3 tools/attempt.py --sample 30 --seed 2 --min-tier medium --skip-benched --jobs 2 --max-calls 1400

--ladder is the 24/7 mode (2026-09-02): every lane, every target of every set, --attempts
tries per (target, lane) cell, first tries of the whole ladder before anyone's second try,
rungs in order (tools/ladder.py). The queue is whatever the git ledger says is still owed;
a job works until its wall-clock budget, and the workflow chains the next one. Lanes the
router is benching are left in the queue for later, never recorded as skipped.

The older modes stay for hand runs: lanes walked by quality tier (tiny → frontier, or
reversed with --order desc); --stop-on-accept stops a target at its first kernel-verified
proof, so the ledger records the cheapest brain that solved it; without it every lane gets
every target. Each attempt writes one compact line to the git ledger and posts its full
transcript to kumori's sparebrains_attempts table. Accepted proofs are saved whole under
verified/.
"""
import argparse, hashlib, json, os, random, re, sys, threading, time, uuid
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPLAY_DIR = ROOT / "ledger" / "replay"                              # frozen cohorts (tools/replay.py)
RELAY_JOBS = ROOT / "ledger" / "relay-jobs"           # one record per relay-next job: the backoff's state (relay.py)
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]
import ledger_files
import check                                                         # last_peak_mb: what the last Lean check held
from check import judge                                              # the judge, unchanged
from ladder import (rung_of, failure_kind, sort_key, RUNGS, error_scope, is_reasoning_cut, lane_is_gone, ALIVE_WINDOW_S,
                    owed_history, build_ladder_queue, cut_closed, interleave_by_provider)   # the ladder's queue, read from the committed ledger
import relay                                                         # stage 2: tries from a problem's dossier
import lean_tools                                                     # real mathlib names for invented ones
import subgoals                                                      # APOLLO's loop on a rejected relay try
import fixer                                                         # issue #3: repairs form, no model
import toolscore                                                      # the chain the retro and the tool scoreboard share
import blueprint                                                      # the stall router's guided blueprints (--pilot)
from proof_text import extract_proof, align_tactics, PROOF_SEP                 # what a reply hands to Lean
from utilities.kumori_api_client import (KumoriAPIError, init as kumori_init, llm_backends, llm_backoff_state,
                                         llm_chat, sparebrains_attempt)
MISSING = []                                                          # client functions this checkout lacks: said out loud, never silent
try:                                                                  # the clock on the site
    from utilities.kumori_api_client import sparebrains_heartbeat
except ImportError:
    MISSING.append("sparebrains_heartbeat (the site's clock and Right-now box will stay empty)")
    def sparebrains_heartbeat(row):
        return None
try:                                                                  # what a repair try is told
    from utilities.kumori_api_client import sparebrains_previous
except ImportError:
    MISSING.append("sparebrains_previous (repair tries would run cold; they are labeled cold when that happens)")
    def sparebrains_previous(target_set, target, backend):
        return None

TIER_RANK = {"tiny": 0, "low": 1, "medium": 2, "high": 3, "frontier": 4}
RUNNER_PATH = re.compile(r"\S*/\.lake/attempts/\S+?\.lean:")     # keep "line:col: error: …", drop the path
MIN_ANSWERED_TO_COUNT_SWEPT = 8   # a target is "swept" only once this many lanes actually answered it
SITE = "https://sparebrains.kumori.ai"
SYSTEM = ("You are an expert in Lean 4 and Mathlib. You complete formal proofs. "
          "You answer with code only.")
EXAMPLE = ("import Mathlib\n\n/-- A demonstration, not a target. -/\n"
           "theorem demo_mul_two (n : ℕ) : n * 2 = n + n := by\n  ring\n")
REPAIR = ("You already tried this Lean 4 file (Lean v4.33.1, mathlib v4.33.1, `import Mathlib` is already "
          "there) and the kernel rejected your proof. Fix it. Replace only the `sorry`; keep the theorem statement "
          "byte-for-byte; no `sorry`, `admit`, or `native_decide`; no new axioms; Lean 4 syntax, not Lean 3. "
          "Answer with the ENTIRE file inside one ```lean fence and nothing else.\n\n")
ASK = ("Complete the proof in this Lean 4 file (Lean v4.33.1, mathlib v4.33.1, `import Mathlib` is "
       "already there). Replace only the `sorry` with a complete proof.\n"
       "Rules: keep the theorem statement byte-for-byte; no `sorry`, `admit`, or `native_decide`; "
       "no new axioms; Lean 4 syntax, not Lean 3.\n"
       "Answer with the ENTIRE file inside one ```lean fence and nothing else. "
       "This is the exact shape of a correct answer, for a different theorem:\n\n"
       "```lean\n" + EXAMPLE + "```\n\nNow the file to complete:\n\n")


ERROR_STREAK_TO_PARK = 3      # failures in a row before a lane is parked (60 s, doubling to 30 min)
# kumori quotas.py: prompt + max_tokens over a lane's tokens-a-minute limit is refused before any provider call, and
# no wait changes that; asking again cost 1,281 refusals in 2026-10-15..22, each logged as a lane error
NEVER_FITS_WHY = "router: prompt + max_tokens exceed this lane's tokens a minute (never_fits); not retried this job"
# A never_fits refusal halves the lane's max_tokens for the rest of the job and asks again, as the refusal itself
# says to; only below this floor is it a skip. 2026-10-22..23: groq-qwen3-8-27b (8,000 tokens a minute) was refused
# every call at 16,000 (3,930 skip rows, 0 accepts) though it proved problems at that size through 10-21. The floor
# is the ladder's own max_tokens; whether a thinking model proves anything at 4,000 is unmeasured (DECISIONS.md
# 2026-10-07 found it too few for one), so this is a fallback to measure: each row records the max_tokens it sent.
MIN_FIT_TOKENS = 4000


def is_never_fits(e):
    """kumori's never_fits (prompt + max_tokens over the lane's tokens a minute) and, since 2026-10-28, Groq's
    request_too_large (one request over the lane's output tokens a minute, kumori #316): both are about this one
    request's size, so the same answer applies (halve max_tokens, ask again), never a park of the lane."""
    code = (e.payload or {}).get("error_code")
    return "never_fits" in str(e) or code in ("never_fits", "request_too_large")


RUNNING_DRY = set()   # lanes whose recent calls mostly came back empty, from the ledger at job start


def lane_effort(lane):
    """Thinking models are asked for medium reasoning effort, and for low when they keep coming back
    empty (DECISIONS.md 2026-10-07): at 16,000 tokens and medium they still ran out mid-thought."""
    if not (lane.get("capability") or {}).get("is_reasoning_model"):
        return None
    return "low" if lane.get("backend") in RUNNING_DRY else relay.REASONING_EFFORT


def lane_max_tokens(lane, default):
    """A thinking model gets relay.MAX_TOKENS in every mode (DECISIONS.md 2026-10-07): at the ladder's
    4,000 apodex-1-1-mini ran out of thought before writing a word on 120 calls in one day."""
    if not (lane.get("capability") or {}).get("is_reasoning_model"):
        return default
    # A dry lane gets twice the room as well as the low ask (2026-12-16): muse-ember-1-1 thought to the 16,000 limit
    # at low and at medium alike, and answered every call at 32,000.
    return max(default, relay.DRY_MAX_TOKENS if lane.get("backend") in RUNNING_DRY else relay.MAX_TOKENS)


LADDER_CALL_S = 120                 # a cold try's long_call bound: twice the old 60 s ceiling, half the relay's 240
RUNNING_SLOW = set()                # lanes whose recent cold tries mostly timed out, from the ledger at job start
# A slow lane's cold try asks the relay's 240 s (#658, 2026-11-08). The 11-01 reason for holding every lane at 120 s
# (Cloudflare cuts kumori.ai at 125 s, so nothing slower comes back) was overtaken that evening: the shared client
# fetches the saved answer after the cut (kumori 364afa74), and 13 relay answers came back past 125 s from 11-02 to
# 11-08. Sea Lion 27B's cold tries 11-01..08: 352 of 580 died at the 120 s bound, answered ones p90 106 s, max 123 s.


def ladder_call_s(lane):
    # a dry lane's doubled budget took up to 137 s to answer (2026-12-16), past the cold bound
    return relay.LONG_CALL_S if lane.get("backend") in RUNNING_SLOW | RUNNING_DRY else LADDER_CALL_S


def runner_memory(meminfo="/proc/meminfo"):
    """' · memory 9.1 of 15.6 GB free' for the tally line, from the kernel's MemAvailable (Linux; '' elsewhere). In the
    log, not the ledger: run 43142012823 was shut down with its rows unpublished and nothing said how full it was."""
    try:
        kb = {l.split(":")[0]: int(l.split()[1]) for l in Path(meminfo).read_text().splitlines() if ":" in l}
        return f" · memory {kb['MemAvailable'] / 1048576:.1f} of {kb['MemTotal'] / 1048576:.1f} GB free"
    except (OSError, KeyError, ValueError, IndexError):
        return ""


def pacing_park(payload, retry_after):
    """(this lane's seconds, its provider siblings' seconds or None) for kumori's rpm_spacing 503, else None. Pacing
    is a clock, not a failure: wait what the router says plus up to 2 s of jitter, never a doubling streak (Codex
    20261123T151424101911Z); siblings wait only the provider's clock (Codex 20261123T154157816570Z f1)."""
    body = payload if isinstance(payload, dict) else {}
    if body.get("error_code") != "rpm_spacing":
        return None
    p = body.get("pacing") if isinstance(body.get("pacing"), dict) else {}
    jitter = random.uniform(0, 2)
    own = max(1, retry_after or body.get("retry_after_s") or 5) + jitter
    if p.get("scope") != "provider":
        return own, None
    return own, max(1, p.get("provider_retry_after_s") or 0) + jitter


def bench_delay(retry_after, consecutive):
    """Repeated refusals park a lane longer, never less than the router asks."""
    minimum = max(5, retry_after or 60)
    return max(minimum, min(1800, minimum * 2 ** min(max(0, consecutive - 1), 9)))


# Lanes this loop does not ask, with the dated reason and what reopens them. The router keeps them for other apps.
# Empty since 2026-10-28: groq-qwen3-8-27b (paused 2026-10-23 for a hidden 1,000 output-tokens-a-minute cap on a shared
# key, kumori-45) reopened when kumori #316 showed, from kumori_api_usage since 10-23 19:00Z, 229 answers from other
# callers, 27 too-large 429s every one classified request_too_large and failed without benching the lane, and no
# unclassified 429 since 10-25. Its too-large refusal is handled here like never_fits (is_never_fits).
PAUSED_LANES = {}


def patient(ask, is_benched, wait_s=relay.PARK_WAIT_S, sleep=time.sleep):
    """An ask that waits out the router's bench instead of returning None: when the lane is benched before or right
    after a refused call, wait in 5 s steps up to wait_s, then ask once more. The first guided pilot (run 42705124685)
    lost 6 of 12 asks to per-lane RPM spacing, each counted against the budget with no reply."""
    def wait():
        waited = 0
        while is_benched() and waited < wait_s:
            sleep(5)
            waited += 5
        return not is_benched()

    def patient_ask(prompt):
        wait()
        reply = ask(prompt)
        if reply is None and wait():
            reply = ask(prompt)
        return reply
    return patient_ask


def set_aside_baseline(work, ledger):
    """The ladder's queue without cells on targets the no-model baseline proves, and a line saying what was set aside."""
    import replay
    try:
        b = replay.no_model_set(ledger)
    except ValueError as e:
        return work, f"no no-model baseline ({e}); nothing set aside"
    kept = type(work)(item for item in work if (item[0], item[2]) not in b["set"])
    return kept, (f"{len(work) - len(kept)} cells set aside on {len(b['set'])} targets Lean's automation proves with no "
                  f"model (baseline {b['version']['run_id']})")


def public_record_ok(lane):
    """DECISIONS.md 2026-09-02: two provider groups may not appear in a public, Apache-2.0 record.
    Cohere's Terms of Use bar benchmarking and distributing anything the API returns; NVIDIA's API
    Trial ToS is trial-only and bars letting others use generated content competitively, which an
    open license cannot promise. The router keeps these lanes for other apps; this loop never asks
    them. Narrow the Nemotron rule if a non-trial free host ever serves those weights."""
    model = (lane.get("model") or "").lower()
    provider = (lane.get("provider") or "").lower()
    if provider == "cohere" or model.startswith("cohere/"):
        return False
    if provider == "nvidia" or model.startswith("nvidia/") or "nemotron" in model:
        return False
    return True


def lanes(explicit, min_tier=None, skip_benched=False):
    """Live chat lanes, ordered by quality tier. Shape of a backend dict is logged once.
    min_tier drops everything below it (and every untiered lane); skip_benched drops lanes
    the router's circuit breaker currently refuses, instead of spending a call to learn it."""
    raw = llm_backends()
    if raw:
        print("backend[0] =", json.dumps(raw[0])[:400])
    out = []
    for b in raw:
        name = b.get("name") or b.get("backend")
        if (not name or b.get("enabled") is False or b.get("modality") not in (None, "chat")
                or b.get("lifecycle_status") not in (None, "active", "probationary", "revived")):
            continue
        tier = (b.get("quality_tier") or "unknown").lower()
        out.append({"backend": name, "provider": b.get("provider") or b.get("route") or name.split("-")[0],
                    "model": b.get("model"), "tier": tier, "rank": TIER_RANK.get(tier, -1),
                    "capability": {k: b.get(k) for k in (
                        "is_reasoning_model", "supports_thinking", "reasoning_sources", "model_slug",
                        "model_identity_kind", "reasoning_effort_control")}})
    if explicit:
        want = [x.strip() for x in explicit.split(",") if x.strip()]
        known = {l["backend"]: l for l in out}
        missing = [w for w in want if w not in known]
        if missing:
            raise ValueError(f"Requested lanes are absent from the live eligible catalog: {', '.join(missing)}")
        out = [known[w] for w in want]
    barred = [l["backend"] for l in out if not public_record_ok(l)]
    out = [l for l in out if public_record_ok(l)]
    print(f"skipping {len(barred)} lane(s) whose provider terms forbid a public record: {', '.join(barred) or 'none'}")
    paused = [l["backend"] for l in out if l["backend"] in PAUSED_LANES]
    out = [l for l in out if l["backend"] not in PAUSED_LANES]
    for b in paused:
        print(f"skipping {b}: paused for sparebrains, {PAUSED_LANES[b]}")
    if skip_benched:
        state = llm_backoff_state()
        benched = {n for n, d in state.items() if d.get("backed_off")}
        dropped = [l["backend"] for l in out if l["backend"] in benched]
        out = [l for l in out if l["backend"] not in benched]
        print(f"skipping {len(dropped)} benched lane(s): {', '.join(dropped) or 'none'}")
    if min_tier:
        floor = TIER_RANK[min_tier]
        out = [l for l in out if l["rank"] >= floor]
    known = sorted((l for l in out if l["rank"] >= 0), key=lambda l: (l["rank"], l["backend"]))
    unknown = sorted((l for l in out if l["rank"] < 0), key=lambda l: l["backend"])
    return known, unknown                                # untiered lanes always go last


def repair_prompt(target_text, prev):
    """Tries two and three of a cell whose earlier try was rejected: the lane sees its own
    proof and the kernel's exact complaint. A reply with no code block gets told that instead."""
    if prev.get("failure_kind") == "no_fence" or not prev.get("proof"):
        head = (prev.get("response_head") or "").strip()
        note = ("Your previous reply contained no ```lean code block, so nothing could be checked. It began:\n\n"
                + head[:600] + ("\n…" if len(head) > 600 else "") + "\n\n")
    else:
        out = (prev.get("lean_output") or prev.get("reason") or "").strip()
        note = ("Your previous proof was:\n\n```lean\n" + prev["proof"].rstrip() + "\n```\n\nLean said:\n\n```\n"
                + out[:2000] + ("\n…" if len(out) > 2000 else "") + "\n```\n\n")
    return REPAIR + note + "The file to complete:\n\n" + target_text


def load_sets(spec):
    """[(target_set, dir, [names])] for a comma-separated list of sets under targets/."""
    out = []
    for item in [x.strip() for x in spec.split(",") if x.strip()]:
        tdir = ROOT / "targets" / item
        names = sorted(p.stem for p in tdir.glob("*.lean"))
        if names:
            out.append((item, tdir, names))
        else:
            print(f"set {item}: no targets on disk, skipped")
    return out


def retro_pages(slice_spec, todo, cohort=None, limit=100):
    """Pages of stored rejects for --retro: kumori's ablation queue (cold tries not yet re-run), or with `cohort` a
    frozen .jsonl.gz of stored rejects, its rows in slice k/N (id % N == k) in id order (#574: the repair tries the
    cold-only queue never reaches)."""
    if cohort is None:
        after = 0
        while True:
            page = todo(slice_spec, after, limit)
            if not page:
                return
            yield page
            after = page[-1]["id"]
    import gzip
    k, n = (int(x) for x in (slice_spec or "0/1").split("/"))
    with gzip.open(cohort, "rt") as fh:
        rows = sorted((r for r in map(json.loads, fh) if r["id"] % n == k), key=lambda r: r["id"])
    for i in range(0, len(rows), limit):
        yield rows[i:i + limit]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ladder", action="store_true",
                    help="the 24/7 mode: every lane × every target of --sets, --attempts tries per cell, owed cells only")
    ap.add_argument("--sets", default="primer,mil,minif2f/test", help="ladder mode: target sets under targets/, in rung order")
    ap.add_argument("--max-minutes", type=float, default=0, help="ladder mode: stop taking new cells after this wall clock (0 = no limit)")
    ap.add_argument("--idle-minutes", type=float, default=20, help="ladder mode: give up after this long with nothing answerable")
    ap.add_argument("--plan", action="store_true", help="ladder mode: print the queue and exit without a call")
    ap.add_argument("--relay", action="store_true",
                    help="stage 2: the strongest live lanes try --only targets (in --targets) from each problem's dossier")
    ap.add_argument("--relay-lanes", type=int, default=5, help="relay mode: how many of the strongest live lanes")
    ap.add_argument("--relay-next", action="store_true",
                    help="relay mode: take the first open problem in the stage-2 order that still has relay tries left")
    ap.add_argument("--pilot", default="",
                    help="the stall router's guided pilot: a frozen manifest in ledger/stall; arms B and C of tools/blueprint.py "
                         "on each problem's latest gated blueprint, rows to ledger/stall, nothing to the public ledger")
    ap.add_argument("--fixer", action="store_true",
                    help="issue #3: re-check --only targets' closest misses with their layout fixed; no model call")
    ap.add_argument("--redo", action="store_true",
                    help="fixer mode: take near misses the fixer+loop pass already saw (e.g. to keep their sketches)")
    ap.add_argument("--slice", default="", help="fixer mode: i/N takes every Nth open problem from i, for a matrix of jobs")
    ap.add_argument("--retro", action="store_true",
                    help="the loop's ablation: every stored cold reject re-run with Lean only, B = the fixer, C = the fixer "
                         "plus holes and Lean's automation; results to kumori's sparebrains_ablation (use --slice k/N)")
    ap.add_argument("--cohort", default="",
                    help="retro mode: a frozen .jsonl.gz of stored rejects in ledger/replay instead of kumori's cold queue; "
                         "open-problem solves recorded, no ablation row (#574)")
    ap.add_argument("--lemmas", action="store_true",
                    help="the lemma queue: open steps the fixer left in stored sketches, closest first, each asked of "
                         "the 3 strongest live lanes in turn (tools/subgoals.py prove_sketch)")
    ap.add_argument("--fixer-ask", action="store_true",
                    help="fixer mode: a near miss's steps Lean's automation leaves open go to the lane that wrote it, "
                         "if it is live (tools/subgoals.py); counts against --max-calls")
    ap.add_argument("--targets", default="targets/minif2f/test")
    ap.add_argument("--only", default="", help="comma-separated target names (overrides --sample)")
    ap.add_argument("--unattempted", action="store_true",
                    help="take the first --sample targets no sweep run has touched (alphabetical); exit 0 when none remain")
    ap.add_argument("--sample", type=int, default=5)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--lanes", default="", help="comma-separated backend names (default: every live lane)")
    ap.add_argument("--min-tier", choices=list(TIER_RANK), default=None, help="drop lanes below this tier")
    ap.add_argument("--skip-benched", action="store_true", help="drop lanes the router currently refuses")
    ap.add_argument("--jobs", type=int, default=1, help="parallel attempts; ladder preserves queue order while workers overlap calls")
    ap.add_argument("--max-per-provider", type=int, default=0,
                    help="keep at most N lanes per provider, highest tier first (0 = all); the Mistral list is 28 aliases of a few models")
    ap.add_argument("--order", choices=["asc", "desc"], default="asc")
    ap.add_argument("--stop-on-accept", action="store_true")
    ap.add_argument("--attempts", type=int, default=1)
    ap.add_argument("--max-calls", type=int, default=300, help="hard stop on calls (ladder mode: 5000 unless set)")
    ap.add_argument("--max-tokens", type=int, default=4000)
    ap.add_argument("--call-timeout", type=int, default=180)
    ap.add_argument("--lean-timeout", type=int, default=300)
    ap.add_argument("--pace", type=float, default=1.0)
    args = ap.parse_args()

    if not os.environ.get("KUMORI_API_KEY"):
        sys.exit("KUMORI_API_KEY is not set")
    for m in MISSING:
        print(f"WARNING: the vendored kumori client lacks {m}; run 2026-09-02's __init__ export fix through `deploy`", flush=True)
        summary = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary:
            with open(summary, "a") as fh:
                fh.write(f"> **WARNING:** vendored client lacks {m}\n\n")
    kumori_init(min_inter_call_sec=args.pace)
    run_id = os.environ.get("GITHUB_RUN_ID") or datetime.now(timezone.utc).strftime("local-%Y%m%dT%H%M%S")
    tdir = ROOT / args.targets
    target_set = str(Path(args.targets).relative_to("targets"))
    names = sorted(p.stem for p in tdir.glob("*.lean"))
    sets = []
    if args.ladder:
        sets = load_sets(args.sets)
        names = [n for _, _, ns in sets for n in ns]
        if args.max_calls == 300:
            args.max_calls = 5000
    elif args.only:
        names = [n.strip() for n in args.only.split(",") if n.strip()]
    elif args.unattempted:
        answered = defaultdict(int)          # target → lanes that actually answered in sweep runs
        for f in ledger_files.try_files(ROOT / "ledger" / target_set, recursive=False):
            for line in f.read_text().splitlines():
                try:
                    r = json.loads(line)
                except ValueError:
                    continue
                if str(r.get("mode", "")).startswith("sweep") and r.get("verdict") in ("accept", "reject"):
                    answered[r["target"]] += 1
        swept = {t for t, k in answered.items() if k >= MIN_ANSWERED_TO_COUNT_SWEPT}
        remaining = [n for n in names if n not in swept]
        print(f"unattempted: {len(remaining)} of {len(names)} targets not yet swept")
        if not remaining:
            print("all targets swept; nothing to do")
            return 0
        names = remaining[:args.sample]
    else:
        names = random.Random(args.seed).sample(names, min(args.sample, len(names)))
    known, unknown = lanes(args.lanes, args.min_tier, args.skip_benched)
    ledger_rows = [json.loads(l) for f in ledger_files.try_files(ROOT / "ledger")
                   for l in f.read_text().splitlines() if l.strip()]
    RUNNING_DRY.update(l["backend"] for l in known + unknown if relay.running_dry(ledger_rows, l["backend"]))
    for b in sorted(RUNNING_DRY):
        print(f"  {b}: most recent calls came back empty; asked for low reasoning effort, "
              f"given {relay.DRY_MAX_TOKENS:,} tokens if it thinks")
    RUNNING_SLOW.update(l["backend"] for l in known + unknown if relay.running_slow(ledger_rows, l["backend"]))
    for b in sorted(RUNNING_SLOW):
        print(f"  {b}: most recent cold tries timed out; asked for {relay.LONG_CALL_S} s")
    if args.max_per_provider:
        kept, seen = [], defaultdict(int)
        for l in sorted(known, key=lambda l: (-l["rank"], l["backend"])):   # strongest first within a provider
            if seen[l["provider"]] < args.max_per_provider:
                kept.append(l)
                seen[l["provider"]] += 1
        dropped = len(known) - len(kept)
        known = sorted(kept, key=lambda l: (l["rank"], l["backend"]))
        print(f"max {args.max_per_provider} lanes per provider: kept {len(known)}, dropped {dropped}")
    order = (known[::-1] if args.order == "desc" else known) + unknown
    mode = f"{'ladder' if args.stop_on_accept else 'sweep'}-{args.order}"
    if args.ladder:
        order = sorted(known, key=lambda l: (-l["rank"], l["backend"])) + unknown     # strongest first, untiered last
        mode = f"ladder-x{args.attempts}"
    live_lanes = {l["backend"]: l for l in known + unknown}   # the fixer's asks go to a near miss's own lane
    if args.fixer:
        if not args.only:
            sys.exit("--fixer needs --only")
        order, mode = [], "fixer"
    if args.lemmas:
        order, mode = [], "lemmas"
    if args.retro:
        order, mode = [], "retro"
    if args.pilot:
        order, mode = [], "pilot"
    if args.relay:
        if not (args.only or args.relay_next):
            sys.exit("--relay needs --only or --relay-next")
        strength = relay.lane_strength(ledger_rows, RUNGS)
        now_iso = datetime.now(timezone.utc).isoformat()
        benched_relay = [l["backend"] for l in known + unknown if relay.relay_benched(ledger_rows, l["backend"], now_iso)]
        for b in benched_relay:
            print(f"  {b}: its last {relay.BENCH_LAST} relay calls all came back empty; out of the relay for {relay.BENCH_DAYS} days")
        benched_dry = [l["backend"] for l in known + unknown
                       if l["backend"] not in benched_relay and relay.dry_benched(ledger_rows, l["backend"], now_iso)]
        for b in benched_dry:
            print(f"  {b}: {relay.DRY_SHARE:.0%}+ of its last {relay.DRY_LAST} calls at {relay.DRY_MAX_TOKENS:,} tokens "
                  f"came back empty or timed out; out of the relay for {relay.BENCH_DAYS} days")
        benched_out = benched_relay + benched_dry
        failing = [l["backend"] for l in known + unknown if l["backend"] not in benched_out
                   and relay.relay_failing(ledger_rows, l["backend"], now_iso)]
        for b in failing:
            print(f"  {b}: {relay.FAIL_MIN}+ of its last {relay.FAIL_LAST} relay calls in {relay.FAIL_HOURS} h were errors; sits out this job")
        benched_out += failing
        order = relay.strongest([l for l in known + unknown if l["backend"] not in benched_out], strength, args.relay_lanes)
        if not order:
            sys.exit("relay: no live lane has a solve above MATH level 2 in the ledger")
        args.attempts = relay.RELAY_TRIES
        if args.max_tokens == 4000:                      # the ladder's default; reasoning lanes need room
            args.max_tokens = relay.MAX_TOKENS
        mode = "relay"
        for l in order:
            print(f"  relay lane {l['backend']}: {strength[l['backend']]} targets proved above MATH level 2")
        fixed_ids = {r.get("prev_id") for r in ledger_rows if r.get("try_mode") == "fixer+loop"}   # once per near miss
        by_problem = relay.problem_rows(ledger_rows)               # rounds: the swarm (DECISIONS.md 2026-10-08)
        people = (relay.load_people(os.environ["SB_PEOPLE_FILE"]) if os.environ.get("SB_PEOPLE_FILE")
                  else relay.people_comments())
        relay_woken, relay_backed_off = None, False
        if args.relay_next:                              # the backoff (DECISIONS 2026-10-24) decides first
            relay_records = relay.load_job_records(RELAY_JOBS)
            pick, relay_woken, relay_backed_off = relay.choose_problem(
                relay.fetch_json("/targets.json")["open"], order, by_problem, people, ledger_rows, relay_records,
                datetime.now(timezone.utc).isoformat(timespec="seconds"))
            names = [pick[1]] if pick else []
            if relay_backed_off:
                streak, clock = relay.dry_streak(ledger_rows, relay_records)
                print(f"relay: backed off, {streak} relay jobs without an accept (from {relay.RELAY_DRY_JOBS}), last relay "
                      f"activity {clock}; " + (f"woken by {json.dumps(relay_woken)}" if pick else "no wake left; nothing to relay"))
            if pick:
                target_set, tdir = pick[0], ROOT / "targets" / pick[0]
                print(f"relay: next open problem with tries left is {target_set}/{pick[1]}")
            elif not relay_backed_off:
                print("relay: no open problem has news since its last round, or every one is resting")
    lane_manifest = [{k: l[k] for k in ("backend", "provider", "model", "tier", "rank")} for l in order]
    lane_roster_sha = hashlib.sha256(json.dumps(lane_manifest, sort_keys=True).encode()).hexdigest()[:12]
    t_start = time.time()
    t_iso_start = datetime.now(timezone.utc).isoformat(timespec="seconds")
    print(f"run {run_id}: {len(names)} targets × {len(order)} lanes × {args.attempts} attempts, "
          f"mode {mode}, cap {args.max_calls} calls")
    for l in order:
        print(f"  lane {l['backend']:40s} tier={l['tier']:8s} model={l['model']}")

    def ledger_for(tset):
        path = ROOT / "ledger" / tset / f"{run_id}.jsonl"
        path.parent.mkdir(parents=True, exist_ok=True)
        return path
    ledger = ledger_for(target_set)
    tmpdir = ROOT / ".lake" / "attempts"
    tmpdir.mkdir(parents=True, exist_ok=True)
    lock = threading.Lock()
    # The git ledger is the durable record and is written synchronously. The site transcript and
    # heartbeat posts are useful telemetry, but must not make every model/Lean attempt wait on an
    # HTTP round trip. Bound the queue so a slow site cannot consume unbounded runner memory; it
    # drains before the job exits, preserving the public transcript record.
    telemetry = ThreadPoolExecutor(max_workers=2, thread_name_prefix="sparebrains-telemetry")
    telemetry_slots = threading.BoundedSemaphore(32)
    telemetry_futures = []

    def submit_telemetry(fn, *fn_args):
        telemetry_slots.acquire()
        future = telemetry.submit(fn, *fn_args)
        future.add_done_callback(lambda _: telemetry_slots.release())
        with lock:
            telemetry_futures.append(future)
        return future

    def drain_telemetry():
        with lock:
            futures = list(telemetry_futures)
        for future in futures:
            try:
                future.result()
            except Exception as e:
                print(f"telemetry worker failed: {type(e).__name__}: {e}", flush=True)
        telemetry.shutdown(wait=True)

    def previous_id(prev):
        """Resolve a background transcript insert only when a repair row needs its parent id."""
        if not prev:
            return None
        future = prev.get("telemetry_future")
        if future:
            try:
                saved = future.result(timeout=35) or {}
                if saved.get("id"):
                    prev["id"] = saved["id"]
            except Exception as e:
                print(f"previous transcript id unavailable: {type(e).__name__}: {e}", flush=True)
        return prev.get("id")
    state = {"calls": 0, "accepts": 0, "errors": 0, "skipped": 0, "waits": 0}
    solved = {}
    per_target = {n: {"done": 0, "accepts": 0, "errors": 0, "lanes": []} for n in names}
    per_lane = {l["backend"]: {"tier": l["tier"], "attempts": 0, "accepts": 0, "errors": 0} for l in order}
    planned_per_target = len(order) * args.attempts
    provider_lock = defaultdict(threading.Lock)          # never two workers on one provider at once
    bench = {"t": 0.0, "state": {}, "told": {}, "streak": {}, "gone": set()}   # told: backend → monotonic time the router said to come back
                                                         # gone: lanes the router 404s, not asked again this job
    bench["timeouts"] = {}
    exhausted = {}                                       # provider → why it is parked for the rest of the run
    too_big = {}                                         # backend → shortest prompt (chars) the router said never fits
    cut_cells = set()                                    # (set, target, backend) a reasoning cut closed this job
    fit_cap = {}                                         # backend → max_tokens it was halved to on never_fits, this job
    hist = {}                                            # (set, target, backend) → owed_history, populated when --ladder runs

    def sent_tokens(lane):
        return min(lane_max_tokens(lane, args.max_tokens), fit_cap.get(lane["backend"], 10 ** 9))

    def benched(backend):
        """Router bench state, refreshed at most every 30 s. True = the router would 503 this lane now.
        A refusal's own Retry-After is a minimum. Repeated refusals extend the local
        wait so permanently rate-limited providers are not retried every two minutes."""
        now = time.monotonic()
        with lock:
            if bench["told"].get(backend, 0) > now:
                return True
            if now - bench["t"] > 30:
                try:
                    bench["state"] = llm_backoff_state() or {}
                except Exception as e:
                    print(f"bench state unavailable ({e}); assuming nothing is benched", flush=True)
                bench["t"] = now
            d = bench["state"].get(backend, {})
        return bool(d.get("backed_off")) and (d.get("remaining_sec") or 0) > 0

    job_rows = []                                        # this job's rows, for the relay's per-problem budget

    def record(row, prompt=None, reply=None, proof=None, candidate=None, lean_out=None):
        with lock:
            with ledger_for(row["target_set"]).open("a") as fh:
                fh.write(json.dumps(row) + "\n")
            job_rows.append(row)
        return submit_telemetry(sparebrains_attempt, {**row, "prompt": prompt, "response": reply, "proof": proof,
                                                       "candidate": candidate, "lean_output": lean_out})

    def base_row(name, lane, attempt_no, statement_sha, tset=None):
        tset = tset or target_set
        rung, rank = rung_of(tset, name)
        return {"ts": datetime.now(timezone.utc).isoformat(timespec="seconds"), "run_id": run_id,
                "target_set": tset, "target": name, "statement_sha": statement_sha, "rung": rung, "rung_rank": rank,
                "backend": lane["backend"], "provider": lane["provider"], "model": lane["model"],
                "quality_tier": lane["tier"], "tier_rank": lane["rank"], "attempt_no": attempt_no, "mode": mode,
                "capability": lane.get("capability", {}),
                "request_config": {"max_tokens": sent_tokens(lane), "temperature": 0.2,
                                   "reasoning_effort": lane_effort(lane), "router_timeout_s": ladder_call_s(lane),
                                   "client_read_timeout_s": args.call_timeout,
                                   "lean_timeout_s": args.lean_timeout}}

    def skip(name, lane, attempt_no, why, tset=None, tdir_=None):
        """A pair the router would refuse: recorded honestly, no Lean. No `upstream_seconds` on these rows: the field
        is the timing contract of rows that record a call's verdict (accept, reject, error); a skip after a refused
        call (too_big) does not carry that call's time (Codex f5, 2026-11-01, narrowed on purpose)."""
        target_text = ((tdir_ or tdir) / f"{name}.lean").read_text()
        prefix = target_text[:PROOF_SEP.search(target_text).end()]
        row = {**base_row(name, lane, attempt_no, hashlib.sha256(prefix.encode()).hexdigest(), tset),
               "verdict": "skipped", "reason": why, "call_seconds": 0.0, "lean_seconds": 0.0,
               "response_chars": 0, "proof_sha": None}
        with lock:
            state["skipped"] += 1
            t = per_target[name]
            t["done"] += 1
            target_done = (not args.stop_on_accept) and t["done"] >= planned_per_target
        record(row)
        print(f"[skip] {name} ← {lane['backend']} ({lane['tier']}): {why}", flush=True)
        if target_done:
            who = ", ".join(t["lanes"]) if t["lanes"] else "nobody"
            print(f"[target done] {name}: {t['accepts']}/{t['done']} lanes proved it ({t['errors']} lane errors) — {who}",
                  flush=True)

    memory = {}                                          # (set, target, backend) → what this job learned, for repair tries

    def run_one(name, lane, attempt_no, tset=None, tdir_=None, prev=None, relay_ctx=None):
        """One attempt: ask (honoring retry-after once), splice, judge, record. Returns the verdict,
        or 'defer' when the router benched the lane between the pre-check and the call.
        With `prev` (the cell's last rejected attempt) the ask is a repair try."""
        tset, tdir_ = tset or target_set, tdir_ or tdir
        target_text = (tdir_ / f"{name}.lean").read_text()
        prefix = target_text[:PROOF_SEP.search(target_text).end()]
        statement_sha = hashlib.sha256(prefix.encode()).hexdigest()
        repair = bool(prev) and prev.get("verdict") == "reject"
        prompt = repair_prompt(target_text, prev) if repair else ASK + target_text
        meta = None
        if relay_ctx:                                    # stage 2: the dossier, never a known proof
            prompt, meta = relay.relay_prompt(target_text, relay_ctx["dossier"], relay_ctx["this_job"],
                                              relay_ctx.get("real_names"))
        # a relay try may think for minutes (kumori's opt-in long_call, sparebrains keys only). A cold try gets the
        # same opt-in at half the time (2026-10-28): at timeout_s 60 the slow lanes lost about half their calls to
        # kumori's upstream timeout (1,935 of 5,621 sparebrains calls in 3 days, kumori #572; sealion 27B 223 of 290,
        # iteracompute qwen3 27B 202 of 227), each a 504 after 30-60 s with no answer to recover.
        long_or_not = ({"timeout_s": relay.LONG_CALL_S, "long_call": True} if relay_ctx
                       else {"timeout_s": ladder_call_s(lane), "long_call": True})
        if lane_effort(lane):
            long_or_not["reasoning_effort"] = lane_effort(lane)
        t0 = time.monotonic()
        reply, err = "", None
        returned_backend, inference = None, {}
        upstream_s, upstream_answer = 0.0, None         # time inside llm_chat only, summed over the tries: call_seconds
        with provider_lock[lane["provider"]]:            # also holds the provider-lock wait and the parks (Codex f1, 2026-11-01)
            # Another worker may have benched this lane while we waited for the provider.
            if benched(lane["backend"]):
                return "defer"
            with lock:                                   # rechecked here: a waiting worker may hold an older view
                floor = too_big.get(lane["backend"])
                closed = not relay_ctx and (tset, name, lane["backend"]) in cut_cells
            if closed:                                   # a later try of a cell cut while this one waited (Codex f1)
                return "error_cut"
            if floor is not None and len(prompt) >= floor:
                skip(name, lane, attempt_no, f"{NEVER_FITS_WHY}: a {floor:,}-char prompt already did this job",
                     tset, tdir_)
                return "too_big"
            tries = 0
            while tries < 2:
                tries += 1
                sent = sent_tokens(lane)
                with lock:
                    already_cut = not relay_ctx and cut_closed(hist.get((tset, name, lane["backend"]), {}), sent)
                if already_cut:                          # never_fits halved fit_cap onto a budget already cut (#840)
                    return "error_cut"
                try:
                    t_up = time.monotonic()
                    try:
                        reply, returned_backend, inference = llm_chat(lane["backend"], [{"role": "user", "content": prompt}],
                                        max_tokens=sent, temperature=0.2, system=SYSTEM,
                                        app_name="sparebrains", timeout=(10, args.call_timeout),
                                        include_metadata=True, **long_or_not,
                                        request_id=uuid.uuid4().hex)  # a proof cut off at 100 s is fetched, not lost
                    finally:                             # the call alone: no retry sleep, no lock wait (Codex f1 x2)
                        upstream_s += time.monotonic() - t_up
                    upstream_answer = time.monotonic() - t_up    # the call that answered, alone (#597: the edge-cut tell)
                    with lock:
                        bench["streak"].pop(lane["backend"], None)
                        bench["timeouts"].pop(lane["backend"], None)
                        bench["told"].pop(lane["backend"], None)
                    err = None
                    break
                except KumoriAPIError as e:
                    msg = str(e)
                    if isinstance((e.payload or {}).get("recovery"), dict):     # a rescue that failed says so on the row (#597)
                        inference = {**(inference or {}), "recovery": e.payload["recovery"]}
                    if (e.payload or {}).get("reason") == "held_for_others":
                        # kumori 9dfd540: the pool's rest is held for tenants still owed their share, and the
                        # hold shrinks through the day, so park this provider's lanes only as long as it says
                        wait = max(5, e.retry_after or 900)
                        with lock:
                            until = time.monotonic() + wait
                            for other in order:
                                if other["provider"] == lane["provider"]:
                                    bench["told"][other["backend"]] = max(bench["told"].get(other["backend"], 0), until)
                        print(f"{lane['provider']}: share held for other tenants; parked for {wait:.0f}s", flush=True)
                        return "defer"
                    if is_never_fits(e):                 # over the lane's
                                                         # tokens a minute: no wait helps (kumori names it in error_code)
                        if sent // 2 >= MIN_FIT_TOKENS:  # a smaller answer may fit: ask again, not counted as a try
                            with lock:
                                fit_cap[lane["backend"]] = min(fit_cap.get(lane["backend"], sent), sent // 2)
                            print(f"{lane['backend']}: {sent:,} max_tokens never fits its minute; "
                                  f"{sent // 2:,} for the rest of this job", flush=True)
                            tries -= 1
                            continue
                        with lock:
                            too_big[lane["backend"]] = min(too_big.get(lane["backend"], len(prompt)), len(prompt))
                        skip(name, lane, attempt_no, f"{NEVER_FITS_WHY} ({len(prompt):,}-char prompt)", tset, tdir_)
                        return "too_big"
                    if "spent its share" in msg or "is gated" in msg:
                        with lock:                        # the router's fair-share or pool gate: done for today
                            exhausted[lane["provider"]] = msg.split(" : ", 1)[-1][:120]
                        return "exhausted"
                    pacing = pacing_park(e.payload, e.retry_after)
                    if pacing:
                        # kumori's RPM pacing: the stated wait is exact, so no growing streak, plus jitter so parked
                        # workers do not return together; scope 'provider' holds every lane of it (kumori #316, 2026-11-23:
                        # one routeway lane parked 5 s while its 8 siblings were held 12 s, 145 refusals in 8 h)
                        wait, siblings = pacing
                        with lock:
                            now = time.monotonic()
                            for other in (order if siblings else []):
                                if other["provider"] == lane["provider"]:
                                    bench["told"][other["backend"]] = max(bench["told"].get(other["backend"], 0),
                                                                          now + siblings)
                            bench["told"][lane["backend"]] = max(bench["told"].get(lane["backend"], 0), now + wait)
                        print(f"{lane['backend']}: RPM pacing; parked for {wait:.0f}s"
                              + (f", every {lane['provider']} lane for {siblings:.0f}s" if siblings else ""), flush=True)
                        return "defer"
                    if "is benched" in msg or "is pacing to the provider limit" in msg:
                        # the router's gate refused, or its pacing holds the lane to a provider budget (a daily token
                        # budget can run to the UTC reset; 106 lost tries on 2026-11-01 before this): wait as long as it says
                        with lock:
                            count = bench["streak"].get(lane["backend"], 0) + 1
                            bench["streak"][lane["backend"]] = count
                            wait = bench_delay(e.retry_after, count)
                            bench["told"][lane["backend"]] = time.monotonic() + wait
                        print(f"{lane['backend']}: refusal {count}; parked for {wait:.0f}s", flush=True)
                        return "defer"
                    limited = e.status_code == 429 or "rate limit" in msg.lower() or "RPM spacing" in msg
                    if tries == 1 and limited and e.retry_after and e.retry_after <= 90:
                        with lock:
                            state["waits"] += 1
                        time.sleep(e.retry_after + 0.5)   # the router said when; wait and ask once more
                        continue
                    err = f"KumoriAPIError: {msg[:200]}"
                    break
                except Exception as e:
                    err = f"{type(e).__name__}: {str(e)[:200]}"
                    break
            if err:
                # A lane that keeps failing is parked like a refused one, and a lane the router no
                # longer routes is dropped for the job. Without this, run 35481806786 asked one dead
                # lane 1,702 times in under two hours (2026-09-20).
                with lock:
                    if not relay_ctx and is_reasoning_cut(err):
                        # marked before the provider lock is released, so a worker waiting on it for this cell's
                        # next try sees it closed (Codex 20261109T163413878925Z f1)
                        cut_cells.add((tset, name, lane["backend"]))
                    if lane_is_gone(err):
                        if lane["backend"] not in bench["gone"]:
                            print(f"{lane['backend']}: the router does not route this lane now; dropped for this job", flush=True)
                        bench["gone"].add(lane["backend"])
                    else:
                        count = bench["streak"].get(lane["backend"], 0) + 1
                        bench["streak"][lane["backend"]] = count
                        b = lane["backend"]
                        if (args.ladder and not relay_ctx and long_or_not["timeout_s"] == relay.LONG_CALL_S
                                and relay.TIMED_OUT.search(err)):
                            bench["timeouts"][b] = bench["timeouts"].get(b, 0) + 1
                        else:
                            bench["timeouts"].pop(b, None)
                        if b in bench["timeouts"] and bench["timeouts"][b] >= relay.LADDER_TIMEOUT_LIMIT:
                            bench["told"][b] = time.monotonic() + relay.LADDER_REST_S
                            print(f"{b}: repeated full-budget timeouts; resting {relay.LADDER_REST_S}s", flush=True)
                        elif count >= ERROR_STREAK_TO_PARK:
                            wait = bench_delay(60, count - ERROR_STREAK_TO_PARK + 1)
                            bench["told"][lane["backend"]] = time.monotonic() + wait
                            print(f"{lane['backend']}: {count} failures in a row; parked for {wait:.0f}s", flush=True)
        with lock:
            state["calls"] += 1
            n = state["calls"]
        call_s = time.monotonic() - t0
        proof = extract_proof(reply or "", name) if reply else None
        candidate = lean_out = None
        tools_used = {}
        lean_s, lean_peak = 0.0, None
        if err:
            verdict, reason = "error", err
        elif not proof:
            verdict, reason = "reject", "no proof extracted from reply"
        else:
            candidate = prefix + "\n" + proof
            cpath = tmpdir / f"{name}.{lane['backend']}.{attempt_no}.lean"
            cpath.write_text(candidate)
            verdict, reason, lean_s, lean_out = judge(str(cpath), args.lean_timeout)
            lean_peak = check.last_peak_mb()            # this thread's check; None when it was killed at the timeout
            reason = RUNNER_PATH.sub("", reason)
            if verdict == "wellformed":
                verdict, reason = "reject", "proof still contains sorry"
            if relay_ctx and verdict == "reject":       # APOLLO's loop: holes, Lean's closers, the same model per step
                t_rep = time.monotonic()
                rep = subgoal_repair(name, lane, attempt_no, tset, statement_sha, prefix, candidate, lean_out)
                tools_used = {"subgoals": {**{k: v for k, v in rep.items() if k not in ("accepted", "sketch", "lean_output")},
                                           "seconds": round(time.monotonic() - t_rep, 1)}}
                if rep.get("accepted"):
                    candidate, lean_out = rep["accepted"], rep.get("lean_output") or lean_out
                    proof = candidate[len(prefix):].lstrip("\n")
                    verdict = "accept"
                    reason = (f"kernel accepted after the loop: {rep.get('closed_by_lean', 0)} step(s) closed by Lean's "
                              f"automation, {rep.get('lemmas_proved', 0)} proved by the model as lemmas")
                elif rep.get("sketch"):
                    tools_used["sketch"] = rep["sketch"]
        row = {**base_row(name, lane, attempt_no, statement_sha, tset), "verdict": verdict, "reason": reason[:300],
               "returned_backend": returned_backend, "inference": inference,
               "failure_kind": failure_kind(verdict, reason, proof),
               "try_mode": "repair" if repair else "cold", "prev_id": previous_id(prev) if repair else None,
               **({k: meta[k] for k in ("try_mode", "prev_id", "comment_ids", "dossier_sha")} if meta else {}),
               "call_seconds": round(call_s, 1), "upstream_seconds": round(upstream_s, 1),
               "upstream_answer_s": None if upstream_answer is None else round(upstream_answer, 1), "lean_seconds": round(lean_s, 1),
               "response_chars": len(reply or ""),
               "proof_sha": hashlib.sha256(proof.encode()).hexdigest() if proof else None}
        row["request_config"] = {**row.get("request_config", {}), "max_tokens": sent,
                                 "router_timeout_s": long_or_not["timeout_s"],   # what was asked:
                                 "long_call": bool(long_or_not.get("long_call"))}   # a relay try asks 240 s, not 60
        if relay_ctx:                                    # which tools this try had, for the digest and the before/after
            row["tools"] = {"names_shown": sorted((relay_ctx.get("real_names") or {}))[:12],
                            **{k: v for k, v in tools_used.items() if k != "sketch"}}
        with lock:
            t, pl = per_target[name], per_lane[lane["backend"]]
            t["done"] += 1
            pl["attempts"] += 1
            if verdict == "accept":
                state["accepts"] += 1
                solved.setdefault(name, lane)
                t["accepts"] += 1
                pl["accepts"] += 1
                t["lanes"].append(lane["backend"])
            elif verdict == "error":
                state["errors"] += 1
                t["errors"] += 1
                pl["errors"] += 1
            target_done = (not args.stop_on_accept) and t["done"] >= planned_per_target
        telemetry_future = record(row, prompt, reply, proof, candidate, lean_out)
        if relay_ctx and verdict == "reject" and proof:
            said = RUNNER_PATH.sub("", lean_out or reason)
            sg = tools_used.get("subgoals") or {}
            if tools_used.get("sketch"):                 # the next lane starts from what Lean already accepted
                said += (f"\nAfter this try, Lean's automation closed {sg.get('closed_by_lean', 0)} failing step(s). "
                         "What still needs a proof is each `sorry` in:\n" + tools_used["sketch"][len(prefix):][-2500:])
            relay_ctx["this_job"].append((lane["backend"], row["failure_kind"], proof, said))
            look_up_names(relay_ctx, fixer.UNKNOWN.findall(lean_out or ""))   # names this try just invented
        if verdict in ("accept", "reject"):
            with lock:
                memory[(tset, name, lane["backend"])] = {"id": None, "verdict": verdict, "failure_kind": row["failure_kind"],
                                                         "reason": reason, "proof": proof, "lean_output": lean_out,
                                                         "response_head": (reply or "")[:800],
                                                         "telemetry_future": telemetry_future}
        print(f"[{n}/{args.max_calls}] {name} ← {lane['backend']} ({lane['tier']}) → {verdict}"
              f"{' (repair)' if repair else ''}{' (' + meta['try_mode'] + ')' if meta else ''}  call {call_s:.0f}s lean {lean_s:.1f}s{f' {lean_peak / 1024:.1f}GB' if lean_peak else ''}  {reason[:110]}", flush=True)
        if verdict == "accept":
            vpath = ROOT / "verified" / tset / name / f"{lane['backend']}.lean"
            vpath.parent.mkdir(parents=True, exist_ok=True)
            vpath.write_text(candidate)
            print("    ┌ kernel-accepted proof, verbatim:\n" +
                  "\n".join("    │ " + l for l in proof.rstrip("\n").splitlines()) + "\n    └", flush=True)
        if target_done:
            t = per_target[name]
            who = ", ".join(t["lanes"]) if t["lanes"] else "nobody"
            print(f"[target done] {name}: {t['accepts']}/{t['done']} lanes proved it ({t['errors']} lane errors) — {who}",
                  flush=True)
        if n % 25 == 0:
            if state.get("heartbeat"):
                state["heartbeat"]()
            with lock:
                print(f"[tally] {n} calls · {state['accepts']} verified · {state['errors']} lane errors · "
                      f"{state['skipped']} skipped (benched) · {state['waits']} rate-limit waits · "
                      f"{len(solved)}/{len(names)} targets solved so far{runner_memory()}", flush=True)
        if verdict == "error" and error_scope(reason) == "router":
            return "error_router"                        # says nothing about this lane on this target
        if verdict == "error" and is_reasoning_cut(reason) and not relay_ctx:   # the relay benches lanes its own way
            return "error_cut"                           # cut_cells was marked inside the provider lock                           # the cell is closed: asked again the same way, 0 of 53 (2026-11-09)
        return verdict

    def make_ask(lane):
        """One lemma ask to `lane`, or None (the call cap, a parked lane, an error). Counts against --max-calls."""
        def ask(prompt):
            with lock:
                if state["calls"] >= args.max_calls:
                    return None
            if lane["provider"] in exhausted or benched(lane["backend"]):
                return None
            extra = {"reasoning_effort": lane_effort(lane)} if lane_effort(lane) else {}
            reply, refused, tries = None, False, 0
            while tries < 3:                              # the router paces each lane: wait as long as it says, as run_one does
                tries += 1                                # (2026-10-08: 40 of a queue's asks hit "per-lane RPM spacing" unwaited)
                try:
                    with provider_lock[lane["provider"]]:
                        sent = sent_tokens(lane)
                        reply, _, _ = llm_chat(lane["backend"], [{"role": "user", "content": prompt}],
                                               max_tokens=sent, temperature=0.2,
                                               system=SYSTEM, app_name="sparebrains", timeout=(10, relay.LEMMA_CALL_S + 15),
                                               include_metadata=True, timeout_s=relay.LEMMA_CALL_S, long_call=True,
                                               request_id=uuid.uuid4().hex, **extra)
                    break
                except KumoriAPIError as e:
                    if is_never_fits(e):                  # refused before any provider call: halve as run_one does
                        if sent // 2 >= MIN_FIT_TOKENS:
                            with lock:
                                fit_cap[lane["backend"]] = min(fit_cap.get(lane["backend"], sent), sent // 2)
                            tries -= 1
                            continue
                        refused = True
                        print(f"    subgoal ask to {lane['backend']}: never fits at {sent:,} max_tokens", flush=True)
                        break
                    wait = e.retry_after or 0
                    if tries < 3 and ("RPM spacing" in str(e) or e.status_code == 429) and 0 < wait <= relay.PARK_WAIT_S:
                        time.sleep(wait + 0.5)
                        continue
                    print(f"    subgoal ask to {lane['backend']} failed: {type(e).__name__}: {str(e)[:120]}", flush=True)
                    break
                except Exception as e:
                    print(f"    subgoal ask to {lane['backend']} failed: {type(e).__name__}: {str(e)[:120]}", flush=True)
                    break
            if not refused:                               # a refusal reached no model: not a call
                with lock:
                    state["calls"] += 1
            return reply
        return ask

    def make_on_lemma(name, lanes_, attempt_no, statement_sha, tset, prefix, try_mode):
        """Each lemma ask is its own ledger row (verdict lemma-accept / lemma-reject), credited to the lane asked."""
        def on_lemma(statement, t):
            lane = lanes_[t.get("by", 0)]
            verdict = "lemma-accept" if t["verdict"] == "accept" else "lemma-reject"
            row = {**base_row(name, lane, attempt_no, statement_sha, tset), "verdict": verdict,
                   "reason": RUNNER_PATH.sub("", t.get("reason") or "")[:300], "try_mode": try_mode,
                   "failure_kind": failure_kind(t["verdict"], t.get("reason") or ""), "lemma": statement[:600],
                   "lemma_sha": hashlib.sha256(statement.encode()).hexdigest(),   # 600 chars can collide (stall.py)
                   "call_seconds": 0.0, "lean_seconds": t.get("seconds", 0.0), "response_chars": len(t.get("reply") or ""),
                   "proof_sha": hashlib.sha256(t["proof"].encode()).hexdigest() if t.get("proof") else None}
            row["request_config"] = {**row.get("request_config", {}), "router_timeout_s": relay.LEMMA_CALL_S,
                                     "long_call": True}
            record(row, t["prompt"], t.get("reply"), t.get("proof"),
                   subgoals.lemma_file(prefix, statement, t.get("proof") or ""), t.get("output"))
            print(f"    subgoal {verdict} ← {lane['backend']}: {statement[:110]}", flush=True)
        return on_lemma

    def subgoal_repair(name, lane, attempt_no, tset, statement_sha, prefix, candidate, lean_out, try_mode="relay-subgoal"):
        """tools/subgoals.py on one rejected relay try. Its model calls go to the same lane and count against
        --max-calls; each lemma it asks for is its own ledger row (try_mode relay-subgoal, verdict
        lemma-accept / lemma-reject), so the loop's work is as public as the try itself."""
        on_lemma = make_on_lemma(name, [lane], attempt_no, statement_sha, tset, prefix, try_mode)
        try:
            rep = subgoals.repair(candidate, prefix, lean_out, ask=make_ask(lane), run_lean=lean_tools.run_lean,
                                  judge_text=lean_tools.judge_text, on_lemma=on_lemma,
                                  fix=lambda proof, out: fixer.fix(proof, out, *lean_tools.index()),
                                  names=lambda n: lean_tools.names(n, k=4))
        except Exception as e:                           # the loop is a bonus on a try already recorded as rejected
            print(f"    subgoal loop failed: {type(e).__name__}: {str(e)[:160]}", flush=True)
            return {"stopped": f"loop error: {type(e).__name__}"}
        print(f"    loop: {rep.get('rounds', 0)} round(s) of holes, {rep.get('closed_by_lean', 0)}/{rep.get('holes', 0)} "
              f"closed by Lean, {rep.get('lemmas_proved', 0)} lemma(s) proved in {rep.get('asked', 0)} ask(s)"
              f"{'; ' + rep['stopped'] if rep.get('stopped') else ''}", flush=True)
        return rep

    def look_up_names(ctx, invented):
        """Real mathlib names for invented ones, into the next relay prompt (tools/lean_tools.py names).
        Library-style names only; a lookup failure just leaves the name without suggestions."""
        for n in invented:
            if "." in n and n[0].isupper() and n not in ctx["real_names"]:
                try:
                    ctx["real_names"][n] = [r for r in lean_tools.names(n, k=4) if r != n]
                except Exception as e:
                    print(f"relay: name lookup unavailable ({type(e).__name__}); prompt without suggestions", flush=True)
                    ctx["real_names"][n] = []

    def relay_ask(name, lane, attempt_no, ctx):
        """One relay try, waiting out the router's pacing. After every reply the router parks a lane
        for a few seconds to a couple of minutes; run 37522262314 lost each lane's 2nd and 3rd try
        to that. A park is waited for (up to relay.PARK_WAIT_S) and a mid-ask defer is retried."""
        for _ in range(relay.DEFERS):
            waited = 0
            while benched(lane["backend"]) and waited < relay.PARK_WAIT_S and lane["provider"] not in exhausted:
                time.sleep(5)
                waited += 5
            if lane["provider"] in exhausted or benched(lane["backend"]):
                skip(name, lane, attempt_no, f"lane still parked after {waited}s at the time of the relay ask")
                return "gave_up"
            v = run_one(name, lane, attempt_no, relay_ctx=ctx)
            if v != "defer":
                return v
        skip(name, lane, attempt_no, f"router deferred the relay ask {relay.DEFERS} times")
        return "gave_up"

    fix_index = {}

    def fix_one(name, near, tset=None):
        """Issue #3: a stored failed proof with its form repaired (layout, Lean 3 syntax, invented names;
        tools/fixer.py), then taken apart by tools/subgoals.py with Lean's automation only (no model in this
        pass). Credited to the lane that wrote it; try_mode 'fixer+loop', prev_id its row, the passes that
        changed it in `fixes`, the loop's summary in `tools`. Every near miss gets this pass once: the first
        replay (2026-10-08) solved 2 of 15 open problems' closest misses this way (435, 233)."""
        tset = tset or target_set
        if "names" not in fix_index:                     # mathlib's real names, built once per job
            src = ROOT / ".lake" / "packages" / "mathlib" / "Mathlib"
            fix_index["names"] = fixer.mathlib_index(src) if src.is_dir() else set()
            fix_index["by_last"] = fixer._by_last(fix_index["names"])
            print(f"fixer: {len(fix_index['names'])} mathlib names indexed", flush=True)
        fixed, fixes = fixer.fix(near["proof"], near.get("lean_output") or "", fix_index["names"], fix_index["by_last"])
        target_text = (ROOT / "targets" / tset / f"{name}.lean").read_text()
        prefix = target_text[:PROOF_SEP.search(target_text).end()]
        candidate = prefix + "\n" + fixed
        cpath = tmpdir / f"{name}.fixer.{near['id']}.lean"
        cpath.write_text(candidate)
        verdict, reason, lean_s, lean_out = judge(str(cpath), args.lean_timeout)
        reason = RUNNER_PATH.sub("", reason)
        if verdict == "wellformed":
            verdict, reason = "reject", "proof still contains sorry"
        loop, rep_sketch = {}, {}
        own = live_lanes.get(near["backend"]) if args.fixer_ask else None
        if verdict == "reject":
            t_loop = time.monotonic()
            if own:                                      # the lane that wrote it proves its own open steps
                rep = subgoal_repair(name, own, 1, tset, hashlib.sha256(prefix.encode()).hexdigest(), prefix,
                                     candidate, lean_out, try_mode="fixer-subgoal")
            else:
                try:
                    rep = subgoals.repair(candidate, prefix, lean_out, ask=None, run_lean=lean_tools.run_lean,
                                          judge_text=lean_tools.judge_text)
                except Exception as e:
                    rep = {"stopped": f"loop error: {type(e).__name__}"}
            rep_sketch = rep
            loop = {k: v for k, v in rep.items() if k not in ("accepted", "sketch", "lean_output")}
            loop["seconds"] = round(time.monotonic() - t_loop, 1)
            if rep.get("accepted"):
                candidate, lean_out = rep["accepted"], rep.get("lean_output") or lean_out
                fixed = candidate[len(prefix):].lstrip("\n")
                verdict = "accept"
                reason = (f"kernel accepted after Lean's automation closed {rep.get('closed_by_lean', 0)} failing step(s)"
                          + (f" and the lane proved {rep['lemmas_proved']} open step(s) as lemmas" if rep.get("lemmas_proved") else ""))
        lane = own or {"backend": near["backend"], "provider": None, "model": None, "tier": None, "rank": None}
        row = {**base_row(name, lane, 1, hashlib.sha256(prefix.encode()).hexdigest(), tset), "verdict": verdict,
               "reason": reason[:300], "failure_kind": failure_kind(verdict, reason, fixed), "try_mode": "fixer+loop", "fixes": fixes,
               "prev_id": near["id"], "call_seconds": 0.0, "lean_seconds": round(lean_s, 1), "response_chars": 0,
               "proof_sha": hashlib.sha256(fixed.encode()).hexdigest(), "tools": {"subgoals": loop}}
        if verdict == "reject" and rep_sketch.get("sketch") and loop.get("goals"):   # for the lemma queue
            row["tools"]["sketch"] = rep_sketch["sketch"][len(prefix):][:6000]
        record(row, None, None, fixed, candidate, lean_out)
        with lock:
            state["calls"] += 1
            if verdict == "accept":
                state["accepts"] += 1
                solved.setdefault(name, lane)
        print(f"[fixer] {name} ← {near['backend']} (#{near['id']}, {'+'.join(fixes) or 'no form fix'}) → {verdict}  {reason[:110]}"
              f"{'  loop: ' + loop['stopped'] if loop.get('stopped') else ''}", flush=True)
        if verdict == "accept":
            vpath = ROOT / "verified" / tset / name / f"{near['backend']}.lean"
            vpath.parent.mkdir(parents=True, exist_ok=True)
            vpath.write_text(candidate)
            print("    ┌ kernel-accepted proof, verbatim:\n" + "\n".join("    │ " + l for l in fixed.rstrip().splitlines()) + "\n    └", flush=True)
        return verdict

    def retro_one(a, open_now, names_ix, ablation):
        """One stored reject through the Lean-only chain (toolscore.run_chain). A kernel accept of a problem still open
        is a solve, recorded for the lane that wrote the reply (try_mode fixer+loop, prev_id its row, verified/).
        `ablation` sends the nightly queue's paired B/C row; a frozen cohort sends none (not cold tries, keeps /loop's
        cold A/C clean) and so skips, before any Lean, a row whose problem is not open or this job already solved
        (Codex 20261109T200739796471Z f2). (c_verdict, b_verdict), or None when skipped."""
        tset, name = a["target_set"], a["target"]
        if ablation is None and ((tset, name) not in open_now or name in solved):
            return None
        tfile = ROOT / "targets" / tset / f"{name}.lean"
        if not tfile.exists():
            return None
        t0 = time.monotonic()
        target_text = tfile.read_text()
        prefix = target_text[:PROOF_SEP.search(target_text).end()]
        ch = toolscore.run_chain(a["proof"], prefix, a.get("lean_output") or "", names_ix, lean_tools)
        fixes, b_verdict, c_verdict, rep, final = ch["fixes"], ch["b_verdict"], ch["c_verdict"], ch["rep"], ch["final"]
        solved_open = c_verdict == "accept" and (tset, name) in open_now and name not in solved
        if solved_open:                                  # a solve of an open problem is a solve: on the record
            lane = {"backend": a["backend"], "provider": None, "model": None, "tier": a.get("quality_tier"), "rank": None}
            why = (f"kernel accepted after the fixer ({'+'.join(fixes)})" if b_verdict == "accept" else
                   f"kernel accepted after Lean's automation closed {rep.get('closed_by_lean', 0)} failing step(s)")
            row = {**base_row(name, lane, 1, hashlib.sha256(prefix.encode()).hexdigest(), tset),
                   "verdict": "accept", "reason": why, "failure_kind": None, "try_mode": "fixer+loop",
                   "fixes": fixes, "prev_id": a["id"], "call_seconds": 0.0,
                   "lean_seconds": round(time.monotonic() - t0, 1), "response_chars": 0,
                   "proof_sha": hashlib.sha256(final.encode()).hexdigest()}
            record(row, None, None, final[len(prefix):].lstrip("\n"), final, rep.get("lean_output"))
            with lock:
                state["accepts"] += 1
                solved.setdefault(name, lane)
            vpath = ROOT / "verified" / tset / name / f"{a['backend']}.lean"
            vpath.parent.mkdir(parents=True, exist_ok=True)
            vpath.write_text(final)
        if ablation:
            ablation({"run_id": run_id, "attempt_id": a["id"], "target_set": tset, "target": name,
                      "backend": a["backend"], "quality_tier": a.get("quality_tier"), "rung": a.get("rung"),
                      "b_fixes": "+".join(fixes) or None, "b_verdict": b_verdict, "c_verdict": c_verdict,
                      "holes": rep.get("holes"), "closed_by_lean": rep.get("closed_by_lean"),
                      "open_steps": len(rep.get("goals") or []) or None, "stopped": rep.get("stopped"),
                      "closers": ", ".join(rep.get("closers") or []) or None,
                      "sketch": (rep.get("sketch") or "")[len(prefix):] or None,
                      "final_proof": final[len(prefix):] if final else None, "solved_open": solved_open,
                      "seconds": round(time.monotonic() - t0, 1)})
        with lock:
            state["calls"] += 1
        return c_verdict, b_verdict

    def pilot_one(key, man, asks_for, out, repair=None):
        """One problem of a guided pilot (tools/blueprint.py; the manifest in ledger/stall): arm B, Lean's closers on
        the holes of the latest gated blueprint, then arm C, the manifest's lanes on the holes left. Rows to `out`; an
        accepted text to SB_GUIDED_OUT (the run's artifact), never verified/, ledger/ or the public ledger (the manifest's
        credit line: a guided solve is the guide's propositions plus Lean and small lanes, not "free models plus tools").
        {"B": final verdict, "C": final verdict} or None when the problem has no gated blueprint."""
        tset, name = key.rsplit("/", 1)
        bp = blueprint.latest_gated(name, ROOT / "ledger" / "stall" / "blueprints")

        def write(row):
            with lock:
                with out.open("a") as fh:
                    fh.write(json.dumps({"ts": datetime.now(timezone.utc).isoformat(timespec="seconds"), "run_id": run_id,
                                         "manifest": man["id"], "target_set": tset, "target": name, **row}) + "\n")
        if not bp:
            write({"arm": "none", "note": "no gated blueprint"})
            print(f"[pilot {man['id']}] {key}: no gated blueprint, skipped", flush=True)
            return None
        doc = json.loads(bp.read_text())
        stmts = doc["statements"]
        text = (ROOT / "targets" / tset / f"{name}.lean").read_text()
        prefix = text[:PROOF_SEP.search(text).end()]
        live = asks_for(man["lanes"])                     # [(backend, ask)] for the lanes live today, in manifest order
        names = [b for b, _ in live]                      # attribution by the asked list, never the manifest's (Codex
        result = {}                                       # 20261109T213007122693Z f1: a missing lane shifted the credit)
        for arm, asks in (("B", []), ("C", [a for _, a in live])):
            f = blueprint.fill(prefix, stmts, lean_tools.judge_text, asks=asks, max_asks=man["asks_per_problem"], repair=repair,
                               run_lean=lean_tools.run_lean, final=doc.get("final"))
            by = {str(k): ("lean" if v == "lean" else names[v]) for k, v in f["closed_by"].items()}
            row = {"arm": arm, "blueprint": str(bp.relative_to(ROOT)), "holes": f["holes"], "closed_by": by,
                   "failed": f["failed"], "unattempted": f["unattempted"], "asked": f["asked"], "answered": f["answered"],
                   "unanswered": f["unanswered"], "lanes_live": names, "lanes_missing": [b for b in man["lanes"] if b not in names],
                   "final": f.get("final"), "tries": [{**t, "by": names[t["by"]]} for t in f["tries"]]}
            if f.get("accepted"):
                # held back from the public repo (publish.py commits all of ledger/ and verified/, Codex
                # 20261109T213007122693Z f2): the text goes to SB_GUIDED_OUT (in Actions, the run's recovery artifact,
                # 30 days), the row carries its hash and where it is, until the lab decides how guided solves are shown
                acc = Path(os.environ.get("SB_GUIDED_OUT") or ROOT / ".lake" / "guided") / f"{name}-{run_id}.lean"
                acc.parent.mkdir(parents=True, exist_ok=True)
                acc.write_text(f["accepted"])
                row["accepted_sha"] = hashlib.sha256(f["accepted"].encode()).hexdigest()
                row["accepted_at"] = ("run artifact" if os.environ.get("GITHUB_RUN_ID") else "local") + f": {acc.name}"
            write(row)
            result[arm] = f.get("final")
            print(f"[pilot {man['id']}] {key} arm {arm}: {f['holes']} holes, closed {by}, failed {f['failed']}, "
                  f"unattempted {f['unattempted']}, asked {f['asked']}, final {f.get('final')}", flush=True)
        return result

    remaining = 0
    if args.ladder:                                      # 24/7: owed cells across every set, in rung order
        hist = owed_history()
        for lane in order:
            b = lane["backend"]
            count, wait = relay.ladder_timeouts(ledger_rows, b, datetime.now(timezone.utc))
            bench["timeouts"][b] = count
            if wait:
                bench["told"][b] = time.monotonic() + wait
                print(f"{b}: full-budget timeout rest, {wait:.0f}s left")
        work = build_ladder_queue(sets, order, args.attempts, hist, budget_of=lambda l: lane_max_tokens(l, args.max_tokens))
        # A lane that keeps running dry on a rung is skipped there and kept everywhere else (DECISIONS.md 2026-10-08)
        now_iso = datetime.now(timezone.utc).isoformat()
        dry_out = {l["backend"] for l in order if relay.dry_benched(ledger_rows, l["backend"], now_iso)}
        for b in sorted(dry_out):
            print(f"  {b}: {relay.DRY_SHARE:.0%}+ of its last {relay.DRY_LAST} calls at {relay.DRY_MAX_TOKENS:,} tokens "
                  f"came back empty or timed out; skipped for {relay.BENCH_DAYS} days")
        if dry_out:
            before = len(work)
            work = type(work)(item for item in work if item[5]["backend"] not in dry_out)
            print(f"ladder: {before - len(work)} cells set aside on lanes still dry at {relay.DRY_MAX_TOKENS:,}")
        duds = {(l["backend"], r) for l in order for r in RUNGS
                if l["backend"] not in dry_out and relay.ladder_dud(ledger_rows, l["backend"], r, now_iso)}
        for b, r in sorted(duds):
            print(f"  {b} on {r}: {relay.LADDER_DUD_SHARE:.0%}+ of its last {relay.LADDER_DUD_LAST} ladder calls there came "
                  f"back empty; skipped on {r} for {relay.BENCH_DAYS} days (other rungs and the relay still ask it)")
        if duds:
            before = len(work)
            work = type(work)(item for item in work if (item[5]["backend"], item[3]) not in duds)
            print(f"ladder: {before - len(work)} cells set aside on dry rungs")
        # Targets Lean's automation proves with no model are set aside (#574, 2026-11-09): a model's accept there says
        # nothing about the model (on baseline 2: 43% of ladder calls since 11-01, 83% of its accepts). The freed quota
        # goes to the targets the baseline did not prove. Not tries, not owed; the speed receipt and relay are untouched.
        work, note = set_aside_baseline(work, ROOT / "ledger")
        print(f"ladder: {note}", flush=True)
        total_cells = sum(len(ns) for _, _, ns in sets) * len(order) * args.attempts
        by_rung = defaultdict(int)
        for item in work:
            by_rung[item[3]] += 1
        print(f"ladder: {len(work)} of {total_cells} cells still owed "
              f"({sum(len(ns) for _, _, ns in sets)} targets × {len(order)} lanes × {args.attempts} tries); by rung: "
              + ", ".join(f"{r} {by_rung[r]}" for r in RUNGS if by_rung[r]))
        if args.plan:
            for item in list(work)[:40]:
                print(f"  {item[3]:8s} {item[2]:45s} {item[5]['backend']:40s} try {item[6]}")
            print(f"  … {max(0, len(work) - 40)} more")
            return 0
        parked = []                                      # cells whose provider is parked for this job
        cell_errors = defaultdict(int)                   # (set, target, lane) → lane errors in this job
        deadline = t_start + args.max_minutes * 60 if args.max_minutes else None
        idle = {"since": None}

        inflight = {}                                    # thread → the cell it is asking about right now

        heartbeat_state = {"last_sent": 0.0}

        def heartbeat(status="running", force=False):
            now = time.monotonic()
            with lock:
                if not force and now - heartbeat_state["last_sent"] < 5.0:
                    return
                heartbeat_state["last_sent"] = now
                owed = len(work) + len(parked)
                working = list(inflight.values())
                payload = {"run_id": run_id, "mode": mode, "status": status, "cells_total": total_cells,
                           "cells_owed": owed, "calls": state["calls"], "accepts": state["accepts"],
                           "lanes": len(order), "targets": len(names), "working_on": working,
                           "lane_manifest": lane_manifest, "lane_roster_sha": lane_roster_sha}
            submit_telemetry(sparebrains_heartbeat, payload)

        def pulse():
            """The site's "right now" box: only the cells in flight and the running counts."""
            heartbeat()
        heartbeat(force=True)
        state["heartbeat"] = heartbeat

        def worker():
            spins = 0
            while True:
                with lock:
                    if not work or state["calls"] >= args.max_calls:
                        return
                    if deadline and time.time() > deadline:
                        return
                    item = work.popleft()
                tset, tdir_, name, rung, rank, lane, a = item
                if lane["provider"] in exhausted:
                    parked.append(item)
                    continue
                if lane["backend"] in bench["gone"]:
                    parked.append(item)                  # still owed; the next job asks the router afresh
                    continue
                if benched(lane["backend"]):
                    with lock:
                        work.append(item)                # someone else's turn; this lane stays owed
                    spins += 1
                    if spins >= max(1, len(work)):       # a full cycle with nothing answerable
                        if idle["since"] is None:
                            idle["since"] = time.time()
                        if time.time() - idle["since"] > args.idle_minutes * 60:
                            print("nothing answerable for the idle budget; leaving the rest for the next job", flush=True)
                            return
                        time.sleep(30)
                        spins = 0
                    continue
                spins = 0
                idle["since"] = None
                me = threading.get_ident()
                with lock:
                    inflight[me] = {"target_set": tset, "target": name, "rung": rung, "backend": lane["backend"],
                                    "tier": lane["tier"], "attempt_no": a, "since": round(time.time(), 1)}
                pulse()
                prev = None
                if a > 1:                                # a repair try needs the cell's last answer
                    with lock:
                        prev = memory.get((tset, name, lane["backend"]))
                    if prev is None:
                        got = sparebrains_previous(tset, name, lane["backend"]) or {}
                        prev = got if got.get("found") else None
                try:
                    v = run_one(name, lane, a, tset, tdir_, prev)
                finally:
                    with lock:
                        inflight.pop(me, None)
                if v == "exhausted":
                    parked.append(item)
                elif v == "defer":
                    with lock:
                        work.append(item)
                elif v == "error_router":
                    with lock:                           # the router's failure, not the lane's: the cell stays
                        work.append(item)                # owed and nothing is held against it
                elif v == "error_cut":
                    pass                                 # not queued again: one cut closes the cell (ladder.is_reasoning_cut)
                elif v == "error":
                    key = (tset, name, lane["backend"])
                    with lock:                           # a lane error is not an answer: the cell goes to the back
                        cell_errors[key] += 1            # of this job's queue, until the ledger's three-error cap
                        if hist[key]["errors"] + cell_errors[key] < 3:
                            work.append(item)

        threads = [threading.Thread(target=worker, daemon=True) for _ in range(max(1, args.jobs))]
        for th in threads:
            th.start()
        for th in threads:
            th.join()
        remaining = len(work) + len(parked)
        heartbeat("done", force=True)
        print(f"ladder: {remaining} cells left for the next job ({len(parked)} behind a parked provider)")
    elif args.fixer:                                     # issue #3: no model call, the kernel re-judges
        fixed_before = (set() if args.redo else
                        {r.get("prev_id") for r in ledger_rows if r.get("try_mode") == "fixer+loop"})
        cells = ([(t["target_set"], t["target"]) for t in relay.fetch_json("/targets.json")["open"]]
                 if args.only == "all" else [(target_set, n) for n in names])
        if args.slice:                                   # a matrix of fixer jobs, each every Nth problem
            k, n_ = (int(x) for x in args.slice.split("/"))
            cells = [c for j, c in enumerate(cells) if j % n_ == k]
            print(f"fixer slice {args.slice}: {len(cells)} open problems", flush=True)
        for tset, name in cells:
            if state["calls"] >= args.max_calls:
                print(f"cap reached: {args.max_calls} fixer checks")
                break
            d = relay.fetch_dossier(tset, name)
            for near in (d.get("near_misses") or []) + (d.get("form_misses") or []):
                if (tset, name) not in solved and name not in solved and near.get("proof") and near["id"] not in fixed_before:
                    fixed_before.add(near["id"])
                    fix_one(name, near, tset)
    elif args.retro:                                     # the ablation: stored cold rejects, Lean only (no model)
        from utilities.kumori_api_client import sparebrains_ablation, sparebrains_ablation_todo
        open_now = {(t["target_set"], t["target"]) for t in relay.fetch_json("/targets.json")["open"]}
        names_ix = lean_tools.index()
        deadline = time.time() + 60 * args.max_minutes if args.max_minutes else None
        cohort = (REPLAY_DIR / args.cohort) if args.cohort else None
        n_done, turned = 0, {"b": 0, "c": 0}
        for page in retro_pages(args.slice or "0/1", sparebrains_ablation_todo, cohort):
            if state["calls"] >= args.max_calls or (deadline and time.time() > deadline):
                break
            for a in page:
                if state["calls"] >= args.max_calls or (deadline and time.time() > deadline):
                    break
                ch = retro_one(a, open_now, names_ix, None if cohort else sparebrains_ablation)
                if ch is None:
                    continue
                c_verdict, b_verdict = ch
                turned["b"] += b_verdict == "accept"
                turned["c"] += c_verdict == "accept"
                n_done += 1
                if c_verdict == "accept" or n_done % 25 == 0:
                    print(f"[retro {args.slice or '0/1'}] {n_done} re-run, B turned {turned['b']}, C turned {turned['c']}"
                          f"{'  ← ' + a['target'] + ' (' + a['backend'] + ')' + (' OPEN PROBLEM SOLVED' if a['target'] in solved else '') if c_verdict == 'accept' else ''}",
                          flush=True)
        print(f"retro{' ' + args.cohort if cohort else ''}: {n_done} stored rejects re-run; B turned {turned['b']}, "
              f"C turned {turned['c']}; open problems solved: {sorted(solved) or 'none'}", flush=True)
    elif args.pilot:                                     # the stall router's guided pilot (tools/blueprint.py)
        man = json.loads((ROOT / args.pilot).read_text())
        out = ROOT / "ledger" / "stall" / f"pilot-{man['id']}-{run_id}.jsonl"
        missing = [b for b in man["lanes"] if b not in live_lanes]
        if missing:
            print(f"pilot {man['id']}: lanes not live today: {missing}", flush=True)
        asks_for = lambda names: [(b, patient(make_ask(live_lanes[b]), lambda b=b: benched(b))) for b in names if b in live_lanes]
        names_ix = lean_tools.index()

        repair = toolscore.hole_repair(names_ix, lean_tools)   # the free chain on a hole's rejected proof
        results = {p: pilot_one(p, man, asks_for, out, repair) for p in man["problems"]}
        print(f"pilot {man['id']}: " + "; ".join(f"{p} {r}" for p, r in results.items()), flush=True)
    elif args.lemmas:                                    # the lemma queue: the strongest lanes on the fixer's open steps
        open_now = {(t["target_set"], t["target"]) for t in relay.fetch_json("/targets.json")["open"]}
        # A sketch is done only when a model answered for it. Rows from before 2026-10-08 night carry no `answered`:
        # those count as done only if the same run has a step row for that problem (the first runs marked ~85
        # sketches tried while every provider was silent).
        answered_in = {(r.get("run_id"), r.get("target")) for r in ledger_rows if r.get("try_mode") == "lemma-queue-step"}
        done = {r.get("sketch_of") for r in ledger_rows if r.get("try_mode") == "lemma-queue"
                and (r.get("answered", 0) > 0 if "answered" in r else (r.get("run_id"), r.get("target")) in answered_in
                     or str(r.get("reason", "")).startswith("no hole"))}
        silent, pauses = 0, 0                            # sketches in a row with no answer at all; pauses taken
        queue, seen_sketch = [], set()
        for r in ledger_rows:
            sk, goals = (r.get("tools") or {}).get("sketch"), ((r.get("tools") or {}).get("subgoals") or {}).get("goals")
            key = f"{r.get('run_id')}/{r.get('target')}/{r.get('proof_sha')}"
            if (r.get("try_mode") == "fixer+loop" and r.get("verdict") == "reject" and sk and goals
                    and (r["target_set"], r["target"]) in open_now and key not in done
                    and (r["target"], sk) not in seen_sketch):
                seen_sketch.add((r["target"], sk))
                queue.append((len(goals), r.get("rung_rank") or 99, key, r))
        queue.sort(key=lambda q: q[:2])
        strength = relay.lane_strength(ledger_rows, RUNGS)
        now_iso = datetime.now(timezone.utc).isoformat()
        # The strongest live lane of each of three providers, not the three strongest lanes: on 2026-10-08 those
        # were all openrouter, whose account-wide daily share was spent, and every ask came back empty.
        ranked = relay.strongest([l for l in known + unknown
                                  if not relay.relay_benched(ledger_rows, l["backend"], now_iso)
                                  and not relay.dry_benched(ledger_rows, l["backend"], now_iso)],
                                 strength, 50)
        provers, used = [], set()
        for l in ranked:
            if l["provider"] not in used and len(provers) < 3:
                provers.append(l)
                used.add(l["provider"])
        print(f"lemma queue: {len(queue)} sketches with open steps; provers: {', '.join(l['backend'] for l in provers)}", flush=True)
        tried_now = set()                                # one sketch a problem a run: breadth before depth
        for n_goals, _, key, r in queue:
            tset, name = r["target_set"], r["target"]
            if (tset, name) in tried_now:
                continue
            tried_now.add((tset, name))
            if state["calls"] >= args.max_calls or not provers:
                print(f"cap reached: {args.max_calls} calls")
                break
            if (tset, name) in solved or name in solved:
                continue
            target_text = (ROOT / "targets" / tset / f"{name}.lean").read_text()
            prefix = target_text[:PROOF_SEP.search(target_text).end()]
            sha = hashlib.sha256(prefix.encode()).hexdigest()
            sketch = prefix + "\n" + r["tools"]["sketch"]
            t0 = time.monotonic()
            answers = []
            record_step = make_on_lemma(name, provers, 1, sha, tset, prefix, "lemma-queue-step")

            def on_step(statement, t):
                answers.append(1)
                record_step(statement, t)
            try:
                rep = subgoals.prove_sketch(sketch, prefix, asks=[make_ask(l) for l in provers], run_lean=lean_tools.run_lean,
                                            judge_text=lean_tools.judge_text, names=lambda n: lean_tools.names(n, k=4),
                                            on_lemma=on_step)
            except Exception as e:
                print(f"lemma queue: {name} failed: {type(e).__name__}: {str(e)[:160]}", flush=True)
                continue
            if not answers and not rep.get("accepted") and not str(rep.get("stopped", "")).startswith("no hole"):
                silent += 1                              # nobody answered: leave the sketch in the queue, not "tried"
                tried_now.discard((tset, name))
                if silent >= 5:
                    if pauses >= 3:
                        print("lemma queue: providers silent after 3 pauses; stopping, the queue keeps its sketches", flush=True)
                        break
                    pauses += 1
                    print(f"lemma queue: 5 sketches in a row got no answer; pausing 15 minutes ({pauses}/3)", flush=True)
                    time.sleep(900)
                    silent = 0
                continue
            silent = 0
            got = rep.get("accepted")
            by = provers[rep["provers"][-1]] if rep.get("provers") else provers[0]
            reason = (f"kernel accepted: {r['backend']}'s sketch, its open step(s) proved by "
                      + ", ".join(provers[w]["backend"] for w in rep["provers"])) if got else (rep.get("stopped") or "not closed")
            row = {**base_row(name, by, 1, sha, tset), "verdict": "accept" if got else "reject", "reason": reason[:300],
                   "failure_kind": failure_kind("accept" if got else "reject", reason), "try_mode": "lemma-queue",
                   "sketch_of": key, "answered": len(answers), "call_seconds": 0.0,
                   "lean_seconds": round(time.monotonic() - t0, 1), "response_chars": 0,
                   "proof_sha": hashlib.sha256((got or sketch).encode()).hexdigest(),
                   "tools": {"sketch_by": r["backend"], "provers": [provers[w]["backend"] for w in rep.get("provers", [])],
                             "subgoals": {k: v for k, v in rep.items() if k not in ("accepted", "sketch", "lean_output")}}}
            record(row, None, None, got[len(prefix):] if got else None, got or sketch, rep.get("lean_output"))
            print(f"[lemma queue] {name} ({n_goals} open, sketch by {r['backend']}) → {row['verdict']}  {reason[:120]}", flush=True)
            if got:
                with lock:
                    state["accepts"] += 1
                    solved.setdefault(name, by)
                vpath = ROOT / "verified" / tset / name / f"{by['backend']}.lean"
                vpath.parent.mkdir(parents=True, exist_ok=True)
                vpath.write_text(got)
    elif args.relay:                                     # stage 2: one problem, the strongest lanes in turn
        tried = owed_history(relay_rows=True)
        for name in names:
            try:
                ctx = {"dossier": relay.fetch_dossier(target_set, name), "this_job": [], "real_names": {}}
                look_up_names(ctx, relay.library_names(ctx["dossier"]))
            except Exception as e:
                print(f"relay: no dossier for {target_set}/{name} ({type(e).__name__}: {e}); skipped", flush=True)
                continue
            if ctx["dossier"].get("solved"):
                print(f"relay: {name} is already solved; nothing to relay", flush=True)
                continue
            if args.relay_next:                          # the fixer first: free, and it may already solve it
                for near in (ctx["dossier"].get("near_misses") or []) + (ctx["dossier"].get("form_misses") or []):
                    if near.get("proof") and near["id"] not in fixed_ids and name not in solved:
                        fixed_ids.add(near["id"])
                        fix_one(name, near, target_set)
            key = (target_set, name)
            for lane in order:
                if name in solved or state["calls"] >= args.max_calls:
                    break
                if relay.rests_now(by_problem, list(job_rows), key, people.get(key, []), order):
                    print(f"relay: {name} has had its relay budget (DECISIONS 2026-10-23); it rests until news", flush=True)
                    break
                h = tried[(target_set, name, lane["backend"])]
                left = relay.tries_left(by_problem.get((target_set, name), []), lane["backend"], lane.get("model"),
                                        people.get((target_set, name), []))
                for attempt_no in range(relay.spent(h) + 1, relay.spent(h) + left + 1):
                    if state["calls"] >= args.max_calls or relay.rests_now(by_problem, list(job_rows), key,
                                                                             people.get(key, []), order):
                        break
                    v = relay_ask(name, lane, attempt_no, ctx)
                    if v in ("accept", "exhausted", "gave_up", "too_big"):
                        break
        if state["calls"] >= args.max_calls:
            print(f"cap reached: {args.max_calls} calls")
    elif args.stop_on_accept:                            # ladder-asc/desc by hand: order matters, so sequential
        for name in names:
            for lane in order:
                if state["calls"] >= args.max_calls or name in solved:
                    break
                if lane["provider"] in exhausted:
                    skip(name, lane, 1, f"provider parked for the run: {exhausted[lane['provider']]}")
                    continue
                if benched(lane["backend"]):
                    skip(name, lane, 1, "lane benched by the router at the time of the ask")
                    continue
                for attempt_no in range(1, args.attempts + 1):
                    if state["calls"] >= args.max_calls:
                        break
                    v = run_one(name, lane, attempt_no)
                    if v == "defer":
                        skip(name, lane, attempt_no, "router benched the lane mid-ask")
                        break
                    if v == "exhausted":
                        skip(name, lane, attempt_no, f"provider parked for the run: {exhausted[lane['provider']]}")
                        break
                    if v in ("accept", "too_big", "error_cut"):
                        break
            if state["calls"] >= args.max_calls:
                print(f"cap reached: {args.max_calls} calls")
                break
    else:                                                # sweep: a queue of pairs, providers interleaved
        lanes_rr = interleave_by_provider(order)
        work = deque((n, l, a) for n in names for l in lanes_rr for a in range(1, args.attempts + 1))
        if len(work) > args.max_calls:
            print(f"cap: {len(work)} planned attempts trimmed to {args.max_calls}")
            work = deque(list(work)[:args.max_calls])
        deferrals = defaultdict(int)
        cut = set()                                      # (target, lane) closed by a reasoning cut this run

        def worker():
            while True:
                with lock:
                    if not work or state["calls"] >= args.max_calls:
                        return
                    item = work.popleft()
                    remaining = len(work)
                name, lane, a = item
                key = (name, lane["backend"], a)
                if (name, lane["backend"]) in cut:
                    continue
                if lane["provider"] in exhausted:
                    skip(name, lane, a, f"provider parked for the run: {exhausted[lane['provider']]}")
                    continue
                if benched(lane["backend"]):
                    if deferrals[key] < 3 and remaining > 0:
                        deferrals[key] += 1               # try again after the rest of the queue
                        with lock:
                            work.append(item)
                        continue
                    skip(name, lane, a, "lane benched by the router for the whole run")
                    continue
                v = run_one(name, lane, a)
                if v == "error_cut":
                    with lock:
                        cut.add((name, lane["backend"]))
                    continue
                if v == "too_big":                       # recorded as a skip; a later attempt is no smaller
                    continue
                if v == "exhausted":
                    skip(name, lane, a, f"provider parked for the run: {exhausted[lane['provider']]}")
                    continue
                if v == "defer":
                    if deferrals[key] < 3:
                        deferrals[key] += 1
                        with lock:
                            work.append(item)
                    else:
                        skip(name, lane, a, "router benched the lane mid-ask, three times")

        threads = [threading.Thread(target=worker, daemon=True) for _ in range(max(1, args.jobs))]
        for th in threads:
            th.start()
        for th in threads:
            th.join()
        if state["calls"] >= args.max_calls and work:
            print(f"cap reached: {args.max_calls} calls, {len(work)} pairs not attempted")

    calls, accepts = state["calls"], state["accepts"]
    drain_telemetry()
    print(f"done: {calls} calls, {accepts} accepts, {state['errors']} lane errors, {state['skipped']} skipped "
          f"(benched), {state['waits']} rate-limit waits honored, {len(solved)}/{len(names)} targets solved, "
          f"mode {mode}, run {run_id}")
    if args.ladder:
        rung_tally = defaultdict(lambda: {"answered": 0, "accepts": 0, "targets": set(), "solved": set()})
        for tset, _, ns in sets:
            for n in ns:
                r, _ = rung_of(tset, n)
                rung_tally[r]["targets"].add(n)
                if n in solved:
                    rung_tally[r]["solved"].add(n)
                t = per_target[n]
                rung_tally[r]["answered"] += t["done"] - t["errors"]
                rung_tally[r]["accepts"] += t["accepts"]
        print("\nper rung (this job):")
        for r in RUNGS:
            rt = rung_tally.get(r)
            if rt and rt["answered"]:
                print(f"  {r:8s} {rt['accepts']:4d}/{rt['answered']:4d} answered, {len(rt['solved'])}/{len(rt['targets'])} targets proved by someone")
    else:
        print("\nper target:")
        for n in names:
            t = per_target[n]
            first = solved.get(n)
            print(f"  {n:45s} {t['accepts']:3d}/{t['done']:3d} lanes  "
                  f"{'first: ' + first['backend'] + ' (' + first['tier'] + ')' if first else 'unsolved so far'}")
    ranked = sorted(per_lane.items(), key=lambda kv: (-kv[1]["accepts"], -kv[1]["attempts"]))
    print("\nper lane:")
    for b, pl in ranked:
        if pl["attempts"]:
            answered = pl["attempts"] - pl["errors"]
            per_k = round(1000 * pl["accepts"] / answered) if answered else 0
            print(f"  {b:40s} {pl['tier']:9s} {pl['accepts']:3d}/{answered:3d} answered  "
                  f"({per_k} per 1,000, {pl['errors']} errors)")
    if exhausted:
        print("\nproviders parked during this run (fair-share or pool gate, resets at UTC midnight):")
        for prov, why in exhausted.items():
            print(f"  {prov}: {why}")
    print(f"\nsite: {SITE}/runs/{run_id}")
    if args.relay and args.relay_next and names:       # the backoff's clock and its spent wakes, fixer-only jobs too
        relay.write_job_record(RELAY_JOBS, run_id, os.environ.get("GITHUB_RUN_ATTEMPT", "1"), t_iso_start,
                               (target_set, names[0]), calls, accepts, sum(1 for r in job_rows if relay.is_relay(r)),
                               relay_woken, relay_backed_off)
    out = os.environ.get("GITHUB_OUTPUT")
    if out:
        with open(out, "a") as fh:
            fh.write(f"calls={calls}\naccepts={accepts}\nlanes={len(order)}\ntargets={len(names)}\nmode={mode}\nremaining={remaining}\n")
            # Stage 2 chains itself (DECISIONS.md 2026-10-08): another relay job follows while this one had a
            # problem to work and made calls. Zero calls (every lane gated) does not chain, so it cannot spin.
            fh.write(f"relay_more={1 if (args.relay and args.relay_next and relay.chains(relay_backed_off, bool(names), calls)) else 0}\n")
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a") as fh:
            fh.write(f"### attempt run `{run_id}` — {mode}: {calls} calls, {accepts} verified, "
                     f"{state['errors']} lane errors, {state['skipped']} skipped as benched, "
                     f"{state['waits']} rate-limit waits, {len(solved)}/{len(names)} targets solved · "
                     f"[every transcript]({SITE}/runs/{run_id})\n\n")
            if args.ladder:
                fh.write(f"{remaining} cells left for the next job.\n\n| rung | verified | answered | targets proved by someone |\n|---|---|---|---|\n")
                for r in RUNGS:
                    rt = rung_tally.get(r)
                    if rt and rt["answered"]:
                        fh.write(f"| {r} | {rt['accepts']} | {rt['answered']} | {len(rt['solved'])} / {len(rt['targets'])} |\n")
            else:
                fh.write("| target | proved by (lanes) | of | first solver | tier |\n|---|---|---|---|---|\n")
                for n in names:
                    t, l = per_target[n], solved.get(n)
                    fh.write(f"| `{n}` | {t['accepts']} | {t['done']} | {l['backend'] if l else '—'} | {l['tier'] if l else '—'} |\n")
            fh.write("\n| lane | tier | verified | answered | per 1,000 | errors |\n|---|---|---|---|---|---|\n")
            for b, pl in ranked:
                if pl["attempts"]:
                    answered = pl["attempts"] - pl["errors"]
                    fh.write(f"| `{b}` | {pl['tier']} | {pl['accepts']} | {answered} | "
                             f"{round(1000 * pl['accepts'] / answered) if answered else 0} | {pl['errors']} |\n")
            if solved:
                fh.write("\n<details><summary>every kernel-accepted proof in this run</summary>\n\n")
                for vf in sorted((ROOT / "verified").glob("**/*.lean")):
                    if vf.stat().st_mtime >= t_start:
                        fh.write(f"**{vf.parent.name} ← {vf.stem}**\n\n```lean\n{vf.read_text()}```\n\n")
                fh.write("</details>\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
