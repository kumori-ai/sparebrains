# DECISIONS — the settled ledger

Dated, with receipts. Re-open one only with new evidence; otherwise it stands.
Everything NOT here is open and lives in `PLAN.md` §6.

## 2026-12-24

- **Clean model-alone arm for Haiku 5.5 on the 2026-12-07 open-14 set: 9 of 14, against 10 of 14 through Claude Code
  in plan mode; 4 of its 28 calls never got a fair run.** Calls made 2026-12-07, Lean-checked on the TUF 2026-12-24
  (one job, 1,153 s, canaries behaved). Harness: `claude -p` with its own one-line system prompt, no setting sources,
  no tools, no plan mode, `--effort xhigh`; a canary showed the default config leaks the maintainer's rules and the
  clean one does not. Per try both arms pass Lean 14 of 28.
  - Clean arm's 28 calls: 14 returned code and all 14 pass Lean and the static checks; 8 ended at 512K output tokens
    with no answer (the 128K per-response limit, continued three times); 2 returned no code (both
    `imoshortlist_2007_algebra_p6`, none citing plan mode, against 6 plan-mode refusals); 4 had no fair run (Mac
    asleep, or the plan's 5-hour limit) and could not be re-run on 12-24 because that login's subscription is refused.
    So 9 is a floor; 11 is the ceiling.
  - The arms differ by problem: clean passes `amc12a_2021_p12` and `amc12b_2021_p13`, which the plan-mode arm and its
    repair round did not; plan mode passes `amc12a_2020_p25`, `amc12a_2021_p25` and `imo_1997_p5`, where clean ran out
    of output. Across both arms and the repair round, 13 of the 14 have a Lean-passing Haiku proof on disk; only
    `imoshortlist_2007_algebra_p6` has none.
  - Not a like-for-like pair: effort (xhigh here, not set in plan mode) and context differ, and n = 14 with 2 tries.
    Read it as "the global rules and plan mode did not create the result", not as a lift either way.
  - Artifacts (gitignored): `.lake/guided/haiku-clean14-2026-12-07/` (`report.txt`). Nothing posted.

- **One-week read on `DRY_MAX_TOKENS` (32,000): keep the budget, and bench lanes that stay mostly empty at 32,000
  across all rungs (`relay.dry_benched`).**
  - Measured 2026-12-24 across all committed ledger rows with `request_config.max_tokens == 32000`
    (2026-12-16T05:53Z to 2026-12-23T11:51Z, 322 rows across 6 lanes):
    - `openrouter-muse-ember-1-1` (the lane the 2026-12-16 change measured): 18 calls, 0 empty, 0 timed out, 16
      rejects, 2 accepts, including a first-time solve (`imo_1992_p1`, 2026-12-16T07:17:44Z), and left `RUNNING_DRY`
      (0 of last 10 empty).
    - `openrouter-particle-1`: 7 calls, 0 empty, 4 timed out, 2 rejects, 1 accept (`imo_1962_p2`), left `RUNNING_DRY`.
    - `requesty-gemma-4-31b-it`: 155 calls, 91 empty, 3 timed out, 46 rejects, 1 accept (`mil_c05_s03_ex12`), left
      `RUNNING_DRY` (1 of last 10 empty).
    - `openrouter-lfm-3-1-7b`: 134 calls, 129 empty (`reasoning_truncated`), 0 timed out, 5 rejects, 0 accepts, still
      `RUNNING_DRY` (10 of last 10 empty).
    - `openrouter-openrouter-free` (5 rows: 2 skipped, 2 timed out, 1 reject) and `agnes-agnes-2-5-flash` (3 empty).
  - Why not revert `DRY_MAX_TOKENS` (Claude `20261224T172446579813Z_claude` f1, confirmed on the ledger): the 76.4%
    aggregate error rate (246 of 322) came from lane mix (289 of 322 rows were `gemma-4-31b-it` and `lfm-3-1-7b`),
    while the lanes that stop thinking between 16,000 and 32,000 answered and produced the window's only first-time
    solve. `lfm-3-1-7b` burned 131 `ladder-x3` and 3 `relay` calls (134 total) because `ladder_dud` counts 20 calls
    per rung separately across 11 rungs.
  - What changed: `DRY_MAX_TOKENS` stays at 32,000; `relay.dry_benched` skips a lane in both the ladder and the relay
    for `BENCH_DAYS` (3 days) once its last `DRY_LAST` (10) calls at `max_tokens >= DRY_MAX_TOKENS` since any
    3-day rest gap are 60%+ empty or timed out, then resets the measurement window after rest.
- **Halving `max_tokens` on `never_fits` checks `cut_closed` at the halved budget before calling (#840).** Since
  2026-11-10, 424 `groq-qwen3-8-27b` calls re-asked cells at 4,000 after a 4,000 reasoning cut because
  `build_ladder_queue` checked `cut_closed` at 16,000 before `never_fits` halved `fit_cap` to 4,000. `attempt.run_one`
  now checks `cut_closed` on `sent_tokens(lane)` inside the try loop and returns `error_cut` with zero calls.

## 2026-12-16

- **A thinking lane that keeps coming back empty gets 32,000 output tokens, as well as the low-effort ask.**
  - Why: `openrouter-muse-ember-1-1` re-proved 299 of 466 ladder calls on 2026-12-11 and first-solved two problems,
    then came back empty on 7 of its 16 relay calls on the open problems, the last 6 in a row, which benched it from
    the relay for 3 days. Every empty one spent the whole 16,000 on thinking.
  - Measured 2026-12-16 through the deployed router with this repo's client, the relay's own prompt and settings on
    `imo_1984_p6` and `amc12a_2021_p25`: at 16,000 tokens 0 of 3 returned text (medium twice, low once; the low call
    used the same ~16,000 thinking tokens, so the low ask alone did not shorten it). At 32,000, 7 of 7 returned a
    fenced Lean proof (medium 4, low 3; 12,000-28,500 thinking tokens, 66-137 s; one reached the limit with its proof
    written). **Not measured: whether Lean accepts any of them**, and no lane but this one was tried.
  - What changed: `relay.DRY_MAX_TOKENS` (twice `MAX_TOKENS`) for a reasoning lane in `RUNNING_DRY`
    (`attempt.lane_max_tokens`), and its cold tries ask the 240 s bound (`attempt.ladder_call_s`), since answers took
    up to 137 s. The 2026-10-07 read ("a bigger budget does not stop a model that thinks until it runs out") stands
    for the lanes it measured; this lane stops between 12,000 and 28,500.
  - Reach, read from the ledger the same day: 11 reasoning lanes are dry now, so all 11 get the larger budget on
    their next job. A lane whose provider cannot fit it is halved back by the existing `never_fits` handling. A
    cell closed by a reasoning cut at 16,000 reopens at the new budget (`ladder.cut_closed`, by design): up to 571 cells across 7 of those lanes, beside 2,755 already owed.
  - Residual: a lane that answers again at 32,000 stops counting as dry and goes back to 16,000 until it runs dry
    again. Left as is, so each lane keeps being measured at the normal budget.
  - Re-check: the first relay run after muse-ember's bench lifts (2026-12-17 about 06:12 UTC). If the dry lanes'
    rows at 32,000 are still mostly empty or timed out a week on, take this back out.

## 2026-12-13

- **The weekly re-solve series keeps its lane and pins thinking off: a new series, `agnes-agnes-2-5-flash@none`.**
  The old series (`agnes-agnes-2-5-flash`, provider default thinking) ends with its rows as measured.
  - Why: the provider's default moved under the pin. Same prompt, same 4,000-token budget, no code change on either
    side: the lane answered about 58% of this job's calls through the week of 2026-11-23, 138 of 374 the week of
    11-30, and 12 of 909 the week of 12-07, with 868 cut after spending all 4,000 tokens on thinking (kumori's usage
    table, read 2026-12-13). A bigger budget is not shown to help: the relay's 16,000-token calls to the same lane
    were cut on 11 of 12 recent tries.
  - The control: Agnes 2.5 Flash has an on/off switch only (`chat_template_kwargs.enable_thinking`,
    AgnesAI-Labs/AgnesAI-Models#130). kumori sends it off for an explicit `reasoning_effort: "none"` on this model
    since kumori fa0bcfb5 (2026-12-13); every other effort and model goes out unchanged.
  - Measured 2026-12-13, this job's own prompt at 4,000 tokens, temperature 0.2: through kumori's adapter, off
    answered 3 of 3 and default 0 of 3 (all 4,000 tokens thinking, no text). Through the deployed router with this
    repo's client, 6 of 6 admitted calls came back with `effective_reasoning_effort: none`, no thinking tokens, and
    an extractable proof (one ran to the 4,000 limit). **Not measured yet: whether Lean accepts those proofs.** The
    first run of the new series is that measurement.
  - How it is kept apart: a pin is `backend` or `backend@effort` (`toolscore.lane_call`). The whole pin is the lane
    name in every row, key and report, so the two series never share a line; `request_config` records
    `reasoning_effort`, and each row's `inference` carries what the router says it actually sent.
  - Rejected: re-pinning to another lane (changes the model as well as the setting) and pausing (no series at all,
    when the same model still answers with the switch off). Read before building by Codex
    (20261213T165000073964Z: same lane, new series, `none` only).
  - Re-check: if the first week's accepts on the previously solved problems are near zero, the series measures
    nothing useful and is paused or re-pinned under the 2026-10-24 rule.

## 2026-12-07

- **Claude Haiku 5.5 passes 11 of the 14 open minif2f/test problems the free pool could not; the local 8B prover
  passes none.** Measured 2026-12-07, local runs, every candidate Lean-checked in one ghost TUF job per round
  (`check_on_tuf.py`, pinned Lean 4.33.1 + Mathlib, canary_broken rejected and canary_sorry flagged in every job), plus
  static checks (exact statement and header, one theorem, no banned tokens) and `#print axioms` standard only.
  - Bare (statement only, no blueprint, hints or tools), 2 tries x 14: 10 of 14 problems, 14 of 28 tries; 6 tries
    returned no code (the reply said it could not run Lean). TUF 1,390 s.
  - Plus one Lean-error repair round on the 4 misses (up to 2 rounds, 12 calls): `imo_1985_p6` passes on both tries
    in round 1, so 1 of 4. `amc12a_2021_p12` compiled in round 2 but uses `set_option maxHeartbeats` and fails the
    static check; not counted. `amc12b_2021_p13` and `imoshortlist_2007_algebra_p6` returned no usable code.
  - Same open set, other tiers: Goedel-Prover-V2-8B on TUF/ROG, Dec 6, 0 of 99 tries (k=8 sampling, correction,
    repair); the free API ladder made 2 first-time solves Nov 16 to Dec 6 (accepts/answered 302/3,839, 48% of graded
    tries lost before the kernel). On Dec 5 a 3-problem pair showed no blueprint lift for Haiku (3/6 bare, 3/6
    blueprint); the one measured blueprint lift is the Goedel-8B pilot (0/2 cold, 1/2 blueprint, Nov 22-26).
  - Read: these problems were open to the free pool, not hard for a small Claude model. Haiku sits near ceiling on
    them, so tool lift shows only on the 4 misses (1 of 4 from the repair round, n = 4).
  - Caveat, confirmed by the kumori window (kumori `dev/tools/work_ask.py:71`): `work ask claude` runs
    `claude -p --permission-mode plan` under the user's config, so the maintainer's global CLAUDE.md, rules and hooks
    were in context, and plan mode explains the 6 refusals. "Bare" above means "Haiku through Claude Code with no
    proof tools", not model-alone. Both arms share that path, so the 10/14 vs 11/14 pair holds as a comparison. A
    model-alone arm needs a clean harness (direct `claude -p` with its own system prompt, limited setting sources,
    no plan mode).
  - `numbertheory_exk2powkeqapb2mulbpa2_aeq1` posted as Andy's hand-off on #69 on his typed yes and accepted by the
    kernel (issuecomment-7494542144). This is not held under the 2026-11-21 rule: that rule held back a frontier
    director's proofs, while Haiku is the small-model result the project measures, and it is labeled by model. The
    other 10 hand-offs are drafted locally and post only on a typed yes each.
  - Artifacts (gitignored, maintainer checkout): `.lake/guided/haiku-open14-2026-12-07/`,
    `.lake/guided/haiku-repair4-2026-12-07/`, `.lake/guided/haiku-paired-2026-12-05/`.

## 2026-12-03

- **The Ministral size series is closed, not re-pinned (#191).** Mistral's API went paid-only on 2026-11-25 (every
  key 402; kumori b3c04674 retired its lanes), kumori has answered `404 unknown backend` for all three rungs since
  2026-11-28T16:38Z (180 `lane_gone` rows in `ledger/speed`), and every attempt run since went red on GONE_EXIT (10
  runs, 46166006750 to 47107097283). The rungs move to `ENDED_SIZE_LANES`; their rows stay as a closed series
  (3B/8B/14B, 2026-10-24 to 2026-11-27). Not re-pinned: as of 2026-12-03 no free family on kumori has three clean
  sizes (Qwen3, Gemma 4 and Llama 3 show one or two, mostly fine-tunes), and a new family is a new series by the rule
  above. The weekly series on `agnes-agnes-2-5-flash` (active) continues.

## 2026-11-28

- **open14: Goedel-Prover-V2-32B against its 8B on the open problems, pre-registered (#534).** The 32B's only open
  reachable problem (amc12a_2008_p25) fell on 2026-11-26 (run 46146645143, re-judged clean on check run 46165787223),
  so `reachable.json` holds nothing open to serve. Design (Codex 20261128T162024081952Z, T164538306418Z DISAGREE f4-f6,
  T165834111177Z AGREE): the 14 problems open when `ledger/experiments/open14-k32/manifest.json` freezes (no matching
  proof in the two archives `tools/reachable.py` checked, as of 2026-10-21), 32 samples per arm, both arms on Kaggle's
  TPU v5e-8 at the smoke's settings (16,000 tokens, T 1.0, top_p 0.95), revisions pinned in `hf_prefetch.PINS`. The
  cohort is never filtered by openness after the freeze. Every answer judged raw and through the Lean-only chain.
  Primary: per arm, problems with a chain accept at equal samples; raw separately; unbiased pass@k (1, 8, 32); tokens
  and seconds beside. No lift claim at n = 14 near a zero base rate, and every accept is provisional until re-judged by
  check.yml's rejudge input. Run by `prover_pilot.yml exp=open14`, 32B first. Estimate (from the 11-25 smoke's 51 s an
  answer): 32B about 6.4 h of TPU, 8B unmeasured on this kernel.

## 2026-11-25

- **The guided pilots' cold control runs the whole theorem as a one-hole blueprint, at the guided arm's sample count,
  on a pinned revision (#712).** Before any comparative read of pilot-guided-kaggle-held-2026-11-21a and -21b, the
  same prover tries each whole theorem with no blueprint: 48 samples on amc12a_2008_p25 and 40 on
  numbertheory_exk2powkeqapb2mulbpa2_aeq1, the guided arms' generated totals (manifest
  `ledger/stall/pilot-cold-kaggle-held-2026-11-25.json`). The theorem's conclusion is the one statement
  (`blueprint.cold_doc`), so the cold arm meets the same lemma-file prompt, Lean's recipes first, the free chain on every
  reject and the same judge, and differs only in the split. Not chosen: the plain prover batch, which chains at most 6
  rejects and runs no recipes, so the arms would also differ in tools. Earlier cold tries (32 samples each, 0 accepts)
  are context only: unpinned revision, a capped chain, and a TPU for one. The kernel now pins the revision any guided
  manifest freezes (dfd02e62, the Hub's main since 2025-08-09), and the judge refuses answers from another revision.
  That the guided arms loaded the same revision is inferred from the Hub's history, not recorded. The read is set in
  the manifest beforehand. A cold accept on amc12a_2008_p25 removes the guided solve as evidence of a solve advantage.
  A cold miss there is consistent with help on one problem, and supports no rate or tool-lift claim. Truncation is
  inconclusive. Codex 20261126T031314924868Z AGREE on the design; 20261126T031946844277Z DISAGREE only on the
  dispatch (the schedule sends no canary), so the GPU canary is dispatched by hand.

- **Held proof text is kept in three private copies, and the public ledger hashes are its commitments (#712).** As of
  2026-11-25 the held text (the guided runs' holes files, the hint proofs and the accepted `amc12a_2008_p25` proof,
  7 files, 68,489 bytes) lived only in Actions artifacts that expire 2027-02-14 to 02-20. It stays private, by the
  2026-11-21 entry. This follows the 3-2-1 backup practice: the maintainer's checkout (`.lake/guided/artifacts/`,
  untracked), a private repository in the org, and a private bucket in the kumori project. The bucket has uniform
  access, public access prevention, versioning and a 365-day retention policy, left unlocked because locking is
  irreversible. Its project-viewer and project-editor convenience bindings were removed before any upload, so the
  bucket policy shows owner bindings only (the project has no parent org or folder). The org has one member and no
  outside collaborators. Each copy carries `SHA256SUMS` and a `MANIFEST.json` naming the source run, the artifact
  and the ledger file holding each hash: six of the seven are committed in `ledger/stall`, and the hint-proofs file
  has per-sample hashes only. The bucket copy also carries `GENERATIONS.txt`. Checked: fresh downloads from both
  remotes pass `shasum -c` 7/7, and an appended byte fails it. Deleting a live object only makes it noncurrent
  (seen, then restored byte-identical), and deleting a generation is refused until 2027-11-25. That makes this
  protection against accidents, not WORM storage that an admin cannot remove. Codex 20261126T030134726234Z DISAGREE:
  its f1 (one file wrongly listed as unhashed) and f2 (inherited bucket readers) were both taken. Round 2
  20261126T030322949421Z UNSURE: no new defect, and the IAM audit it could not run was done here.

- **The 32B loads a mounted Kaggle mirror, hash-checked, and never downloads onto the TPU VM's disk (#534).** As of
  2026-11-25 every 32B batch with an error on record died reading the vllm-tpu venv in /tmp after the 65 GB download
  landed on the same overlay disk: 20261101T1916 `libstdc++.so.6: failed to map segment`, 20261117T2047 `No module
  named vllm.config.scheduler`, 20261121T1549 `No module named vllm.utils.ompmultiprocessing` and then `OSError [Errno
  5] Input/output error` on `/tmp/vllm-tpu/.../ray/dag/__init__.py`, 53 min into loading, after both import probes had
  passed (ledger/prover-beats). 20261024T2034 failed in the probe's torch import after the download, and
  20261023T1659 died with no error kept. The 8B (16 GB) runs on the same path. That storage is the cause is a
  hypothesis these records support but do not prove (Codex). Changed: for the 32B, prover.py sets kernel-metadata
  `model_sources` to `mykhailynabondarenko/goedel-prover-v2/transformers/32b/1`, a public Apache-2.0 Kaggle Model whose
  23 loaded files match pinned revision 851bf85d at exact sizes (Kaggle API, read 2026-11-25). The kernel finds it
  under /kaggle/input and checks every file's LFS sha256 or git blob sha1 against the pinned revision. It stops if the
  mirror is absent or differs, with no fallback to the download. The 8B still downloads. This follows kaggle-tpu-lab,
  which loads Qwen3.8-27B's 55 GB from a mounted dataset in 3 min. The next smoke settles the hypothesis: a clean
  load supports it, and the same death reading a mount clears the disk. Tests fail first (3 red without the kernel
  change); all tools/test_*.py green. Codex AGREE 20261125T182811031376Z; its f1 (empty hub metadata passed
  verification) fixed in this change.

## 2026-11-21

- **A frontier session's whole proof is a blueprint source first, a hand-off second.** As of 2026-11-21 this window
  (Claude, directing) wrote whole proofs of three stalled problems, each passing Lean 4.33.1 against the exact target
  on TUF: `mathd_numbertheory_451` (posted as Andy's hand-off on #32, judged and recorded as `volunteer-7069658418`),
  `amc12a_2008_p25` (judged file sha256 `ef062da8…8c1b`) and `numbertheory_exk2powkeqapb2mulbpa2_aeq1` (`93a10057…23f5`).
  The last two are held, not posted (Andy, "do it", on this reasoning): the project measures whether free and small
  models compete with better tools, and a director's solve says nothing about that while closing the problem takes
  it out of every later free try. Each held proof becomes a blueprint instead: its lemma statements (propositions
  only, the 2026-11-09 gate rule) go through `tools/blueprint.py --gate`, and the free Kaggle prover fills the holes,
  paired as in `pilot-guided-hints-2026-11-18`. The held proofs stay in the maintainer's checkout (`.lake/guided/`,
  untracked) until a filler run is judged; posting them stays possible. Not a claim about any lift yet.
  The gate now runs in `.github/workflows/blueprint_gate.yml` (by hand, no secrets, artifact out): it needs Lean and
  POSIX, and no compute runs on the Mac since 2026-11-19.

- **Deploy cleanup incident receipt, observed in this window.** The retry that published `a8f937d6`
  (`deploy "prover: canary auto-release and held-leg report (retry of the push after rebasing on a bot ledger commit)"`)
  printed the following after its push:
  ```
  pid  39957  up     08:33:19  dos_bros                                  Python -m tests.preview
  stopped 1 of 1
  ```
  This is the deploy tool's reported action, not independent verification of the process's history.
  Kumori owns the shared cleanup fix (reply `ma43b935073f` confirmed the selector lacks project/live-window
  ownership checks). Deployment was held until kumori changed the canonical end-of-deploy call to
  `cleanup(dry_run=True)` (message `mea66c38d36e`); this window independently read the applied call and
  tested the actual cleanup function with synthetic leftovers: report-only makes zero stop calls,
  while the non-dry-run control calls stop. No real process was signaled by this check.
  The pending TPU probe follow-up stops on timeout or absent version receipts and after a failed post-download
  retry; 86 prover tests pass. Review `20261121T171112708198Z_claude` agreed; its shutdown-log and stale-comment
  follow-ups were addressed and the suite rerun.

- **A passed GPU startup canary releases its batch itself, and a held Kaggle leg is reported every day it lasts
  (kumori #712).** As of 2026-11-21 the last first-time solves were 11-10 (24 on 11-08 to 11-10; 362 of 378, 16 open,
  each with 419 to 747 tries). The one route aimed at the open set, the guided hint batch, failed on 11-18 (a vllm
  warmup import), was fixed the same day (830ca750), and its one-sample canary `smoke-gpu-20261118T0225` passed, then
  sat at `smoke-complete` until 11-21 because the release needed a session and none came back; the daily report named
  the failed batch only on the day it failed. Released by hand 11-21 15:22Z (run 44918863321, Kaggle version 38, batch
  `guided-pilot-guided-hints-2026-11-18-20261121T1522`, 96 samples). Now: `tools/prover.py canary-ok` is the review
  (exactly one nonempty sample, the owed manifest's model and revision, the vllm `prover_kernel.py` pins); a match
  sets the run to push, a mismatch fails every run until read. One canary releases one push: a line in
  `ledger/prover-beats/released.jsonl`, published and confirmed on main before the push, as the 8B replacement's is
  (Codex 20261121T152957633979Z DISAGREE f1: the same COMPLETE canary read back twice pushed twice; fixed, AGREE
  20261121T153328087452Z after running the push step's shell both ways). `daily_report.kaggle` adds `held` (per leg,
  the newest failed batch with no batch finished after it) and the brief leads with it from one day on; a batch still
  generating is not in the ledger, so a hold can read a few hours long after the push that ended it. A hand dispatch
  with `push` still bypasses the canary review, on purpose. What this does not do: fix a failed batch. That still
  takes a session; the report now says so daily instead of once. Tests fail first on 8 mutants; 137 pass.

## 2026-11-17

- **Rebuild diagnostic 44183635511: all three fresh-process arms agree on one runner (#477).**
  Current code, pre-refactor `8626fe5b`, and current code with early `anndata` import each produced
  `as_written` prefix `a20097f6` and `float64` prefix `5b51084f`. Full receipts, package freeze and CPU
  details: `ledger/sources/openproblems-rebuild-44183635511/`. On this runner neither the refactor nor
  the import-order change explains the earlier `c65c66fa` result. Cross-runner numerical variation remains
  a hypothesis, not a verified cause. Expected fingerprints and disabled production workflows stay unchanged.

- **openproblems: the GEO rebuild has the same cells and features and scores within 2e-5 of the recorded reference,
  but not its bytes, so by the 11-05 rule it is a separately versioned benchmark (kumori #477).** The bucket still
  answers 403 (daily probe, 12 days), task_predict_modality#85 has no reply, the 11-12 checkpoint passed with no
  recovery route. Built `tools/openproblems_rebuild.py` and `openproblems_rebuild.yml` (by hand): GSE194122's
  processed CITE-seq file from NCBI's FTP (616 MB, sha256 b9b50fad...8a5f361), upstream's loader, log_cp and prot_clr
  unchanged at datasets ee5575cb, the training half of the task's process_dataset ported (it draws nothing at
  random), then the task's knnr_py on the site-1 validation split. Run 44174311944, 5 min 6 s, receipt and pip
  freeze in `ledger/sources/openproblems-rebuild-44174311944*`: 90,261 cells, 66,175 training cells (the number
  the S3 files had), 13,953 genes, 134 proteins. Reference on validation, recorded on S3 / rebuilt with 64-bit
  layers / rebuilt as written (32-bit): rmse 0.969152 / 0.969138 / 0.969137; mean Pearson per cell 0.785681 /
  0.785698 / 0.785699; pred_fp e88684e2 / 58606915 / c65c66fa. Neither variant reproduces the digest:
  `not_reproduced`. What that does and does not say (Codex 20261117T205540499338Z DISAGREE, f1 f2 taken): this
  reconstruction, with scanpy 1.13.0, muon 0.2.1, anndata 0.13.4 and no R step, did not reproduce the reference's
  prediction; it is not a finding that the deposit differs from the S3 split, whose processing versions are not
  recorded anywhere we can read. Both metrics sit inside REF_TOL (1e-4), the band unseeded reference runs moved in
  before 11-03, but the rule was bytes, and a row's bootstrap interval is against one reference's predictions. So:
  the 91 rows scored on the S3 files stay as they are and are never pooled with rows on the rebuild; work resumes
  only on the rebuild as its own version, with its own reference, after its design is reviewed (test files need
  upstream's R sampler; the #598 pairs and the C2 arms restart on it). Not chased further: the historical library
  versions (open-ended, nothing to check a guess against but this same digest).

## 2026-11-16

- **Guided batches keep what they close, and a second batch continues the first (kumori #574).** The first Kaggle
  guided batch closed holes 2 and 4 and kept their proofs nowhere: the raw samples sat in the kernel's output and hole
  2's repaired body in nothing at all. Built: `prover.judge_guided` writes every closed hole's lines to
  `holes-<batch>.json` in the run's artifact (the holding place DECISIONS 2026-11-09 gave guided text; six hole
  bodies are the solve, so never ledger/, verified/ or the site), the row carrying each hole's hash; a later
  manifest's `carry` names that artifact by run and sha256, the workflow downloads it before any Lean runs, and
  `blueprint.fill_samples` judges each carried body again on its hole's lemma, never repaired, credited to its first
  closer (`carried:<batch>`, `carried_from`). A manifest's `holes` exports only the open ones. Workflow input
  `rejudge` judges a finished batch again for its holes file only; the committed row is not rewritten. **Backfill,
  run 43811256358: holes 2, 4, 5, 6 closed again** (hole 2's free-chain repair reproduced), the artifact step's
  first real upload. Codex's call on what to sample next (20261116T051804114308Z q2): not more samples of hole 1
  whole (8 samples: 3 with a sorry, 3 dead on the old `∑ x in s` syntax, 2 other rejects) but a **sub-blueprint**:
  the guide gave 6 propositions for hole 1's own lemma (ask 20261116T053703313021Z), gated with
  `blueprint.py --gate --hole 1`; `kaggle_work`'s `sub` exports its holes and `judge_guided` fills it first, its
  assembled and accepted proof becoming hole 1's body (`sub-blueprint`), which the parent judges again. Two tool bugs
  found by using it, each with a test that failed first: `split_signature` cut at the last top-level colon, inside a
  conclusion that starts `∀ m : ℕ,`; and the gate's one closing line dies when an early closer runs out of
  heartbeats (`first` does not catch it: aesop timed out, grind alone closes hole 1 from the six in 13 s), so the
  gate now tries each closer apart and the blueprint records its own `final`. Lean's recipes alone on the six
  sub-holes, locally: 1-5 open, 6 closed by grind. Rows carry `guide_rounds` (2 here: 12 propositions for one
  problem); try mode stays `guided`. Codex: 051804114308Z AGREE (design), 055155373979Z DISAGREE (a batch cut before
  the first sub answer read as complete; confirmed, fixed), 055619070147Z AGREE. **Frozen and sent:
  `ledger/stall/pilot-guided-kaggle-2026-11-16.json`**: hole 3 and sub-holes 1-5, 8 samples each (48, the first
  batch's budget, about 2 GPU h, $0), holes 2, 4, 5, 6 carried. Feasibility only, one problem, no claim. Residual
  (Codex f1, three rounds): held proof text lives only in artifacts that expire, the carry file on 2027-02-14;
  durable preservation is decided before then. Not yet verified in Actions: the carry download step and a kernel
  batch with `sub` entries. Seen there and built the same day: three of hole 1's eight samples stopped at
  `∑ x in s`, the binder form Mathlib retired. `subgoals.try_body` now judges a rejected body once more with `∈`
  (`modern_binders`, no model, before the free chain, marked repaired with the rewrite as its reason); on real Lean a
  body in the old form is rejected as written and accepted through it. It applies to every lane's hole proofs and to
  the second batch's judging, which the manifest records as an amendment made before any judging. Not measured: how
  many of the three old samples would have passed past that line.
   **Read of the second batch, 2026-11-16 17:58Z** (run 43917149539, started by hand: GitHub's 2-hourly schedule had
   not fired since 07:20Z; row `ledger/stall/guided-pilot-guided-kaggle-2026-11-16-20261116T1515.jsonl`): not solved.
   The carry worked in Actions for the first time: holes 2 and 4 were downloaded, re-judged and accepted
   (`carry_failed` empty), holes 5 and 6 closed by Lean again. Hole 1's own blueprint went from 1 of 6 closed (Lean
   alone, local) to 3 of 6: sub-holes 1 (a prime divisor exists) and 4 (the divisor sum of p^3) each closed by the
   prover's first sample unrepaired, 6 by Lean; sub-holes 2 (p^2 divides m gives m = p^3), 3 (m = p*q) and 5 (the
   divisor sum of p*q) took 8 samples each and failed, so hole 1 stays open. Hole 3 of the parent: 8 more samples, 7
   rejects and 1 Lean timeout at 300 s, which is why the row reads `judging_complete: false` with
   `judge_unfinished: [3]` (16 samples over two batches, none accepted). No sample was repaired by the binder
   rewrite. Nothing truncated; 48 samples generated as planned. Held hole bodies: artifact
   `prover-guided-43917149539-1-gpu` (expires 2027-02-14), holes file sha256 419c2335...7f4362. One problem, guided,
   two guide rounds: feasibility only, no claim. Next: the four open pieces are parent hole 3 and sub-holes 2, 3, 5;
   more cold samples at this size have now failed 16 and 8 times, so the next round splits them again or changes
   their statements rather than sampling more.
   **Third round, built the same day:** a blueprint can now belong to any hole, and to a hole of such a blueprint
   (`blueprint.py --hole 1.2`; manifest and held file `subs`, a tree; rows list each blueprint's read under `subs` by
   `path`; the first form `sub` is still read for carry). A blueprint whose lemma already has `bp_` hypotheses names
   its statements `bq_`, and one that would reuse a hypothesis's name is refused at export. The guide (Codex, four
   asks) split hole 3 into 4 propositions and holes 2, 3, 5 of hole 1's blueprint into 5, 6 and 3; all four passed
   the gate. Run locally on real Lean with no samples, all seven held bodies were accepted again through the tree and
   Lean alone closed 3 of the 18 new holes. Manifest `pilot-guided-kaggle-split-2026-11-16` frozen: 15 holes x 8
   samples, about 4.7 free GPU h, three guide rounds (30 propositions), feasibility only. Codex
   20261116T193206464578Z AGREE.
   **Read of the third batch, 2026-11-17** (batch `guided-pilot-guided-kaggle-split-2026-11-16-20261116T1935`,
   judged by run 43986556758, started by hand 00:18Z; row
   `ledger/stall/guided-pilot-guided-kaggle-split-2026-11-16-20261116T1935.jsonl`): not solved. The kernel ran 198
   min on 2 x T4 and generated all 120 samples (767,103 tokens); nothing truncated, judging complete, one sample with
   no complete proof (blueprint 3, hole 2). Every carried body was re-judged and accepted through the tree
   (`carry_failed` empty at every level: parent holes 2, 4; holes 1, 4 of hole 1's blueprint). Of the 18 new holes
   12 closed: 3 by Lean, 9 by the prover (7 as written, 1 after the free chain, 1 after the sum-binder rewrite, its
   first use on a real sample). By blueprint, closed of holes, with what stays open: 1.2, 4 of 5 (hole 2); 1.3, 3
   of 6 (holes 2, 3, 5); 1.5, 2 of 3 (hole 1); 3, 3 of 4 (hole 2). Each of the six open leaves took 8 samples and
   failed (the three of 1.3 with 8 rejects each). No blueprint closed whole, so holes 2, 3, 5 of hole 1's blueprint
   and parent holes 1 and 3 stay open and the top row is unchanged from the second batch. Held bodies: artifact
   `prover-guided-43986556758-1-gpu` (expires 2027-02-15), holes file sha256 f2086781...877b01e. One problem, three
   guide rounds, feasibility only, no claim. What the three rounds show so far, as counts and not a rate: open
   leaves went 2 (after round 1) to 4 (round 2) to 6 (round 3) while closed holes went 4 to 7 to 19; splitting
   closes most of what it makes and has not yet closed a parent.

- **The 240 s rule for slow lanes stays, as a lab judgment; the 11-08 comparison it was to be decided by is
  inconclusive (kumori #658).** The frozen rule (2026-11-08 below) asked for whole-ladder accepts per run-hour not to
  fall and the slow lanes' accepts per call to rise. As frozen, ladder-x3: before (11-01T00Z to 11-08T22Z) 35 runs,
  180.5 run-hours, 7,527 calls, 1,492 accepts, 8.3 per run-hour, 0.198 per call, 1,386 timeouts; after (11-08T22Z to
  11-15T22Z) 32 runs, 160.0 run-hours, 5,162 calls, 441 accepts, 2.8 per run-hour, 0.085 per call, 710 timeouts. (My
  before is about 3% more calls and 8% more accepts than the entry's 34 / 176.0 / 7,297 / 1,376; why is not found.)
  The first leg cannot be read: on 11-09 the ladder stopped asking the 214 targets Lean's baseline proves, so its
  target set went from 378 to 164 the day after the change. On the same 164 targets: whole ladder 244 accepts of 4,254
  calls (0.057) before, 147 of 4,086 (0.036) after, a fall that is not attributed and is accepted as unresolved (cells
  deplete as lanes finish their tries; cut cells closed 11-09). The slow lanes on those targets: Sea Lion 27B 6 of 336
  (0.018, 85% timed out) to 14 of 362 (0.039, 73%); iteracompute Qwen3 27B 0 of 150 (96%) to 3 of 217 (0.014, 6%);
  requesty Gemma 4 31B 0 of 127 (94%) to 8 of 201 (0.040, 31%). In the week, 36 accepts came from answers that took
  over 120 s by `upstream_answer_s` (Sea Lion 19 of its 44, Gemma 10 of 17, iteracompute 7 of 8), which a 120 s bound
  cannot return. Kept on that evidence. Not claimed: a whole-ladder gain, or that the longer calls cost nothing
  (displacement of other calls is unmeasured). Revisit if a lane's 240 s asks stop producing accepts past 120 s. Codex
  20261116T014040030315Z DISAGREE, three findings re-run and confirmed: I had counted late accepts by `call_seconds`,
  which includes lock waits and retries (34 and 16 where the answer times give 19 and 10); I had read 30% average
  worker occupancy as "nothing displaced", withdrawn; and see the next entry. 014355212128Z AGREE.
- **The ladder's default of 4,000 output tokens stays (kumori #658).** After-window ladder-x3: 2,798 calls at 4,000,
  667 ended `length` (24%), all rejects. Of those, the first Lean error sits at line 16 at the median and at or before
  line 30 in 443 of the 631 with a positioned error; 6 reasons name the end of input; 32 had no fenced proof. The 51
  accepts at this budget used 133 output tokens at the median, 1,402 at p90, 3,121 at most. An answer that reaches the
  cap is long and, in at least 443 of 667, already wrong early. Not measured: whether any of the rest would pass with
  more room; a per-lane trial is the way if it is ever worth the calls.
- **Decompose gets no weekly schedule; one hand run on what is left (kumori #642).** 13 runs, 307 goals: 13 solved, 3
  proved but not spliced, 291 failed; the last three runs (11-05 to 11-09) 61 goals, 1 solve. By the tool's own rule
  (`decompose.tried_by`, which leaves unanswered and deadline-cut goals eligible) the queue holds 128 untried goals,
  12 of them readable goals on 9 of the 16 open problems (I first counted 104 and 7 by treating every recorded goal as
  tried; Codex f3). That is one run, not a cadence: dispatched by hand today, then decompose rests until a queue
  refresh brings new goals. The 242 multi-goal sketches the queue skips are not built into decompose; whether they
  become hole batches for the Kaggle prover is decided after the guided batch above is read. Also read: the tool-lift
  cohort is comparable by the brief's 0.6 rule (ministral-3b 36 problems against 45, 8b 42 against 44, 14b 44 against
  43), which says nothing about its other flags (3b's accept rate down, refusals above targets); the Actions cache is
  one entry, 2.35 GB.
  **The hand run, read (43789067849, 2026-11-16 01:55 to 04:09 UTC, 39 Leanstral asks, $0): 0 solves.** 25 goals on
  10 of the 16 open problems, more than the 12 I counted: 11 goals new to the ledger, 14 asked before and still
  eligible under `tried_by` (earlier asks unanswered or deadline-cut). 24 failed; 1 goal proved but not spliced
  (amc12b_2021_p13, a `sin (π - x) = -sin (-π + x)` step inside a sketch whose own claim, sin x ≥ 0 past π, is false,
  so no splice could have closed the problem). Goal checks: 13 well-formed, 2 rejected by Lean. All runs to date: 332
  goals, 13 solved, 4 proved but not spliced, 315 failed; the last four runs, 86 goals, 1 solve. Decompose rests as
  decided; #642 closed.

## 2026-11-15

- **No ladder cutoff for thinking cuts; the next run is a Lean-trained filler on the blueprint's holes (Andy's
  question: how do we get more, faster, better; the lab's call).** The day's report window (ledger/minif2f rows
  between 4efb7bed and cb03a1a0): 413 rows, 681 call-minutes, 245 of 442 lost before the kernel, five lanes holding
  about 185 of them (openrouter-ernie-5-5-flash 67 cuts at 16,000 tokens, median 56 s; sealion-qwen-sea-lion-v4-5-27b-it
  39 timeouts, median 245 s; groq-qwen3-8-27b 20 cuts at 4,000; requesty-ling-3-1-flash 27; requesty-gemma-4-31b-it 22
  of 22). I proposed a per-run cutoff (3 cuts or timeouts by a lane on a rung stop it there and above). Dropped, on
  Codex 20261115T234113711421Z, both findings re-run by me: the cuts were not re-asks (64 ernie ladder cuts on 64
  distinct cells; `ladder.cut_closed` already closes a cut cell at its budget, and my premise was the stale
  2026-10-07 entry), and replaying the cutoff over the same rows suppresses 30 asks, 29 errors and one accept
  (`algebra_amgm_sumasqdivbgeqsuma`, run 43554432934); ernie's 6 accepts include amc12 and custom, so a cut on a rung
  says nothing about its next problem. Timeouts already park a lane after 3 failures in a row (`ERROR_STREAK_TO_PARK`).
  Read, not built: OpenRouter's catalog on 2026-11-15 lists ernie-5.5-flash-preview with reasoning mandatory and only
  `high` supported, so the `low` we send is not applied; a larger budget for it is its own experiment. Deep-search the
  same day (dev and research profiles; Reddit, HN, StackExchange and Bluesky returned nothing on point for my
  phrasings): OpenRouter's docs and four write-ups give the same fix for an all-thinking reply (raise the budget or cap
  the thinking, never a blind retry); Goedel-Architect (arXiv 2606.06468), Goedel's Poetry (2512.14252), MechMath
  (2603.24465) and Delta Prover (2507.15225) all fill decomposed holes with a Lean-specialized prover or a large
  reasoner, none with 3B-8B chat models, which is what both guided pilots used. So: manifest
  `ledger/stall/pilot-guided-2026-11-15.json`, the same problem and gated blueprint, hole lane requesty-leanstral-1-5
  alone, endpoints narrowed to what the rows record. Codex 234449896697Z DISAGREE (arm A is not patient; no durations
  or refusal causes are recorded; both read in the code and taken out of the manifest), 234650357794Z AGREE. Residual:
  no lane isolation from the ladder, overlap is listed beside the result; a feasibility read, no claim. The Kaggle
  Goedel-Prover adapter is the step after, whatever this run shows.
  **The run (43776896439, 2026-11-15T23:49Z to 2026-11-16T00:01Z): inconclusive by the rule written before it.** Arm
  B: Lean's recipes closed holes 5 and 6 in Actions, as they had locally; 1 to 4 stay open. Arm C: 8 asked, 0
  answered, every one refused `HTTP 503 [provider_busy]` (the lane's provider allows one request at a time); holes 1
  to 4 unattempted, the whole proof not checked. Arm A: 0 of 4, "requesty: share held for other tenants; parked for
  448s". Overlapping attempt run: 43773519397 (the ladder, in progress since 23:12Z). Three router pilots, three
  starved by the ladder on the same lanes; nothing is learned about a Lean-trained filler.

- **Blueprint holes can go to the Kaggle prover, which shares no lane with the ladder (built, not yet run).** A
  manifest in ledger/stall with `"filler": "kaggle"` is one GPU batch: `blueprint.kaggle_work` exports every hole as
  its own file with the earlier statements as hypotheses, `prover.py next` pushes it before any other kind, the kernel
  echoes `guided` on each answer, and `prover.judge_guided` takes those answers before the plan, goal and problem
  branches, so no Recorder, verified/ file or site call is reached. `blueprint.fill_samples`: Lean's recipes first,
  then each sample in order through `subgoals.try_body` (the judge, then the free chain; the same step a lane's
  reply gets), rows to `ledger/stall/<batch>.jsonl`, arm K, try mode guided, an accepted text to SB_GUIDED_OUT (now
  an artifact step in prover.yml), its hash in the row. Kept apart in the row: samples generated, read with a proof,
  read without, never needed; a hole with no samples (unattempted); a batch the GPU budget cut short (truncated);
  a sample or the whole proof Lean did not finish judging (judge_unfinished, judging_complete). A blueprint or target
  that is not byte for byte what was exported judges nothing. Codex 20261115T235234646209Z AGREE (design; f1 artifact
  retention and f2 truncated batches, both built), 20261116T000117894936Z AGREE (code; f3 a judge timeout read as a
  failed hole, reproduced from check.py's return shapes and fixed with tests). 17 new tests, failing first; 288 pass
  across the seven suites touched. Not verified: the artifact step in Actions, and the kernel on Kaggle with `guided`
  entries. No manifest asks for it yet, so nothing runs differently until one is frozen and reviewed.
  **Frozen and sent the same evening: `ledger/stall/pilot-guided-kaggle-2026-11-15.json`**, the same problem and gated
  blueprint, 6 holes x 8 samples of Goedel-Prover-V2-8B on the free Kaggle GPU (0 of the week's 30 hours used at
  23:11Z; about 2.1 hours by the last batches' 160 s a sample), a feasibility read with no control arm and no claim.
  Codex 20261116T001213948778Z AGREE after its own dry run (48 distinct hole and sample pairs through the kernel's
  writing loop, pending 48 to 0, the gate comment carries counts only). Its f4, built with a failing test first: the
  export refuses when the blueprint or target on disk is not the manifest's hash. Its f5, recorded in the manifest
  and not built: an empty answers file stops the workflow before judging, so that case leaves no row.
  **The read (batch guided-pilot-guided-kaggle-2026-11-15-20261116T0016, judged by run 43793035114; a complete read
  by the manifest's rules: 48 of 48 samples generated, no judge timeout): the prover closed 2 of the 4 holes Lean
  leaves open.** Lean's recipes: holes 5 and 6. The prover: hole 4 (the 1837 computation) on its first sample as
  written, and hole 2 (no prime p has 1 + p + p^2 + p^3 in 2010..2019) on its fourth sample after the free chain, so
  prover plus chain. Failed: hole 1 (the four-divisor classification), 8 samples: 3 left a `sorry` (wellformed), 5
  rejects (3 Lean 3 `in` tokens, a recursion depth, an anonymous constructor); hole 3 (the (p+1)(q+1) = 2016 bound), 8
  rejects, all arithmetic steps that did not close (linarith 5, "no goals" 2, omega 1). 21 samples read, every one a
  complete Lean proof of `sb_goal` in form; 27 unread (16 on the holes Lean closed, 11 after an accept). The whole
  proof is not checked: two holes are open. Kaggle: 112 minutes on 2 x T4, 389,131 tokens, $0. So the answer to the
  manifest's question is yes on both counts, for this one blueprint: the samples come back as proofs, and they close
  holes the router pilots never did (those: 13 answers over two runs, 0 holes). Not a rate, not tool lift, no control
  arm. First real run of the adapter: the kernel echoed `guided` on all 48 answers and the rows landed in ledger/stall
  only; the artifact step ran and uploaded nothing, as there was no accept, so the upload of a real file is still
  unexercised. A gap this run shows: the bodies that closed holes 2 and 4 are kept nowhere but the Kaggle kernel's
  own output (version 33), so a later batch on holes 1 and 3 cannot yet assemble the whole proof; carrying closed
  holes forward is the next build, before any second batch.

## 2026-11-09

- **Two open problems fell to the repair tries' first pass through the free chain (#574).** Run 42692259001, the
  frozen 845 repair rejects on the 18 open problems, 10 slices, zero model calls: 843 re-run, B (the fixer alone) 0,
  C (fixer, holes, Lean's automation) 2: `amc12a_2020_p4` from requesty-leanstral-1-5's repair try 95560 (4 steps
  closed by Lean; the model's `S = filter ...` rewrite and a `decide` under maxRecDepth did the rest) and
  `aime_1999_p11` from openrouter-crouton's try 101848 (3 steps closed; the model's telescoping-sum induction and the
  tan injectivity argument stood). Both recorded as fixer+loop with prev_id, verified/ files committed by the run,
  the site's open count 18 to 16. The 843 others: 0 turned. Receipt for the mantra: the tool built from step 1's
  reading (repair tries were never chained) solved two problems 20-39 lanes had been stuck on since September.

- **The stall router: when nothing kernel-verified happens on an open problem for 14 days, hand it to the next tool,
  not more of the same tries (Andy's question, 2026-11-09; the lab's design).** Where the stall is: the 16 open
  problems are all imo, amc12, aime, custom and math-L5; every lower rung has 0 open. What did not lift small lanes
  on them: prompt context (lessons 6 vs 6 on 10-28; 0 of 15 vs 0 of 15 on ministral-8b 11-01, a no-claim run; the
  skeleton schedule 0 of 19 both arms; deep-search 11-08: retrieval context 3 points at most). What did: structure
  the model wrote plus Lean's automation after the fact (step 1 above, and the two solves). Deep-search 11-09
  (research profile, 3 phrasings; arXiv, Reddit, HN empty on all three, canary 18 of 18 sources passing, so the
  phrasing, not the sources): the designs that work split the work by strength. Hilbert (ICLR 2026): a general
  reasoner sketches, a 7B prover and automation fill, PutnamBench teens to 70%. Goedel-Architect (arXiv
  2606.06468): a blueprint of lemmas, each dispatched to a Lean prover, solved nodes kept across revisions, 88.8%.
  Cost-aware routing (2606.04883): failed Lean attempts decide continue vs restart from a new breakdown, 28.9% less
  compute at equal solves. Delta Prover (2507.15225): more repair rounds beat more samples. The dissent, h1 (Meta,
  2610.35962): a frontier model with a plain Lean loop matches these workflows; for us the strong model's role is
  deliberately restricted so small-lane lift is what gets measured. Built: `tools/stall.py` (open, and no accepted
  solve or new distinct verified lemma for 14 days; a reject's error position is never progress: Codex showed the
  same failing proof moves its first error 20 lines when 20 blank lines are added; lemma rows now carry `lemma_sha`
  because `lemma` keeps 600 chars and two long statements can read as one), listed in the daily report, and
  `tools/blueprint.py`, the guide's interface: statements only. Codex, three rounds, each a Lean-executed break of
  the gate before it: 20261109T204513251417Z (a whole proof in the skeleton with two `True` holes passes a
  wellformed-plus-hole-count gate), 204946451069Z (replacing each hole's statement by `True` and requiring a break is
  passed by a `by_cases False` dead branch that references the holes), 205417832903Z (a Lean proposition's text can
  carry a proof term: `(show P → P from id) = id`). So the guide (Codex or Claude, a local session, never a lane)
  writes no proof text at all: it returns 2 to 6 propositions, the tool writes every proof line (`have bp_i : s :=
  by sorry`, then Lean's own closers), and the gate runs three Lean checks: an elaboration audit (`forEachExpr'`,
  any proof-typed subterm that is not a context hypothesis fails; probe 2026-11-09: 4 ordinary statements pass, all
  3 of Codex's proof-term probes fail by name, a bare hypothesis passes, 16 s), a limited duplicate filter (a
  statement automation proves equivalent to the target both ways is no decomposition; a miss drops nothing), and the
  sketch must judge `wellformed` (accept means the statements alone closed it, nothing for a small lane). A solve
  through a blueprint is try_mode `guided`, never "free models plus tools". Pilot contract to come, frozen before
  any run: stalled problems, named tiny/low lanes, budgets; arms the same day (A no blueprint, B blueprint plus
  automation, C blueprint plus automation plus small lanes); whole-problem solves first, hole diagnostics
  (closed by automation, by lane, failed, unattempted, over the queue's cap) apart; a feasibility pilot, no claim.
  Rounds exhausted on f1 with Codex's own call adopted ("a restricted proposition language... an elaboration
  audit"); the residual: a statement can carry most of a proof's structure, which is the decomposition credit the
  guided column records. Not asked of Andy: the lab's call. Then built the same evening: the first gated blueprint
  (Codex as guide, ask 20261109T211612681102Z, 6 propositions for mathd_numbertheory_451, gate PASS; arm B locally,
  Lean's closers alone, 0 of 6 holes), `blueprint.fill` (each hole its own lemma with the earlier statements as
  hypotheses, because the queue's extract_goal clears them; Lean first, then the lanes in turn; failed, unattempted
  and unanswered kept apart), `attempt.py --pilot` and the workflow's `pilot:` branch, and the frozen manifest
  `ledger/stall/pilot-guided-2026-11-09.json` (one problem, lanes ministral-3b-2512, ministral-8b-2512,
  meganova-manta-mini-1-0, arms A cold / B blueprint+Lean / C blueprint+Lean+lanes; a feasibility pilot, no claim).
  Code review before the run: Codex 20261109T213007122693Z DISAGREE (a missing lane shifted the credit to the wrong
  lane; the accepted text would have been committed by publish.py's ledger sweep; silent asks counted as asks),
  213553995086Z DISAGREE (a manifest fix I had claimed was not made), 213749180932Z AGREE. The accepted text of a
  guided solve is held in the run's artifact (SB_GUIDED_OUT), rows carry its hash; how guided solves are shown is
  still to decide. **First run (42704626408 died on YAML indentation inside a two-line `python -c`, no call made;
  42705124685 ran):** arm A realized 2 of 12 planned calls (the sweep skips a lane the router benched, all three
  were, under per-lane RPM spacing); arm B 0 of 6 holes; arm C 12 asks, 6 answered, 6 refused by the same spacing
  and counted against the budget, the 6 answers spent on holes 1-3 (the hardest), holes 4-6 never asked, all 6
  rejected on form first (3 invented names, a Lean 3 token, a stuck typeclass, one unsolved). Starved, not refuted.
  Three fixes, tests first: `attempt.patient` (an ask waits out the bench up to relay.PARK_WAIT_S, before and after a
  refusal), `blueprint.fill` breadth first with lane rotation (round r: every open hole one try from lane (hole + r)
  mod lanes, every hole before any repeat, then two-try passes; Codex 20261109T220030181138Z showed hole by hole, lane
  by lane still starved holes 5-6 with 3 lanes), and the free chain on a rejected hole proof before it counts as
  failed (`subgoals.prove_goal(repair=)`, a repaired try marked `repaired`; closed_by names the lane, summaries show
  it as assisted). Manifest `pilot-guided-2026-11-09b` records the first run's realized counts, the changes, and a
  REQUIRED line before any comparative claim: arm A waits out benches with C's bound and realized budgets are matched
  and reported side by side; until then A vs C is feasibility only. Codex 220030181138Z DISAGREE (f1, fixed),
  220521632877Z DISAGREE (the requirement was not yet in the manifest; a race with my edit), 220656062990Z DISAGREE
  (f4: my claim said the sentence appeared twice, it appears once, at the top level, which Codex calls sufficient; no
  operational objection). Rounds spent; the lab's call: dispatch the feasibility run, residual f4 is wording.
  **Second run (42709087673):** arm A 1 of 12 (lanes benched again), B 0 of 6, C 12 asked, 7 answered, 5 refused by
  rpm_spacing even with waiting; holes 1, 2, 3, 4, 6 reached, 5 unattempted, 0 closed; all 7 rejects form first
  (unknown tactic x2, a Lean 3 arrow, invented names x2, a `#print` token, one linarith) and the chain rescued none (a
  first-line syntax error leaves nothing to repair); manta-mini benched both runs. Two readings. (1) The pilot runs
  beside the 24/7 ladder on the same lanes, so the router's per-lane spacing is shared: realized calls stay a third of
  plan; a pilot needs lanes the ladder is not using at that hour, or its own window. (2) Arm B's Lean tier was a single
  `first | ... | grind | exact?` line per hole and closed 0 of 6; the baseline's 30 recipes run one at a time
  (replay.baseline_one, batches halved on timeout) close holes 5 and 6 by `grind` (local, 2026-11-09 23:00Z): an
  earlier closer in the `first` line ate the judge's time. So two of Codex's six steps follow from the other four by
  automation alone, and the remaining four (the four-divisor classification, the p^3 and pq bounds, the 1837
  computation) are the real work. Fix: fill's Lean tier uses baseline_one per hole. Still a feasibility read, no claim.

- **The chain's rescue of rejected replies holds on other lanes' later replies, by a bar set before the run (#574;
  kumori #691).** Cohort `all-lanes-ladder-x3-2026-11-14`: every answered ladder-x3 reply by any lane from
  2026-11-09T18:00Z to 11-14 on the 164 targets baseline 2 did not prove, 2,307 replies (2,197 reject, 110 accept),
  30 lanes, none Ministral, no filter on lane or outcome. Bar, in ledger/replay/README.md before the run: on the
  report half, at least 1% of rejects accepted after the chain and at least 5 distinct targets. Run 43656630800
  (2026-11-15, complete, zero model calls, tools 278a8cc155): 145 of 2,197 rejects accepted after the chain (6.6%) on
  49 targets from 25 lanes; report half 52 of 1,038 (5.0%) on 22 targets, tune half 93 of 1,159 (8.0%) on 27. So as
  of 2026-11-15 it holds. For scale the Ministral run by half: tune 83 of 1,491, report 24 of 1,336 (1.8%) on 6.
  Not claimed: a like-for-like gain over that run (other and mostly larger models, a later tools version, about
  three in four of these replies were repair tries); a new solve (none of the 49 is open; the 16 open problems are
  all in the cohort and none was rescued); independence of replies (targets are the unit). 20 of the 49 targets also
  had a raw accept in the cohort, 29 had none; 518 rejects stopped one step from done. Residual: `replay.py
  --report` has no per-half table, the half read is from the rows. Codex 20261114T235518274863Z AGREE (design).
- **Small lanes plus the free chain reach targets Lean's automation alone does not; the repair tries never got the
  chain (#574 step 1).** Replay of the Ministral lanes' 2,835 answered ladder-x3 replies on the 164 targets baseline 2
  tested and did not prove (CI run 42663548076, zero model calls): 8 accepted as written (all 14B; this line said 0
  until 2026-11-15, recounted from the result rows), 107 of the 2,827 rejects accepted after
  toolscore.run_chain (fixer, holes, Lean's automation), on 17 distinct targets (3B 7, 8B 9, 14B 12), Lean 3 recovery
  0 extra. Baseline 2 ran every AUTO_TACTIC on each whole goal and rejected all 17, so as of 2026-11-09 this is
  lift over that baseline from the model's structure plus automation, not tools alone. Spot check, attempt 39262
  (aime_1990_p4, ministral-3b): the chain kept the model's `D = x^2 - 10x` substitution and `(D-13)(D-39) = 0`
  factoring, cut its wrong case split, closed 3 holes (grind, nlinarith, nlinarith); kernel axioms propext,
  Classical.choice, Quot.sound. None of the 17 is open, so no new solve. Step 2's premise ("post-hoc repair rescues
  about 0") is false, so the names-up-front Kaggle pilot is not started on that premise. Coverage: 69 of the 107 were
  `repair` tries, which the nightly retro never sees (kumori's ablation queue is cold-only) and the ladder never repairs
  inline (relay tries only): 19,919 repair rejects never chained, 845 of them on the 18 open problems. Built:
  `attempt.py --retro --cohort FILE` (open-problem solves recorded as retro records them; no ablation row, which keeps
  /loop's cold A/C clean), frozen `ledger/replay/repair-open-2026-11-09.jsonl.gz`, and Codex's two follow-ups: a
  comment no longer counts as a kept step (subgoals.kept_steps), and a cohort row whose problem is not open or already
  solved this job is skipped before any Lean. Durable fix left for a kumori session: the nightly queue should include
  repair tries, with try_mode on the ablation row so /loop can split them. Locally, `taskpolicy -b` throttled Lean into
  judge timeouts and a false reject; reruns use `nice`. Codex 20261109T200739796471Z AGREE (f1, f2 follow-ups, fixed).

- **One reasoning cut closes a ladder cell for that budget (#658 follow-up).** After a lane thought until max_tokens
  and wrote nothing (kumori 503 [reasoning_truncated]), the same cell's next try, 2026-11-01..09 (ladder-x3): 53
  cases, 0 accepts (43 cut again, 6 reject, 4 timeout); at low effort 0 of 21. 148 cuts in all (Flint 73, crouton 37,
  Leanstral 1.5 18, groq Qwen3 16), mostly at 16,000 tokens. Deep-search (2026-11-09, 3 phrasings; web, github, arxiv,
  hn, stackexchange, reddit via the custom scraper): vendors advise raising max_tokens or lowering effort (OpenAI's
  reasoning guide; tokenmix.ai 2026; kimik3.io; OpenAI community threads 1359002, 1389166); a measured sweep found
  raising it fails, as the thinking grows to fill the room and ends in a timeout (ml4devs.com 2026-08-24: qwen3.5:4b
  at 1k, 4k, 16k all empty; qwen3.5:9b at 32k timed out); arXiv 2507.04023: larger thinking budgets give diminishing
  returns. Our calls are bounded at 120/240 s, so the proposed 32k Flint trial was not taken. Built: `ladder.is_reasoning_cut`;
  owed_history counts cuts with the budget they were cut at; `cut_closed` closes the cell for that budget (any budget
  when unknown) and reopens it only for a deliberately different max_tokens, not an effort change (0 of 21); in a job,
  run_one marks the cell inside the provider lock and a later try of it, queued or waiting on that lock, returns
  error_cut with no call and no row. The relay is unchanged. Effect when shipped: 79 owed cells close (Flint 47, groq
  Qwen3 16, Leanstral 11, iteracompute 4, crouton 1), up to ~150 calls freed. Codex DISAGREE 20261109T162517332095Z
  (queued later tries still ran; reopening on a budget change), DISAGREE 20261109T163413878925Z (marked after the lock
  was released: a concurrent test showed 2 calls), AGREE 20261109T164128027000Z. 738 tests OK.

## 2026-11-08

- **Crouton's six, and the next small-lane tool is a fixed tactic-skeleton schedule, not lessons (pilot, no claim).**
  The 11-08 retro's 6 first-time solves (amc12b_2002_p4, amc12_2000_p1, amc12a_2021_p22, amc12a_2019_p12,
  mathd_numbertheory_427, imo_1982_p1) are all `openrouter-crouton` (`stealth/crouton-alpha`, tier unknown, first row
  11-06, priced 0/0 on OpenRouter's public models endpoint read 11-08), each after 277-455 judged tries by 50-59 lanes;
  4 cold, 2 through repair. A model's lift, not a tool's: the same-model table stayed flat (ministral-3b 19/45 vs 20/45).
  Deep-search 11-08 (research profile; Reddit via the custom scraper, DDG harvest + Arctic Shift, 3 phrasings, 1
  off-topic hit, 2 subreddits HTTP 422): retrieval-style context adds at most 3 points across 5 models while Lean
  fine-tuning adds 33-38 (Nabi et al., arXiv 2609.34460, 2026-09-28), as our lessons 6 vs 6 found; repair pairs lift
  through training (arXiv 2602.02990: Qwen3-4B 1.1% -> 27.4% fine-tuned); the one no-training lever with a paired win
  is a fixed 16-attempt tactic-skeleton schedule (Burton, arXiv 2601.16172: DeepSeek-Prover-V1.5-RL 37 -> 53 of 244
  pass@16, 19 wins vs 3). Built: `headtohead --manifest` runs a frozen protocol file
  (`ledger/headtohead/manifest-skeleton-pilot-2026-11-08.json`: ministral-3b via the router, alone vs skeleton, 16
  calls, 1024 tokens, temperature 0.6, top_p recorded as unreported because the router sends none, the 45-target
  speed sample, the paper's Appendix A schedule verbatim and checked); the `skeleton` arm asks a chat lane to begin
  with skeleton i (the paper prefix-locks a completion model; each row counts `skeleton_followed`); rows count chat
  POSTs apart from logical calls (`chat_requests`, the client's recovery GETs not counted); a lane-budget refusal is
  one void row and a `complete: false` summary. Pilot only: n=45 has about 9% power for the paper's split (~170 for
  80%, Codex's figures); no lift claim either way, a confirmatory run is sized from it in its own manifest and never
  pooled with it. Verdicts 20261108T152000037394Z (DISAGREE: unfixed endpoint, mining verified/ leaks answers into
  hints, a direct Mistral path skips the router's cost gate; all three taken: no mining, router kept),
  20261108T152326970171Z (AGREE), 20261108T154012903462Z (round 3, DISAGREE: local refusals counted as requests,
  the refused path printed no `complete`). After the third round the call is mine: both fixed to the bar that verdict
  named (tests for 0 requests on a local refusal, the narrower `chat_requests` name, `main()` exercised on a refused
  budget printing complete false, 0 paired, 0 requests; a canary that drops `complete` makes it fail). Residual: the
  arm measures the schedule plus the attempt-16 hint together, not skeletons alone, and not prefix-locked generation.
  Crouton's proofs are kept for a later fine-tune data set and a skeleton miner on a disjoint development corpus. 683 OK.

- **The skeleton pilot moves to Kaggle, on the open checkpoint, under its own lane name.** Run 42496660867 was
  refused by lane_budget before any call (mistral-ministral-3b-2512: 150 calls a day, 1,440 needed), so the router
  cannot host a 16-sample design on a small lane. Now `tools/kaggle_h2h.py` + `tools/kaggle_h2h_kernel.py` +
  `kaggle_h2h.yml` generate the same frozen protocol (`manifest-skeleton-pilot-kaggle-2026-11-08.json`) on Kaggle's
  free T4 x2 from `mistralai/Ministral-3-3B-Instruct-2512-BF16` at revision b6d637bef239 (Apache-2.0), fp16 on vLLM,
  attempt.SYSTEM in both arms with the checkpoint's chat template, top_p 0.95 now settable. Lane
  `kaggle-ministral-3-3b-instruct-2512`, kept apart from the router lane's series: the same weights are not shown equal
  to Mistral's API; both arms share one copy, so the within-run comparison holds. Not through the prover workflow, which
  has no arm in its resume identity and routes unknown models to Goedel (Codex f2). Every sample carries an id
  `<manifest>/<set>/<target>/<arm>/<i>` and its prompt sha, re-derived at judge time; a duplicate, unknown or
  mismatched sample is void and named; a target missing any of its 32 samples is void in both arms; a trimmed batch reads
  complete false (Codex f1). All 16 per arm are generated and judged raw; first_accept_index is the early-stop
  counterfactual, generated/tokens/seconds the actual cost (f4). The pilot's GPU reservation comes from the smoke's
  measured rate x 1,440 x 1.5, never the prover's mixed prior (f3); the push checks the week's quota first. An
  8-sample smoke is the gate. Verdicts 20261108T161803773335Z (DISAGREE), 20261108T162104656262Z (AGREE; f5: test that
  repair never runs, not import reachability; f6: the Kaggle CLI calls live in the workflow, prover.py has none). Tests
  fail first (11, `test_kaggle_h2h`); 705 OK. Also today: CI's lean-build retries only the steps that download (elan,
  toolchain, Mathlib cache), 4 attempts with 15/30/60 s backoff, and runs lake build once; canary run 42498621740
  showed "attempt 1 of 4 failed (exit 22)" then a green build (Codex 20261108T160100530734Z DISAGREE,
  20261108T160945856866Z AGREE). Crouton's proofs need no harvest tool: the ladder already holds 469 of its rows on 288
  targets and 226 accepted proofs in verified/; only rejected texts are not kept (proof_sha only), deferred until a
  fine-tune is planned.
- **Ladder lane settings from the router's error codes: a slow lane's cold try asks 240 s, and the dry and timed-out
  detectors read the new codes (#658). This reverses 2026-11-01's "a longer cold try cannot help the slow lanes".**
  (1) A bug: kumori 4e0f0c98 (live 17:25Z today) answers its own failures as "HTTP 503 [code] : ..."; `relay.EMPTY`
  ("HTTP 502 : unknown") and `TIMED_OUT` ("HTTP 504") matched none of them, so 7 `reasoning_truncated` rows since then
  went unseen. They now also match `[reasoning_truncated|empty_answer]` and `[upstream_timeout|deadline_exceeded]`.
  Cloudflare's HTML 502 from before stays out of EMPTY: it also carried the provider's own 5xx (Codex agreed). So
  RUNNING_DRY picks no lane today and fills as coded rows arrive; Flint (kumori's trace: 195 of 232 failures
  `reasoning_truncated`, 11,938 of 16,000 thinking tokens on average) is the expected first catch. (2) The reversal:
  11-01 held every cold try at 120 s because kumori.ai's Cloudflare zone cuts at 125 s. That evening the shared
  client began fetching the saved answer after the cut (kumori 364afa74), and from 11-02 to 11-08, 13 answers came
  back past 125 s (relay, 240 s asks, `inference.recovery.succeeded`). Since then Sea Lion's cold errors read
  "llm/result/<id> HTTP 504", the rescue fetching the router's own 120 s timeout, so the bound that binds is
  `timeout_s`. kumori allows 240 s for `sparebrains.write` keys on any path (api_v1_llm_bp.py:423, read by Codex).
  `relay.running_slow`: a lane whose last 10 cold calls are at least half timed out asks `relay.LONG_CALL_S` on cold
  tries (picked today: sealion-qwen-sea-lion-v4-5-27b-it, iteracompute-qwen3-8-27b). (3) Not parked: kumori's 48 h
  trace suggested parking lanes failing over 90%, but over 7 days (relay and ladder) those lanes hold some of the
  most accepts per call: groq-qwen3-8-27b 95 of 478, Flint 254 of 946, Leanstral 1.5 186 of 617, Sea Lion 146 of 589,
  against 1-8% on the meganova lanes (accepts include re-proofs of solved targets). **The cost is shared:** attempt.yml
  runs 3 workers and each call holds one, so a 240 s call takes a third of the ladder's capacity for that time, not
  only its provider's (Codex f2). **Measured before/after, ladder-x3 only.** Before, 2026-11-01T00Z to 11-08T22Z: 34
  runs, 176.0 run-hours (first to last row per run), 7,297 calls, 1,376 accepts, 7.8 accepts per run-hour, 0.189 per
  call, 1,349 timeouts; Sea Lion 580 calls, 146 accepts, 351 timeouts; iteracompute 211 calls, 1 accept, 201
  timeouts. After: the 7 days from this deploy, the same three numbers for the whole ladder and for each lane picked
  slow. The change is kept if whole-ladder accepts per run-hour do not fall and the slow lanes' accepts per call
  rise; otherwise reverted, with the numbers. Codex DISAGREE 20261108T215514099971Z (f1 this entry was owed, f2 the
  cost model), both fixed here.
- **The 4B prover pilot's final read: under its bar, no claim (kumori #480).** The 11 owed answers (pushed 11-05,
  run 41944629725) were never judged until today: judge run 42529507767, Kaggle COMPLETE. `prover_pilot.py read`:
  complete, 30 problems, 240 answers, solved raw 13, through the Lean-only chain 16, R = 3 (mathd_numbertheory_175,
  _296, _765), absolute lift 0.1, under the pre-registered bar R >= 5, so no claim; 17,953 s generating, 1,194 s
  Lean, 2,899 s chain. As of 2026-11-08 the chain rescues 3 of 30 for this 4B checkpoint, too few to call. #480's
  re-scoped question (a small model with and without a tool, paired) continues in the skeleton head-to-head.
- **The skeleton pilot's read: an 8-0 split, and a bare tactic with no model proves all 8 (#574; exploratory, no
  claim).** Batch 20261108T1829 (manifest skeleton-pilot-kaggle-4k-2026-11-08, Ministral 3B fp16 on Kaggle T4 x2;
  collect run 42525056941; ledger/headtohead/kaggle-20261108T1829.jsonl): complete, 1,440 of 1,440 samples, 0 void,
  45 targets paired. Skeleton solved 11, alone 3; only skeleton 8, only alone 0, exact sign p = 0.0078; cut at 4,000
  tokens alone 230 of 720, skeleton 129; no proof alone 10, skeleton 3; the skeleton followed in 424 of 720; model
  calls per solve 240 vs 65.5. **Control (2026-11-09, local tools/check.py):** each of the 14 non-empty skeletons as the
  whole proof, no model, on the 11 targets the skeleton arm solved (154 files). Every one of the 11 is proved by at
  least one bare skeleton, the 8 only-skeleton targets included; `linarith` alone proves 7 of the 8, and 7 of the 11
  skeleton solves first landed on attempt 9, the `linarith` skeleton. So, as of 2026-11-09, what the pilot measured is
  how often the 3B model writes out a tactic that closes the goal by itself when handed it, against a free pass that
  tries those tactics with no model; it is not evidence that a skeleton lifts the model's own reasoning. The tool lift
  it does show is the cheap one: a no-model tactic sweep first, the model only on what the sweep leaves (the alone
  arm missed these because it rambled: 230 of 720 cut at the cap). The confirmatory run as designed would measure the
  sweep again, so it is not frozen. A next design, if any, scores the skeleton arm only on targets a bare sweep of the
  same 14 tactics fails, and carries a no-model arm. Pilot rows are not pooled into anything.
- **Tool lift is read off the no-model baseline, which already existed: on it, the weekly small-model receipt is 0
  (#574).** The baseline was there all along: replay run 40123591430 (2026-10-24, lean_env a9df6f095c, tools_hash
  b6dddd8ade) tried subgoals.AUTO_TACTICS (omega, linarith, nlinarith, positivity, decide, norm_num, simp, aesop,
  grind, exact?) on all 378 whole targets and proved 208; only tools/replay.py read it. (My design said no
  whole-target pass had run; Codex found the rows, 20261109T031816634913Z DISAGREE.) Community practice reads an LLM's
  gain over that automation (deep-search 2026-11-09: miniF2F-Dafny, arXiv 2512.10187v3, `grind` alone 79/244 miniF2F
  test; DuoTactic, huggingface Duoia/duotactic 2026-09, a fixed 16-tactic table 32.8% of miniF2F test, its model 0 of
  165; Lean4trace, ICML 2024, automation closes 23.6% of proof states; the skeleton paper, arXiv 2601.16172, has no
  such control). Built: `replay.no_model_set` (the set and its version, the tactic list pinned by tools hash; refuses no
  rows and mixed versions), and every head-to-head summary and the daily speed receipt now carry the same read off it,
  beside the totals and never instead. "Off" means not accepted by that recorded baseline, not proof automation cannot
  (its timeouts read as rejects). As of 2026-11-09 on the frozen solved cohort (ledger/speed, 45 targets, 26 in the
  baseline): Ministral 3B 19/45, off the baseline 0/19; 8B 15/44, off 0/18; 14B 15/43, off 0/18; agnes-2.5-flash
  14/29, off 6/20. The skeleton pilot off it: 19 paired, 0 solved in either arm. So the tool-lift series has so far
  measured whether a small model writes out a tactic automation would have found; a lift claim on small models is read
  off the baseline from here, any new head-to-head draws its cohort there or carries a no-model arm. Not done yet,
  each its own step: extend the baseline with DuoTactic's entries it lacks (ring, ring_nf, field_simp; ring,
  simp_all; ..., gcongr, bound) as a new version with timeouts kept apart; whether the ladder skips model calls on the
  baseline set. Codex AGREE 20261109T032109853848Z (follow-ups: the version guard and the "off" wording, both built).
  727 tests OK.
- **Baseline 2 is the baseline in force, and the ladder sets aside the targets it proves (#574).** `replay --baseline`
  (attempt run 42564725514, 10 slices, ~20 min, id baseline-2-2026-11-09): 30 fixed recipes, the first baseline's 10
  plus DuoTactic's table entries it lacked and the bare skeletons; 378 targets, 214 proved, 164 rejected, 0 incomplete;
  +6 on run 40123591430 (mil_c02_s03_ex04, _ex05, amc12b_2002_p7, mathd_algebra_114, _153, _314; by simp_all; ring,
  gcongr, simp_all; nlinarith), none lost, none of the 26 open proved. Closers: omega 81, grind 36, linarith 32, aesop 20,
  norm_num 12, exact? 11, decide 10. `replay.BASELINE_RUN` now names it. The ladder's spend, tries with
  2026-11-01T00Z <= ts < 2026-11-09T00Z (ladder-x3; accept, reject or error; Codex's bounded recount): on its targets
  3,291 calls, 1,256 accepts, 212 distinct targets accepted (214 attempted); off it 4,302 calls, 252 accepts, 115
  distinct accepted (164 attempted). So 43% of ladder
  calls and 83% of its accepts went where Lean's automation needs no model. `attempt.set_aside_baseline` drops those
  cells from each ladder job, with a log line naming the baseline (not tries, not owed); the freed quota goes to the
  rest. The relay, decompose, head-to-heads and the frozen speed cohort are untouched. **The ladder's raw accepts will
  fall; that is expected.** The daily report's new "Beyond Lean's own automation" table is the read: per lane, calls
  and accepts off the baseline and distinct off-baseline targets accepted, in the report's own window (arrivals since
  the last report). For scale, Codex's recount of 11-01 to 11-08 by timestamp: crouton 663 calls / 462 accepts, off
  341 / 162, 104 distinct; Flint 987 / 261, off 571 / 25, 15 distinct. "Off" counts only targets the baseline tested
  and rejected: an incomplete or never-tested target is neither in nor off (a target added after the baseline gets no
  "beyond automation" credit until the baseline is re-run). Codex: design DISAGREE 20261109T052141160058Z (no
  ladder-specific read existed), DISAGREE 20261109T052900 round 2 (my "8-day window" was the arrival window; untested
  targets counted as off), both fixed; round 3 DISAGREE 20261109T053236006885Z (the ladder totals above had included 361 rows
  of 11-09 UTC under an "11-01 to 11-08" label), corrected to Codex's bounded recount, the shares unchanged (43%, 83%),
  recorded here by the three-round rule. 735 tests OK.
- **Decompose's Leanstral calls get a total deadline, and the run stops before its timeout kills it (#642).** Run
  42531165741 was killed at the step's 220 min with 11 of 25 goals written (one solve, mathd_numbertheory_552,
  published): 7 asks had waited ~3,600 s each for streams that ended with no finish_reason. Cause: the 1,200 s urlopen
  timeout is per read, and Leanstral's thinking chunks keep arriving, so nothing bounded a call. Community practice
  agrees (deep-search 2026-11-09: agent0ai/agent-zero #1882, 2026-09-07, the same hang, fixed by a hard per-stream cap
  beside the first-chunk timeout; apistatuscheck.com and kunavo.com 2026 streaming guides: a stream that ends with no
  finish_reason was cut, and an idle timeout cannot bound a stream that keeps sending). Measured: ask time per row p50
  236 s, p99 2,031 s, slowest answered 2,399 s (row level, so it includes Lean; Codex); the router's Leanstral rows
  since 10-20 max 1,356 s. Built: (1) `leanstral.CALL_DEADLINE_S` 2,400, one deadline across connect, reads and the
  one retry, enforced by a watchdog that shuts the socket down (closing the response does not interrupt a blocked
  recv: a real-socket test holds the connection open and returns at the deadline, its mutant waits the full 10 s); a
  cut reply is "no answer: cut at the call deadline (finish=deadline, N chars, T tokens)", never the partial text, so
  each cut keeps how far it got. (2) `cut_at_cap` counts finish=None and finish=deadline like the token cap, so a goal
  stalled twice is asked with reasoning_effort none. (3) `--stop-after 9000`: no goal or ask starts after it;
  `--hard-stop 12600`: every Lean call is clamped to it and refused past it, so each goal writes its row with 10 min of
  the step left. A goal cut by either, or by a call deadline at any depth, is marked and stays untried. The 2,400 s cap
  is provisional and reviewed from those "N chars" cuts. Codex three rounds, DISAGREE each:
  20261109T023458450389Z (the deadline could not end a blocked read and the retry ignored it; cut goals were marked
  tried; no bound on Lean after the last ask), 20261109T024528060534Z (close() does not interrupt a real socket; a cut
  reply was read as an answer), 20261109T025317855518Z (a call cut below an answered level still marked the goal
  tried). All fixed with tests that fail on their mutants; the third was a one-condition fix to exactly what Codex said
  would change its mind, recorded here by the three-round rule. 722 tests OK.

## 2026-11-05

- **Decomposition goes back on the open problems, and its bar is written before the read.** Solved has sat at 338
  since 11-02 with 40 open. The goal closer's GPU arm was retired 11-02 (below), but decomposition (Leanstral writes a
  goal as `have` steps, Lean closes what it can, 2 levels, `tools/decompose.py`) is a different tool and the best
  measured one on these problems: 3 runs 10-19..10-21, 207 goals, 8 solved, 3 more proved that did not splice
  (`ledger/decompose/`), and 4 first-time solves in its first run, at $0. It stopped only because it is dispatched by
  hand and nobody dispatched it after 10-21, though its gate on the bar's problems opened 10-24. The queue holds 37
  goals it never tried, all readable, 21 of them real steps, on 21 of the 40 open problems. Run 42060800492
  (max_goals 40, Leanstral). **Bar: at least 1 first-time solve among the 40.** The 10-19..21 rate (8 of 207 goals,
  3.9%) predicts about 1.4 goals proved of 37, so 0 is a plausible miss and says the queue's goals, not the tool, are
  spent. Also read: proved-but-not-spliced goals (3 of 11 before), a recoverable loss of its own.
  The 2026-11-05 daily report's "goal-closer idle" line counted decomposition's rows only; the rung now counts the
  prover's goal batches too, and the brief lists the rung as retired, which applies to the GPU arm, not to this.
  *Run id:* 42060800492 was cancelled 4 min in so proved-but-unspliced goals keep their bodies (02b121fb); the bar's
  run is **42061251877** on the same 37 goals. 42065250110 follows: the first run with the queue refresh (764308d),
  which adds 111 typed goals and covers all 40 open problems instead of 21. Codex verdicts for the refresh were
  20261105T161435960331Z, 20261105T161850619469Z (DISAGREE) and 20261105T162051146956Z (AGREE); 764308d's message
  also lists four ids from other sessions' reviews, picked up by a glob over the shared ask directory.

  *Read (run 42061251877, 16:07-21:18 UTC):* 39 of its 40 goals finished, 94 Leanstral asks; **4 goals solved on 2
  problems, mathd_numbertheory_495 and mathd_numbertheory_711, both first-time solves: the bar (at least 1) is met.**
  Both proofs were then lost: the step hit its 310-minute cap before the end-of-run publish, and the rows kept no
  body for a solve, so neither reached verified/. Fixed the same day (decompose `publish` step, rows keep body + goal +
  sketches, accepted proofs written before their ledger row and atomically; Codex 20261105T212221436329Z and
  20261105T212508667868Z DISAGREE, 20261105T223723974802Z AGREE). The 4 goals count as untried again and run 42124394793
  (25 goals, with the refreshed queue) asks them first among the rest. 42065250110 was cancelled during its refresh.
  The cap: one goal took 5,057 s alone; 40 goals do not fit 220 minutes, so runs ask 25.
  Corrections to this day's commit messages: def6d109 and 764308d list Codex ids picked up by a glob over the shared
  ask directory (only the ids named in this entry are this work's); the publish fix's message names its first verdict
  20261105T212226, which is 20261105T212221436329Z.

- **openproblems.bio is paused: its data bucket is disabled upstream, and our cached copy had been evicted.**
  Run 42069436881 (scheduled, 764308d) failed downloading the task's data: `openproblems-data.s3.amazonaws.com`
  answers 403 `<Code>AllAccessDisabled</Code>` "All access to this object has been disabled" for every object
  (HEAD and ranged GET, 2026-11-05 ~17:00Z). The last good run was 41869521760 (11-04 16:39Z). No mirror was found
  (deep-search; task_predict_modality's commits and issues since 10-25 say nothing). The run downloaded at all
  because its cache (`openproblems.yml:92`) was gone: the repo sat at GitHub's 10 GB cache limit (10,031,946,691
  bytes) with four lean-action caches of 2.4 GB, keyed on the commit (lean-action v1.6.0 action.yml:264-268), all
  from 11-05, so every other cache had been evicted. Done: `openproblems.yml` and `openproblems_qualify.yml` (the two
  scheduled ones) disabled with `gh workflow disable`, so neither fails and mails daily; the dispatch-only
  `_pairs` and `_final` stay. **Re-enable both when a HEAD on the bucket's train_mod1.h5ad answers 200**
  (`gh workflow enable`); the rung's idle days climb in the daily report meanwhile, and past 7 they are a Fix line.
  Andy said yes to writing to the maintainers: openproblems-bio/task_predict_modality#85 (2026-11-05) asks whether
  the outage is known and for an archive or checksums of the exact processed split. A daily probe
  (tools/source_probe.py, in retro.yml) records the bucket's answer in ledger/sources/; the brief shows it. Checkpoint
  2026-11-12 (Codex 20261105T172845378225Z): with no recovery route, a rebuild is accepted only if knnr_py reproduces the
  recorded reference prediction digest (pred_fp e88684e2..., 91 ledger rows) byte for byte, else a separately
  versioned benchmark. The cache: all 12 Lean workflows now share one
  `.lake/packages` cache keyed on lean-toolchain + lake-manifest.json (restore before lean-action, save right after
  it, before untrusted Lean, under the build's own condition), with lean-action's cache off;
  `tools/test_lean_cache.py` holds the shape. Codex 20261105T171732577070Z DISAGREE (f1: lean-action already saved
  before untrusted Lean, so this preserves that ordering rather than adding it; f2: mirror the build's guards),
  20261105T172047505109Z AGREE.

## 2026-11-04

- **C2 R5 built: a registered experiment is a manifest, a dispatch record per arm, and a freeze (kumori #477).**
  tools/openproblems_registry.py. `manifest` writes ledger/openproblems/experiments/<name>/manifest.json once: 6 pairs,
  each with its own seed row (main-ledger rows before seed_upto that pass the bar against their own reference, one per
  distinct code, 6 drawn by the order seed), 3 tools-on-first and 3 tools-off-first by the same seed, the lane (R6:
  refused without a completed shakedown on it), the evaluator commit, and the ledger snapshot every arm reads (main's
  commit plus a digest of the rows evolve's prior and archive are built from). A registered arm (openproblems.yml
  `pair=p3/on/1`) passes data, sandbox and lane_budget, then the gate pushes its dispatch record to main before any ask:
  the manifest's first arm first, no arm twice, attempt 2 only after attempt 1 is INVALID by terminal rows, nothing
  after the freeze. Evolve then refuses unless main records this run for that arm under the same manifest, HEAD is the
  evaluator, and the frozen ledger checkout matches the digest; every setting comes from the manifest. `freeze`
  (openproblems_pairs.yml, in the arms' serialized group) writes selection.json once: each pair's first valid
  attempt, or FAILED after two INVALID ones, refusing while any pair is unsettled. outcome of a registered arm needs its
  file in selection.json; qualify, reserve and final refuse every experiments/ file before any data, so an arm's
  held-out folds are measured only after the freeze (Codex f1). The read: a FAILED pair is a non-win with no invented
  delta, so any FAILED pair means no claim. Codex design: 20261104T085109300085Z DISAGREE (qualify could preview the
  outcome folds; the archive inputs were not frozen), 20261104T085501122406Z AGREE. Not closed by code (Codex f4): a
  person running the evaluator by hand on a published arm before the freeze. The protocol is that nobody does; a
  registered arm's held-out folds are read only through outcome. Residual: a lane that loses its daily room between
  the workflow's lane_budget check and evolve's own makes that arm incomplete, and its pair spends the rerun.

- **C2 amendment: refused asks, budgets, order and reruns, frozen before any registered pair (kumori #477).** Pilot-1
  (no claim; lane mistral-ministral-8b-2512, evaluator 0d2c7cf1) measured nothing. Tools-off arm 41745340269: one 524 at
  round 5, then from round 9 "503 ... is benched: circuit breaker open (recent failures or chronic slowness)"; 3 of 12
  scored. Tools-on arm 41761590520 (a rerun: 41745355874 was refused by lane_budget during the backoff and went green
  through an unpiped `| tee`, since fixed): 3 calls in round 0, then 11 refusals at about 0.6 s each; 0 scored. Each
  refusal counted as a round, so the router's state set each arm's real budget. Its first C3 timing: a full fit takes
  830-1083 s normal plus 255-313 s swap per candidate; a writer ask takes 20-125 s. The rule (Codex: round 1
  DISAGREE: the 12-round cap, 524 is not proof of no generation, reruns and order unfrozen, no durable end; round 2
  AGREE):
  R1 an experiment arm runs until 24 counted asks (round and repair alike) or its deadline, with no round cap.
  R2 the budget is 24 ATTEMPTED asks: any call the router accepted, including a 524/502/504 with or without a saved
  answer, a timeout or an empty reply. Only an immediate refusal is free: HTTP 503 whose body says "is benched" or
  "is pacing", or 429. Free refusals are recorded and waited out. Every generation POST counts separately from
  recovery polls, the shared client's hidden retries included (Codex f5). Delivered answers, attempts, refusals and
  elapsed time are reported beside the read.
  R3 a wait after a refusal takes Retry-After or the lane's backoff, clamped to 30 s..15 min; no call starts within
  5 min of the arm's deadline (the job's 340 min less 30).
  R4 rows are appended as each round ends, and an arm ends with a terminal row (complete | incomplete, attempts,
  delivered, refused). A missing or truncated terminal row means incomplete (Codex f6).
  R5 6 pair ids, 3 tools-on-first and 3 tools-off-first by a fixed seed, written to the experiment manifest with each
  pair's seed_from and lane. A pair with an incomplete arm is INVALID and is rerun at most once, same id, order and
  seed. If still INVALID, it is reported as failed and counts as no win for tools. The read uses each id's first valid
  run, and INVALID is decided before any outcome job runs.
  R6 a lane is eligible only after one shakedown arm on it completes. On this evidence, ministral-8b is out until one
  does.

- **C1 read: the small slice does not rank candidates like the full fit, so no cascade (kumori #477).** Receipt
  ledger/openproblems/screen-agreement-41732177244.json (117 distinct past candidates, 116 ran on each slice), read by
  openproblems.py screen-gate against the rules frozen on 2026-11-03 before it landed. 2000x700 (median 14.2 s a
  candidate): Spearman of slice vs full mean Pearson 0.4323, best bar-passer ranked 33rd, the 10 best bar-passers at
  ranks 18-66; FAIL on (a), (b) and (c). 8000x2000 (median 56.6 s): Spearman 0.5718, best ranked 52nd, the 10 best at
  33-55; FAIL on all three. Slice vs full rmse rank correlation was 0.058 and 0.054. 60 of the 117 pass the bar. As of
  2026-11-04 the slice stays a crash screen; a cascade on it would have discarded the full fit's winners. Slice
  rmse says nothing about full rmse at these sizes. Not tried: larger slices, other sites, or slice scores as one
  feature among several; any of them needs its own frozen gate. The time per round stays in the full fit (C3's
  timing from 11-04 onward will say how much).

- **The 4B prover pilot, frozen before any answer (kumori #480).** The charter's question on the Lean side: does the
  Lean-only chain (tools/toolscore.py's full arm: fixer, holes, Lean's automation, no model call) lift a small prover?
  Codex reviewed two design rounds. Round 1 DISAGREE: the 8B history mixes goal-closer, plan-assisted and fixer rows
  into "raw"; judging stops after the first success, so "8 recorded samples" excludes early solves; sample numbers
  restart per batch; and "reaches 8B" had no decision rule. Round 2 DISAGREE: with raw accepts kept, nothing can
  regress, so no sign-test p-value applies; and the population was misnamed. The design adopted from those rounds:
  Pythagoras-LM/Pythagoras-Prover-4B, n = 8 per problem, max_tokens 16000, T 1.0, top_p 0.95, the kernel's proof-plan
  prompt (the 4B card's wording, whitespace aside) and the model's chat template, on Kaggle T4 x2 under its own
  kernel id (kumoriai/sparebrains-prover-pilot), so prover.yml never reads these answers as the 8B's. The population
  is the five strata math-L3, math-L4, math-L5, amc12 and aime+imo of miniF2F-test (160 of 244), 6 each by the seed
  prover-4b-pilot-2026-11-04, with no verdict read, frozen in ledger/experiments/prover-4b-pilot/manifest.json. Every
  answer is judged (none skipped after a success), each by its (batch, target, sample) id: raw, then the chain on each
  raw reject. The read: rescues R = problems solved by the chain and not raw. R >= 5 is a practical pilot bar with
  R/30 as the absolute lift, and no significance claimed. It is complete only with 8 judged answers on all 30
  problems, else inconclusive, and the owed slots rerun. Cost is recorded per answer, so conclusions are about success
  at 8 attempts, not efficiency. Step 2 (a later week, its own design round): fresh Goedel-8B answers on the same
  manifest, with superiority or a stated noninferiority margin.
  *Built (tools/prover_pilot.py, .github/workflows/prover_pilot.yml)*. The workflow was held off main until 2026-11-04
  ~05:00 UTC: the deploy's public gate counted its two Kaggle-token lines as new private names. Andy approved an
  exact-line allowlist for them, which lives in ~/.kumori/public_gate_allow.json, outside every repo (Codex had three
  rounds on its shape). Each row is written as soon as its answer is
  judged; a judge run stops starting new answers at 230 minutes, so a job past its limit loses nothing, and the next
  run resumes by answer id. Raw answers are stored (answers-<batch>.jsonl.gz) before any judging. The read counts
  one record per answer id, and records that conflict make it inconclusive. The manifest goes to main on a push run
  of its own, before any kernel. The accounting reads ledger/experiments/prover-4b-pilot/pushes.jsonl, which records
  every push on main before the kernel goes out. A new push needs every recorded batch judged or void. Ids are unique
  per run attempt and never reused. A failed push stays outstanding until a person voids it by hand. Kaggle's reply is
  never the evidence: for a kernel that does not exist it prints "Cannot access kernel ... (Permission 'kernels.get'
  was denied)", which is indistinguishable from a denial (read live 2026-11-04). Codex code reviews: three rounds
  on a Kaggle-reply design (DISAGREE: no judge deadline, replaceable unjudged batches, rows counted not ids; then
  failed pulls read as absence; then denial read as absence), re-scoped to the ledger record, then DISAGREE
  (same-minute id reuse, auto-void on a failed push) and AGREE.

## 2026-11-03

- **The tool-lift contract for openproblems, written before any of it is built or measured (kumori #477).** Goal (Andy,
  2026-11-03): tools that let any writer, weak free lanes included, do this faster and better, measured as lift, inside
  the free lanes' shared daily caps. Codex reviewed the plan three rounds (20261103T225044041376Z DISAGREE: the screen gate
  protected rmse instead of the selector's picks, validation score is not lift, my runtime premise was incomplete, the
  budget check reserves nothing; round 2 DISAGREE: 60 of the 117 past candidates pass the bar, so "all of them in a top
  30" could never pass, and best() can pick nothing (6 past runs); 20261103T230012002103Z AGREE).
  *C1, the screen gate*, frozen before receipt 41732177244 is read. A slice size passes only if (a) all 10 of the 10 best
  bar-passers by full mean Pearson per cell (passes_bar against each row's own reference) rank in the slice's top 30 of
  117 by slice mean Pearson, slice failures last; (b) the single best bar-passer ranks in the slice's top 10; (c) Spearman
  of slice vs full mean Pearson >= 0.7 with at least 90 of 117 run. The swap direction needs its own receipt under the
  same rules. A cascade built on a pass full-fits the slice's top 30% of candidates seen. Its first run full-fits a
  seeded sample of 5 slice-rejects; any that passes_bar turns score-based screening off. That audit is a tripwire, not
  evidence: it finds one missed winner among 87 rejects 5.75% of the time. Until both directions pass, the slice stays
  a crash screen.
  *C2, any tool A/B*. Frozen per experiment and written into each row: writer lane, seed (one seed_upto for both arms),
  evaluator commit, ask budget (24, repairs included), selection rule best(). loso_note is off in both arms. Outcome: each
  arm's final best() pick on 4 leave-one-site-out folds (sites 2 and 3, both directions), mean Pearson delta vs knnr,
  never shown to a writer or used to select. An arm with no pick scores as the frozen shared seed (as knnr, delta 0,
  with no seed); a crashed or timed-out fold scores -1; no pair is dropped. Read: 6 pairs, frozen before the first
  dispatch; exact one-sided sign test on tools-on minus tools-off, ties excluded and reported; 6 of 6 is p = 0.016, and
  anything less is no claim. A 2-pair pilot comes first, makes no claim and does not count. Limitation: sites 2 and 3
  reached writers through loso_note before today, so this is a paired comparison on a developed benchmark, not proof of
  unseen-site generalization. Site 1 (validation) is reported apart as development feedback; the 3 test shots are never
  used to tune.
  *C3, accounting before any savings claim*. Each evolve row gets ask_s, repair_ask_s, screen_s and fit_s per direction,
  bootstrap_s, client_calls and wall_s. client_calls are the calls
  sparebrains makes into the model client: one per urlopen in Leanstral's loop, one per llm_chat in a router ask,
  retries included. A call that fails locally still counts, so this isn't a count of HTTP requests sent. The shared
  kumori client's own 5xx retry and its /result rescue polls aren't counted (Codex f3, twice). Withdrawn: my "asks total 28 of 219 min" (run 41505253156) left out 7 repair
  asks (ask_s does not count them), and only 1 of its 3 unscored candidates was a full-fit timeout; the other 2 were
  slice shape/index errors.
  *C4*. Router-spending dispatches stay serialized. tools/lane_budget.py is a per-run preflight, not an allocation, and
  parallel chains wait for a shared allocation with a concurrent-dispatch test.
  *Built for C2 (2026-11-04)*. evolve --experiment takes one frozen seed row (--seed-from FILE:ROUND, the same for both
  arms, rescored if its reference differs, its identity kept if the rescore fails). Experiment rows go under
  ledger/openproblems/experiments/, out of every main-line reader (the daily #598 trial never seeds from them,
  qualifies them or counts them). Each row records seed_from, seed_status, evaluator (HEAD of the pinned checkout),
  ledger_commit and frozen. The workflows pin the evaluator with ref and read ledger inputs from a second checkout
  of main at .ledger-main. An experiment arm on a router lane runs lane_budget first. openproblems.py outcome
  checks every bound identity before any fold, and a shared seed is measured once. pair_read marks a pair INVALID
  for a missing or duplicate arm, or for an evaluator or frozen setting (all but parents and repairs) that differs.
  The registered read needs exactly 6 pairs and 6 wins. Codex: three rounds on the design (20261103T233528955201Z,
  20261103T233724672486Z, 20261103T233831238305Z, the last fix taken: checkout refuses a path outside the workspace),
  then three on the code (DISAGREE f1-f5, DISAGREE 20261104T000743193360Z: 5 wins and a tie read as lift, AGREE).

- **The daily report counts the ledger rows that arrived since the last report, not the rows stamped in the last
  24 hours (kumori #597).** A row's ts is when its run asked; an attempt run (timeout 350 min, one every 2 h) commits
  its rows when it ends, so a ts window drops every row stamped before a report and committed after it, from that
  report and the next. Measured: run 41564483444's rows (ts from 02:16Z) were committed 07:34Z, after the 11-03 report
  (02:37Z, 72872cbe), so 8 rescue-marked rows were in no report. Each report now records `window.built_from` (its
  checkout's HEAD); the next report counts the lines added under ledger/ from that commit to HEAD (`git diff`,
  append-only files: 0 deleted lines in ledger/*.jsonl over the 10 days to 11-03), starting from the latest report of
  an earlier UTC day, so a second same-day run does not shrink the window; rows count by occurrence, so an added row
  identical to an older one counts once. Uncommitted rows wait for their commit. An earlier report whose checkpoint
  cannot be read (missing from a shallow history; retro now checks out with `fetch-depth: 0`) stops the report: a ts
  fallback there would move the checkpoint past the rows it missed (Codex f1). The row-time window, labeled
  `window.kind = "ts"` with a `::warning`, is left only for no earlier report or no git checkout. The transition
  (11-03 has no `built_from`) starts from the parent of the commit that wrote that page; rows that landed between that
  run's checkout and its push are lost once (residual). The public daily log now posts the saved
  `ledger/daily/<day>.json` and waits for it, instead of a second build in the issues checkout (Codex f2), so the log
  and kumori's mail are one page. Replayed for 11-04 on the real ledger from 72872cbe^: 614 judged and 145 rescue rows
  by arrival, 579 and 137 by ts. Codex 20261103T212818516158Z, 20261103T213548683379Z (DISAGREE: a fallback or a
  failed diff that moved the checkpoint, the log rebuilding its own report, twins counted twice or as first solves
  again; each fixed with a test that fails first), 20261103T213941558073Z AGREE.

- **openproblems reads one pinned upstream commit, and a row counts only against the reference it was scored on
  (kumori #477).** Upstream bc9313f98a (14:12 UTC: `--seed` for every method, default 0 in
  `src/api/comp_method.yaml`; a CSR fix in the correlation metric) killed the 16:42 evolve run (41676849790,
  `KeyError: 'seed'` in prepare): `pinned_sha()` read upstream main at run time, so the "pinned commit" of the
  2026-10-20 entry was pinned within a run only. Community practice is a full-SHA pin moved by a deliberate, tested
  bump (GitHub's Actions hardening guide; Renovate's git-refs/regex managers exist to bump such pins); search was thin
  (web only, Reddit/HN/GitHub/StackExchange empty on two phrasings). Now: `UPSTREAM_SHA` = bc9313f98a for every fetch
  (prepare, reproduce, final); `drift` (a step of openproblems.yml, a warning, never a failed run) runs the reproduce
  gate (every metric, the R correlation one too) at a newer upstream main once per commit, `drift-<sha12>.json`
  says passes or fails, the daily report shows it; moving the pin is our commit after a pass. Codex
  20261103T184829013094Z f2: `best()` took an earlier row's validation interval (a paired bootstrap against that
  run's reference predictions) as a lead over today's reference, and the reference moved every run (unseeded,
  ~0.1%); from today `same_reference` gates what seeds a run and enters the archive: every metric of both directions
  within `REF_TOL` 1e-4 AND the reference predictions' exact identity (`pred_fp`, sha256 of shape and float32
  bytes); a row without one is never trusted. Codex 20261103T185822469055Z f2: equal aggregates from other
  predictions gave a false pass; 20261103T190328625747Z f2: a tolerance sketch (my round-3 design) still reused an
  interval that rescoring failed, on references 2.4e-7 apart. Three rounds, so the call was ours: exact, because a
  false "clears zero" picks the next run's seed while an extra rescore only costs runtime; when
  nothing earlier matches, the best earlier candidate is rescored once against this run's reference and written as a
  round -1 `rescore` row, which the daily report does not count. Measured: the 12 earlier runs with a swap reference
  span rmse 0.96839..0.96913 (7.4e-4), so an earlier row will rarely match and the next run will most likely rescore one; both #598 arms seed from rows before their pair's cutoff, so both rescore the same candidate and
  still start equal. f3: the swap reference (`knnr_chunked`) is seeded (default 0). f1: qualify receipts now say
  what scored them (`scorer`: our knnr_chunked and metrics(), never an upstream script), so the upstream change
  touched none of the nine; evolve rows carry `upstream`. f4: `compare` needs every published metric (all 8 for
  knnr_py in score_uns.yaml, all 8 computed); a missing one is a miss, listed in `missing`. Residual, recorded not fixed (f5): the R image
  `openproblems/base_r:1` is a mutable tag and its CRAN packages install current, so the pin freezes the scripts, not
  the R environment. If runner CPUs change the reference's bytes, every run rescores its seed once and #598's archive
  arm starts each run from that one rescored elite plus its own rows (slower, and the arms then start alike; never a
  false pass); the next two runs' `pred_fp` say which, and a mismatch is the cue to rescore the archive too.
  Tests fail first (11 in `test_openproblems.Pin`, 1 in `test_daily_report`), 519 OK. Codex rounds:
  20261103T184829013094Z, 20261103T185822469055Z, 20261103T190328625747Z (DISAGREE x3, each blocker fixed; f5 residual).

## 2026-11-02

- **Qualify runs the folds recent candidates lost first, and a lost fold ends the run (kumori #477).** All 8
  leave-one-site-out receipts to date (`ledger/openproblems/qualify-*.json`, 10-22..11-01) lost the normal-direction
  site-2 fold on rmse (8 of 8 also normal site 3), a fold that ran second of six; the last five runs took 34, 65, 81,
  85 and 77 min of folds, that one fold 7, 15, 18, 19 and 18 min. Under the policy a lost fold is a certain miss, so
  the rest was spend with no verdict riding on it. From today `qualify` runs each direction's screen folds first
  (`screen_folds`: the folds the latest 3 complete receipts lost, most often lost first) and stops the run at the
  first one the candidate does not win; a candidate that wins them runs every remaining fold as before. The bar is
  unchanged (`QUALIFY_POLICY`: every fold, both directions, strictly better on rmse and Pearson, no error): a stopped
  receipt is incomplete by construction, so `check_qualified` can never accept it, `next_qualify` counts it as
  measured, and the writer's brief (`loso_note`) still names the lost fold and says the run stopped there. Each receipt
  records `screen` (folds, `stopped_at`, or `exempt`). **Exempt: #598's trial rows** (every evolve row carrying `arm`):
  its registered read (the 2026-11-01 entry) scores a candidate by its receipt's mean Pearson delta over all six folds,
  so those keep the full run until that trial is read and closed; the exemption ends with it. The projected saving,
  77-78% of fold time on a miss that the screen predicts, is a hypothesis until the first screened receipts land; the
  daily report renders a one-fold receipt without a delta ("Pearson delta unavailable") instead of crashing on None;
  a stopped receipt's Pearson delta is over the folds it ran and is never comparable with a six-fold mean. Ending the
  exemption is a code change in `qualify`'s CLI branch, not a date: void pairs can stretch the trial.
  Tests fail first (4 in `test_openproblems.Qualify`, 1 in `test_daily_report`), 507 OK. Codex 20261102T200554177276Z
  (design: f1 the #598 exemption, f2 the None delta, f3 the 8-of-8 count, all taken) and the ship review named in the commit.

- **The goal closer's GPU bar is MISSED (kumori #461); the Kaggle GPU goes back to whole problems.** The bar
  (the 2026-10-24 entry: at least 3 first-time solves through goals within 7 days of the first goal batch) ran from
  goals-20261026T1324 to 2026-11-02 13:24 UTC: 16 goal batches, 544 answers (`ledger/prover-batches.jsonl`). Solves
  recorded inside the window: 1 (aime_1991_p9, 2026-10-28 16:50 UTC, goals-20261028T1301). A second, amc12a_2021_p14,
  came from goals-20261102T0955, a batch that finished on Kaggle at 12:02 UTC inside the window but was judged at
  15:23 UTC after it; counting it is a sensitivity reading (2 of 3), not the score. Either way, missed. The same-window
  whole-problem comparison the 10-24 entry asked for is **unavailable: zero whole-problem prover samples ran in the
  window** (every batch was a goal batch), so this is a miss of the absolute bar, not evidence that goals do worse
  than whole problems. For the record, the prover's earlier whole-problem cohorts, each on a different set and none
  concurrent: GPU bar problems 10-17..10-19, 3 batches, 960 answers, 12 problems solved (11 by the prover alone, 1 by
  the loop); TPU outside the bar, tpu-20261020T2225, 640 answers, 1 solved; the plan experiment's alone arm (#433),
  123 judged samples, 2 accepts. The goal batches ran on the survivors of those passes (40 open today), so per-answer
  rates across cohorts are not like for like. Disposition: repository variable `PROVER_MODE` deleted today, so
  `prover.yml` builds whole-problem batches again and the GPU finishes the 280 samples still owed on 10 bar problems
  (`prover.todo`, bar=True); those results are post-window coverage, never a retrospective control. The 31 untried
  goals (248 samples, 21 problems) stay in `ledger/goal-queue.json` unpushed: draining them would decide nothing
  named, so they wait for a hypothesis. The weekly tactic sweep (`tactics.yml`, $0) keeps running; its lifetime
  closes stay the three of 10-19. #461 closes on this entry. Codex 20261102T195907930585Z (MISSED and option A
  supported; the pooled 12/1600 baseline in my first draft split into the cohorts above, f1; "losing arm" withdrawn, f2).

## 2026-11-01

- **The biology loop measured one method three days running; identity is the program and its numbers, not its text
  (task #477).** The qualify receipts of 10-29, 10-30 and 10-31 (`qualify-40945772523`, `-41118585275`, `-41232691922`)
  carry the same mean Pearson delta to 15 digits (+0.016150): three evolve rows (`evolve-40904285869` r7,
  `-41080457387` r2, `-41212190018` r7) with identical validation metrics (rmse 0.9259, Pearson 0.8238, swap
  0.3115/0.7688) whose code differs by comments and `max(1, ...)` guards. `next_qualify` keyed "already measured" on
  the exact code hash, and evolve, seeded each day from its own best, had Leanstral hand the seed back; 36 asks since
  10-29 produced nothing above it. Three changes, all tested first (`SameMethod`, 56 OK): a candidate that is the same
  program as a measured one (parsed code, `code_ast`) is never picked again; one with the same six validation numbers
  (`metrics_fp`) is picked only when nothing fresh passes the bar, since site 1 alone cannot show it behaves the same
  on the other held-out sites; an evolve row scoring exactly like the elite and passing no check the elite fails is
  marked `same_as_seed`, never becomes the elite, and the next ask is told it was a copy; and the brief now shows the
  seed's held-out-site receipt (`loso_note`): as of 10-31 the seed misses rmse at normal sites 2 (0.5453 vs 0.5095)
  and 3 (0.5143 vs 0.4557) and Pearson at site 3 (0.5966 vs 0.6040), which no writer had been shown. Dry run on the
  ledger: the next pick is `evolve-41080457387` round 6 (rmse 0.9309, Pearson 0.8237), a different method. Codex
  three rounds (20261101T175033685665Z DISAGREE: metric equality is not qualification, and a copy that clears a
  bootstrap the seed fails is not a copy; 20261101T175436698449Z DISAGREE: eligibility and elite preference were one
  function; 20261101T175638160351Z AGREE). Residual: two different programs with identical six numbers on site 1 are
  measured in the order fresh-first, so a lookalike that would pass the sites waits behind fresh methods, never
  forever.

- **A head-to-head is bounded on its clock and on the lane, and what finished is published (kumori #574).** The
  10-30 re-dispatch 40980090085 was not displaced by the concurrency group as the tracker note assumed: its step ran
  00:31:58 to 06:10:41 UTC, printed one line, and the job's 340-minute timeout cancelled it, publish skipped, no row.
  Arithmetic from the code as it was: a parked lane costs a call up to 135 s plus two 180 s waits, 4 calls an arm,
  2 arms, 30 problems on 3 workers, about 20 hours when the lane never answers, with a log line only when an arm's
  every call had errored. Now `tools/headtohead.py run --max-minutes` (300 of the job's 340) stops every new call
  and arm at the deadline; after 12 consecutive errored calls across the run the lane is down and not called again
  (an operational threshold, not a measured one; Codex's call, time-based would read slow work as failure); an arm
  a refusal touched is a row marked `void` and counts nowhere, a void solve is never recorded; a problem pairs only
  when every configured arm has a measured row (a treatment arm that finished before its control started is no win);
  every arm prints one line when it ends. Tests `Bounded` (4, failed first); 487 OK. Codex three rounds
  (20261101T180023898475Z DISAGREE, which also caught the wrong cancellation story and two wrong counts in the
  #461 read below; 20261101T180816309622Z DISAGREE on pairing without a control; 20261101T181026090576Z AGREE).
  The replication (alone vs lessons by conclusion, mistral-ministral-8b-2512, the 30 problems of 40733385091,
  4 calls) is dispatched on this code once it is on main.
- **A pacing refusal parks the lane for the router's window; it is no try (kumori #316, read with the kumori session).**
  kumori's quota_paced refusal (503, Retry-After, "<lane> is pacing to the provider limit (<why>); retry in <rest>s")
  matched none of the ladder's park phrases, so it fell through as a lost try: an error row, one of the job's calls,
  and after three a 60 s doubling park, while re-asking inside the window cannot succeed. 294 such rows since 10-30,
  276 of them the ladder on groq-qwen3-8-27b (a daily token budget, so the window runs to the UTC reset); they were
  106 of the 353 pre-kernel errors on the day to 11-01 13:44 UTC. Now the "is benched" branch takes it too: the
  lane is parked for the router's window (bench_delay keeps that as the floor at any length), the cell is deferred,
  no call spent, no row. The relay's 18 rows in two days are left as they are. The rest of that day's losses are
  the kumori side's to trace: 50 fast 503s from one dead lane (openrouter-flint-v1-0) and 187 Cloudflare-page 502/504s
  that App Engine's log shows only a fraction of. Test fails first; 490 OK. Codex DISAGREE on my own misreading of
  bench_delay's cap (the router minimum wins, which is the behavior wanted), then AGREE 20261101T183256843612Z.
- **The lane-repair ledger says which writer refused and why, and a run of refusals is inconclusive, never a miss
  (kumori #573).** Run 40990511371's 12 rounds all went to the second writer; the first, requesty-leanstral-1-5, was
  skipped on a refusal nothing recorded, and a repair ask the router refused was dropped the same way. Now every row
  names the writers that refused before the one that answered (`refused_by`), a refused repair ask is on its row
  (`repair_refused`) and ends a lone writer's run, and the run's last line reads the rows: a miss only when at least
  one pass scored cleanly and none turned a tune reject; turns below the keep threshold said as such; refusals,
  scoring errors or cut-off tune runs are inconclusive. The park's own second condition, a stronger writer in a dry
  screen, is then testable: `lane_repair.yml` with requesty-leanstral-1-5 alone on the lean3_syntax cohort (45 tune,
  53 report), read by that rule, reopen iff a row has `tune_turned` >= 1. Dispatched once this is on main. Tests
  fail first; 492 OK. Codex DISAGREE 20261101T183921570786Z (repair refusals bypassed the record; zero turns beside an error
  is not zero lift), then AGREE 20261101T184119659474Z.
- **The 32B TPU lane's failures are lost telemetry, not a diagnosed cause; the next smoke records more (kumori #534,
  still parked).** Read again today: tpu32-20261023T1659's last heartbeat is "alive" in the loading phase at 4,501 s
  (cgroup 149.7 of 354.3 GB, no OOM event), then nothing; the kernel's "failed" beat fires only when the generation
  child exits, so a kernel that dies as a whole leaves no record, and that the parent died is a hypothesis, not a
  finding. smoke-tpu32-20261024T2034's version probe recorded a vLLM import traceback cut to its first 300
  characters, the exception lost. Deep-search (local_ai profile; Reddit via the custom scraper, DDG harvest and
  Arctic Shift, two phrasings, empty; GitHub release notes only; web generic) found no community receipt for this
  shape. Changed in the kernel template, observability only: the probe keeps the last 1,200 characters of the
  failing stream by exit code (a startup line on stdout no longer hides it), and liveness beats every minute while
  vLLM loads, stepped by the minute from the phase change; a beat says the kernel was alive then, never when it
  died. Still owed before any cause is claimed, for the next smoke: the probe's exit code and both streams, the
  child's error tail exported while it runs rather than at exit, per-worker memory peaks, and whether unprivileged
  dmesg exists on the runner. The smoke itself spends Kaggle TPU quota and is Andy's call. Codex DISAGREE
  20261101T185014 (a death-time guarantee that the code did not give; stdout hiding a failed import),
  DISAGREE 20261101T185413714105Z (this entry was promised and absent), then AGREE 20261101T185605304327Z.
- *(Superseded 2026-11-08, #658: the client rescues answers past the cut, see that day.)* **A longer cold try cannot help the slow lanes: the edge cuts at ~125 s; every ladder row now carries the call's own
  time (kumori #316, read with the kumori session).** Since 10-29 the three slow lanes (sealion 27B, iteracompute
  qwen3 27B, gemma 31B) lost 51-64% of their ladder tries as 504s at the 120 s line while accepting two thirds of what
  they answered (sealion 108 of 159), and a 240 s cold try for them was drafted today. Dropped before it ran: the
  kumori session found kumori.ai's Cloudflare zone holds a 125 s proxy read timeout (Free plan, not editable), and one
  raw request from this machine settled which layer answers. Receipt, 2026-11-01 19:34:12Z, one POST to
  /api/v1/llm/chat, timeout_s 120, long_call, max_tokens 16000, no request_id: iteracompute-qwen3-8-27b returned
  HTTP 504 after 121.6 s wall with `server: cloudflare`, `content-type: text/html; charset=UTF-8`, `retry-after: 120`,
  `cf-ray: a53d55e96e8ffaae-SJC`, no `cf-cache-status`, no `x-cloud-trace-context`, body "<!DOCTYPE html> <!--[if lt
  IE 7]> <html class=\"no-js ie6 oldie\"..."; the parallel request kumori itself answered (sealion, HTTP 503 benched,
  JSON, 0.8 s) carried `x-cloud-trace-context: 81a446cf9b28f1493af5df4907ecfe58` and `cf-cache-status: DYNAMIC`. So
  the 504 the ladder sees at ~122 s is Cloudflare's own page, not the origin's, and nothing slower comes back whatever
  timeout_s asks. `LADDER_CALL_S` stays 120, with that reason beside it and a test pinning it at or under 125; the
  lever for those lanes is kumori's (an early 503 with Retry-After, under #316). The round-1 latency read was
  confounded (Codex): `call_seconds` holds the provider-lock wait and the retry sleeps too, so rows now also carry
  `upstream_seconds`, the time inside the HTTP call alone, summed over the tries, on every row that records a call's
  verdict (skipped rows carry none, on purpose). Codex three rounds, DISAGREE each (20261101T191820018886Z: timing
  confounded, the sample was a sample, the park cost understated; 20261101T192138033624Z: the retry sleep was inside
  the timing; 20261101T193701724209Z: this entry owed, skipped rows, a duplicated test), the first two fixed in code,
  the third settled here by the three-round rule: the receipt is above, the contract is narrowed and said, the test
  is one. 495 tests OK.
- **What is next, ranked with Codex and deep-search (2026-11-01 evening; receipts 20261101T195946443871Z).** Six
  candidates were put up with today's numbers; the order that survived: (1) make the edge-cut recovery visible on the
  ledger (kumori #597: the shared client rescues answers after Cloudflare's 125 s cut but returns them unmarked, so
  tomorrow's 504 line cannot be attributed), (2) evolve from an archive of diverse elites instead of one seed (#598:
  36 asks, 24 distinct behaviors, 6 copies, no gain in 3 days; MAP-Elites and islands are what OpenEvolve and the
  AlphaEvolve paper do; equal-budget trial, judged on qualify outcomes), (3) the GPU after #461's grade goes to the
  charter's own receipt, 3B/8B x tool-off/tool-on paired on identical problems and budgets (#480 re-scoped: a model
  race measures models), then (4) a cheap rejection screen on the losing training-site folds before a full
  qualify (#477). Knocked down: ordering lanes from the daily JSON (it aggregates answered lanes only, so an untried
  lane and a dead one look alike), parallel qualify folds (one candidate a day is dispatched, so halving its runtime
  yields nothing until candidates queue), and GPU batches with plans or lessons as context (the one local receipt,
  plans 10-30, is a null). Deep-search behind it (research profile via work ask --research): OpenEvolve's README and
  the AlphaEvolve paper for the archive; LeanDojo/ReProver for retrieval lift on small provers.
- **The biology writer gets an archive of parents, and the single seed stays as the control (kumori #598; rules
  written before the first archive run).** 10-29 to 10-31: 36 asks, 30 scored, 24 distinct behaviors, 6 exact copies
  of the elite, the best unchanged: single-parent hill climbing stalled. OpenEvolve and the AlphaEvolve paper keep an
  archive of diverse elites and sample parents from it. Built: `archive()` (distinct behaviors by validation
  fingerprint, never a copy, bar-passers first in the bar's order, one per 0.01 region of rmse and Pearson, 4 at
  most), `pick_parent()` (round 0 the best, then a rank-weighted draw seeded by the round), `evolve(parents=...)`
  shows the drawn parent and names the best so far beside it; every row carries `arm` (single or archive) and, when
  drawn, `parent`. The protocol: the 09:00 UTC cron alternates arms by UTC day of year (odd single, even archive),
  same lane, same 12 rounds, the same total ask cap of 24 (rounds and repairs together; the cap was 0 before, so the
  arms would not have been equal); a by-hand run names its arm. The two days of a pair share one seed cutoff, the
  rows published before the pair's first run (09:00 UTC of the odd day, passed as `--seed-upto`), so both arms start
  from the same pool and neither inherits the other's output inside a pair; the cutoff advances with every pair, so
  the loop keeps learning between pairs (Codex: counting each arm's own rows does not undo an unequal start). Read
  after 4 pairs with both runs non-void (a void run, every round crashed or refused, voids its pair, replaced by the
  next): primary, new bar-passing fingerprints per run (not in any file before the pair's cutoff) and rounds
  crashed, summed over the 4 pairs per arm; secondary, qualify: for each arm, the candidates next-qualify picked from
  that arm's rows in the window, each scored by its receipt's mean Pearson delta, comparable only when all six folds
  ran (a receipt with a failed or missing fold scores nothing), the arm's figure the mean over its comparable
  candidates, "no observation" when it has none. Decision: the archive arm becomes the only arm if it produced
  strictly more new bar-passers than single over the 4 pairs AND the qualify condition holds: both arms observed and
  archive's figure not below single's, or neither observed; one arm observed and the other not is insufficient
  evidence. Equal or fewer bar-passers, insufficient qualify evidence, or fewer than 4 clean pairs after 10 cron days
  retain single and stop the archive arm; the read is written here either way. Codex three rounds
  (20261101T200941081204Z, 20261101T201232341823Z, 20261101T201354761046Z: ask caps unequal, arm unlabeled, no rule for missing observations; then the paired seed cutoff,
  taken as designed; then this fold rule, taken as worded), settled by this record under the three-round rule.
  Archive occupancy is never the measure. Live today the archive holds 4 distinct bar-passers (rounds 6, 2, 3, 15 of
  earlier runs). Tests `Archive` (4, failed first); 499 OK.
- **Rescued answers are counted apart in the daily report (kumori #597).** The shared client's edge-cut rescue
  (b626ec26) returns an answer with nothing on it to say so; kumori has a marker built (`inference["recovery"]`,
  uncommitted until its own deploy), and Andy's word through the kumori session was not to wait. So each ladder row
  now carries `upstream_answer_s`, the answering HTTP call's own time (a failed earlier try is not it; None when
  nothing answered), beside `upstream_seconds`; a failed rescue's marker, when kumori raises one, lands on the error
  row. The report reads `recovery_of(row)`: the marker when present (a negative marker is final), else the clock as a
  labeled estimate: a verdict whose answering call ran past 125 s is read as fetched after the cut; a slow error says
  nothing. Line: "Recovered after an edge cut: A answers (B accepted) of C rescues tried, D failed; by cause ...
  (N read from the row's clock alone, an estimate until kumori's marker lands)". Residuals, stated: a rescue after an
  early network drop ends under 125 s and the clock misses it; the 125 s figure is read, not proven for every path;
  the successful-retry case has no unit test because the harness stops at the Lean boundary on a success (Codex f4).
  Rows before today carry no answer time and are never counted. Codex DISAGREE twice (a clock reading is an estimate
  and may not claim failed rescues; a negative marker must not fall to the clock; the longest call could be a failed
  try) then AGREE 20261101T202432949984Z. 502 tests OK.
- **Lessons by goal shape on an 8B router lane: no claim, the lane did not answer (kumori #574).** Run 41336436516
  (mistral-ministral-8b-2512 via kumori, alone vs lessons by conclusion, the 30 problems of 40733385091, 4 calls an
  arm, the bounded head-to-head of this morning): 132 calls, 53 answered, 75 refused as benched; the breaker ended it
  after 12 consecutive refusals (two rows void `lane_down`, none by the deadline), 33 rows, 15 problems paired, all of
  them open problems (the solved controls went untested), alone 0 of 15, lessons 0 of 15, p = 1.0. By the rule of
  2026-10-28 no claim; a zero alone rate does not blind the paired test (six lessons-only solves would give
  p = 0.03), both arms at zero is simply nothing observed. The bound did what it was built for: the 10-30 run on the
  same lane died at 340 minutes with no row. Next, exploratory, same design and set: a free router lane that answers
  today, sealion-qwen-sea-lion-v4-5-27b-it (23 of 33 high-school accepts in the 11-01 report, candidate evidence, not
  an alone rate; not parked at dispatch), dispatched this evening; the smaller-model replication the premise asks for
  (ReProver's lift was on a small model) waits for a transport to the direct Mistral lanes, which headtohead --lane
  does not have (it always goes through kumori's router). Codex DISAGREE on my first account of this run
  (20261101T210532526684Z: termination, coverage, the "alone rate" and the blind-test claim, all corrected here).
- **The goal closer's disposition before its bar is graded (kumori #461).** The weekly sweep ran today
  (41297192520, `--new-only`): 103 goals x 5 recipes (3 literal, 2 templated), 399 rows, 0 closes; the sweeps'
  lifetime closes stay the three of 10-19 (aime_1990_p4 and amc12b_2021_p3 by `grind`, algebra_absapbon1pabsapbleqsumabsaon1pabsa
  by `field_simp; ring_nf; nlinarith`, run 39187801772). The pre-registered GPU goal-batch bar (the 2026-10-24 entry:
  at least 3 first-time solves through goals within 7 days of the first goal batch): first batch goals-20261026T1324,
  window to 2026-11-02 13:24 UTC; 14 batches judged, 1 solve (aime_1991_p9, goals-20261028T1301,
  `ledger/minif2f/test/prover-goals-20261028T1301.jsonl`). It is graded at the window's end, met or missed beside the
  prover's whole-problem rate over the same window, and the task closes on that entry. The dossier on/off arm folded
  in on 10-22 is retired untested, a priority call, not a finding: two prompt-context arms (plans 10-30, lessons 10-28)
  showed nothing at n = 30 and 32, the live prompt-side experiment is #574's retrieval on a weaker lane, and the charter
  puts tools before prompts; it reopens as its own task if that retrieval lifts.

## 2026-10-30

- **Lane-written repair pass, second cohort: a miss on lean3_syntax (kumori #573; rules the 2026-10-28 entry).** Run
  40990511371 (02:14 to 02:38 UTC): cohort 45 tune rejects the chain still rejects, 53 report; 12 writer rounds, all
  answered by `mistral-codestral-latest` (the first-listed writer, requesty-leanstral-1-5, wrote none; the log does not
  say why, so unknown); 9 passes passed the screen and each turned 0 of 45 (3 rounds returned no code); nothing kept,
  the report half never run. Read: the passes patch the error strings Lean printed (a trailing comma before `}`, a
  stray `#print`), never the Lean 3 shape itself (`begin … end`, `cases h with x hx`, `nat.` names), and a regex pass
  given one proof and one error cannot translate a proof. Two cohorts, two misses (unknown_name 0 of 38 on 10-28,
  lean3_syntax 0 of 45 today); the third class, unsolved_goals, is the chain's own tactic territory. Parked: reopens
  only with a different writer contract (a pass that may call Lean and iterate, or a stronger writer that turns at
  least one tune reject in a dry screen before a full run), never with another cohort under this contract.
- **The plan arm is judged: plans did not lift the prover (kumori #433, pre-registered 2026-10-19).** All of
  `plans-2026-10-19`'s rows pooled (`prover.plan_verdict`, 250 rows over 7 batches, 10-19 to 10-26 10:58 UTC): 32 problems
  judged in both arms; the plan arm solved 1 (aime_1994_p3), the alone arm 2 (aime_1994_p3, amc12b_2020_p22);
  solved by the plan arm only: none; by alone only: 1; p = 1.0. By the rule written before the run, no claim, and
  the cited-findings arm that waited on this (the old #253) is dropped. The other 5 of the 37 drafted plans
  (amc12_2001_p21, amc12a_2009_p6, amc12a_2020_p7, amc12b_2021_p18, aime_1988_p8) were solved by other lanes before
  their batch, so they were never judged, and that is the bug found with the verdict: `prover.plan_owed` counted
  them owed while `plan_work` builds open problems only, so the gate `plan_owed() is None` could never open: shut by
  design until the last judgment on 10-26 10:58 UTC, shut by the bug for the 4 days since. The Leanstral lane had
  spent its 8 tries on everything outside the bar by 10-22 and has run "0 problems owed" every 2 hours since; from
  10-26 the bar's problems should have been its queue, and decompose's bar goals waited behind the same gate. Fixed: a plan whose problem is no longer open is not owed (`open_keys`, every caller passes
  the open list; a fail-first test); with it the gate is open and `leanstral.owed` holds 29 problems. Codex on this entry and the two below: DISAGREE 20261030T004302103250Z_codex and 20261030T004653402412Z_codex (receipt wording: the resolve schedule, the batch count and delay, the rows without a request count; all corrected), AGREE 20261030T004908233122Z_codex.
- **The Leanstral lane's bar passed (kumori #476; bar in the 2026-10-18 entry: at least 3 first-time solves within 7
  days of its first job, on the open problems outside the prover's 50, 8 tries a problem).** Read from the ledger
  today: 13 accepts, all 13 first-time solves, between 10-18 and 10-21 00:18 UTC (aime_1988_p8, imo_1968_p5_1,
  imo_1981_p6, imo_1983_p6, induction_nfactltnexpnm1ngt3, induction_pprime_pdvdapowpma, induction_prod1p1onk3le3m1onn,
  induction_sumkexp3eqsumksq, mathd_algebra_362, numbertheory_4x3m7y3neq2003, numbertheory_fxeq4powxp6powxp9powx_f2powmdvdf2pown,
  algebra_bleqa_apbon2msqrtableqambsqon8b, algebra_sum1onsqrt2to1onsqrt10000lt198). The lane then spent its 8 tries
  on every owed problem (384 rows, last 10-22) and idled behind the plan-arm gate above; it resumes on the 29 now owed.
  The task closes; the lane's 120k cap, streaming and reasoning_effort fallback stay as the 10-20/10-21 entries say.
- **The speed receipt is built and running (kumori #191, from 2026-09-23).** Each week's set frozen
  (`ledger/speed/sample-*.jsonl`), re-solved by this week's tools nightly in the retro branch of `attempt.yml`
  (cron 10:17 UTC, 6 slices, `toolscore.py --resolve --max-minutes 60` first, a gone lane fails the run; 979 resolve
  rows to date), the stored answers replayed through today's chain, compute measured as requests to first accept
  (`requests` on every resolve row since run 39944925118's first night, the chain and tools hashes beside it; the 7
  rows of that first run, 10-23, carry neither and count as unknown compute in any comparison, never as zero), the model held fixed per series (weekly on
  one lane, the 3B/8B/14B size series). The daily report (`ledger/daily/<day>.json` `speed[]`) shows per lane the
  targets, accepts and refusals this run week beside last; requests per accept is read from the rows, not from the
  report. Closed as built; the numbers keep coming, and a lift claim is judged from them, never here.

## 2026-10-29

- **Lessons, second pilot: the goal-shape retrieval on a weaker writer, rules written before it runs (kumori #574).**
  The 10-28 pilot found no lift on Leanstral (6 vs 6 of 30, the same six) and named the next variant: the retrieval
  itself, on a lane where ReProver's lift was found (a small prover, arXiv 2306.15626). Built today, measured before
  it was trusted. *Retrieval `conclusion`* (`tools/lessons.py --by conclusion`): the lesson pool is ranked by the
  shape of what must be proved, the declaration after its last top-level colon, as a set of operators, types and
  Mathlib names with the bound variables dropped, dot notation reduced to its last segment and Lean's per-literal
  type ascriptions removed, binary weights, TF-IDF cosine; the pilot's `statement` retrieval keeps its own
  tokenizer, unchanged (Codex f2 caught the shape tokenizer leaking into it: 15 of 30 statement rankings moved). Where the loop left a problem one-step goals (`ledger/goal-queue.json`, readable and not the theorem
  restated: 136 goals on 74 targets today; 9 of the 30 pilot problems, 7 open, 2 solved), the block shows up to 2
  of them first and the lessons are the proofs nearest to those goals. Receipts for the ranking, on the 332-target
  index: before the shape rules, mathd_numbertheory_495's stored goal (`IsLeast {.. a.gcd b = 6 .. a.lcm b = x}`)
  ranked primer `20 + 20 = 40` first, because a, b, x and n were the four commonest conclusion tokens, `a.gcd` never
  matched `Nat.gcd`, and ℕ appeared eight times in one goal; after them it ranks mathd_numbertheory_277 (IsLeast over
  gcd 6 and lcm) first, then 559, 314, 296 (IsLeast over residues); amc12a_2021_p14's sum ranks sum theorems; the
  statement retrieval on mathd_numbertheory_711 had `m + n = 406` first, the conclusion retrieval has 277. *Writer*:
  `mistral-ministral-8b-2512` through the kumori router (`--lane`), the 8B of the speed series (13 of 31 size-series
  targets this run week, `ledger/daily/2026-10-29.json`), both arms on it, the same prompt, 4 calls each, max_tokens
  4000, temperature 0.2, the tools arm not run (it is Leanstral's). *The set*: the pilot's 30 by name
  (`--same-as 40733385091`, the problems run 40733385091 measured, in its order; Codex f1: the seed re-draws the
  solved 15 as the solved list grows, 12 of 15 would have matched today), so the pilot's alone 6 is a reference for
  the lane's strength, never its control: the control is this lane's own alone arm. *The claim rule
  is the 10-28 one*: "lessons help" only if the problems the lessons arm alone solved outnumber those the alone arm
  alone solved and a two-sided sign test gives p < 0.05; otherwise numbers and intervals, no claim. *Expected before
  it runs*: the 8B alone solves 2 to 6 of 30; a lift of 2 to 4 would be in line with ReProver and would not reach
  p < 0.05 at this size, so this run sizes the next and says so; each lessons row records `{"by", "goals"}` so the
  9 goal-shown problems can be read apart from the 21 conclusion-only ones (a split, not a claim, at n = 9). Cost
  $0 (a free router lane); one dispatch. Publication scope as every head-to-head: rows to `ledger/headtohead/`, an
  open problem either arm solves recorded and published under the lane (`mode` headtohead or lessons). Residuals:
  tokens per solve on router lanes come from the provider's `usage.completion_tokens`; a call without one makes the
  row's and the summary's tokens null, never an undercount (Codex f3); every row carries the writer, the lanes that
  served, the calls that errored and the answers cut at the cap (Codex f4), so a refusal or a truncation is told
  from a wrong proof; a refused call (gate, bench, share) is a call the arm lost, not retried; 429s with a clock are
  waited up to 3 times. Codex round 1 DISAGREE 20261029T214023272933Z_codex (f1, f2 blocking; f3, f4), round 2 DISAGREE 20261029T214501788383Z_codex (f3 still: an errored call's usage is unknown too), round 3 AGREE 20261029T214724901513Z_codex; every finding taken.
  Tests fail-first: 477 OK (`test_lessons.ByConclusion`, `test_headtohead` lane and row metadata).
  **Run 40977072274 (00:02 to 00:09 UTC, 10-30): void, not a measurement.** Both arms 0 of 30, 240 calls, 237
  errors, 3 answers; the rows' `errors`/`served` (Codex f4) are what showed it. kumori's usage log for the window
  has 6 of the 240: 3 answers from ministral-8b (about 1,100 output tokens, 18 s each) and 3 `upstream_timeout`
  at 30.0 s: not a ceiling but kumori's recoverable path (a call with a request_id) giving the first attempt half the 60 s budget so a second lane still has time (api_v1_llm_bp.py:1012, kumori session 2026-10-30; `long_call` bypasses it, which is why the fix below held); the other 234 calls are not in kumori's log at all and
  took about 2 s each; read as the router's breaker refusing them (an inference: the lane's state at 00:40 UTC was
  `breaker_open`, 194 s left, and a bench is a 503 the old `router_call` did not wait on, only 429s). The lane is also `quality_tier` low, not medium. Fix
  (same commit as this note): the call is the ladder's cold try (`long_call`, `LADDER_CALL_S` 120 s), a park with a
  clock (429 or 503) is waited out, each wait capped at `relay.PARK_WAIT_S` (a 194 s clock waits 180, Codex f1), 3
  tries, then the call is lost and named; a refusal with no clock is the call
  lost, every row carries `reasons` (the error codes counted, `{}` when none) and an arm whose every call errored
  says so in the log. Re-dispatched with the same inputs; the pre-registration above stands unchanged. Codex on the
  fix: DISAGREE 20261030T002028745417Z_codex (f1 the wait cap, f2 the field on every row; both taken), AGREE 20261030T002226568849Z_codex.

## 2026-10-28

- **The daily school report (`tools/daily_report.py`, `ledger/daily/<day>.{json,md}`).** Andy's ask: one morning
  read of how close the project is getting, across every student, tool and grade, in place of the counts-only daily
  log and kumori's mail reading a lagging table. The report is read from the ledger alone: the last 24 hours by grade
  (kindergarten primer, middle school MIL, high school miniF2F, college formal-conjectures and openproblems.bio), who
  answered, who passed first and by which mode, the top performers (accepts over answered, ranked only from 3
  answered), the size series as tool lift (this week beside last, refusals shown), the Kaggle batches finished and
  failed, the relay's backoff and the days each rung has sat idle. The openproblems rung shows the leave-one-site-out
  qualify verdict, never a screen score: the best evolve rmse on record (0.8916 vs 0.9684, round 2, 2026-10-21)
  came from one split and that candidate missed qualify on Pearson (-0.010 over 6 sites, 2026-10-22). The retro
  workflow writes the files daily; the issues workflow posts the same text as the daily log comment; kumori's
  07:00 mail is to render the JSON (kumori's side, handed to a kumori session). What the first run showed
  (2026-10-28 15:09 UTC): 0 first-time solves, goal-closer idle 7.5 days, formal-conjectures 6.5, openproblems.bio
  5.7, relay backed off, and the 3B lane at 11 of 26 first accepts against 3 of 11 the week before. 439 tests OK.
- **Two idle rungs get a schedule (Andy: "go build it", 2026-10-28).** The goal closer, by hand only since 10-19,
  made 11 of W43's 28 first-time solves at 11 for 11 tries and then sat 7.5 days; the biology evolve sat 5.7. Now:
  `tactics.yml` runs Sunday 03:10 UTC on `--new-only`, the open problems' one-step goals no literal recipe has a
  row for (a templated recipe leaves no row where it cannot be built, so it never decides; 105 goals on 10-28,
  of 300 open one-step goals in the ledger, 208 queued), about 30 goals a job and 4 jobs at most, no job when
  nothing is new, so no Lean run repeats (the 10-19 Actions rule). `openproblems.yml` runs daily 09:00 UTC, 12
  Leanstral asks seeded from every evolve row, same bar, same sandbox; final test shots stay by hand (2 of 3 left).
  The hand dispatches keep their inputs. 443 tests OK.
- **A cold try is a long_call of 120 s, and the ladder runs 3 workers (was 60 s and 2).** Measured today: the
  ladder's largest outcome was kumori's HTTP 504 (10-27: 419 of 958 ladder tries; 10-28: 278 of 690; 2,937 since
  10-20, median at 45.5 s against 9.1 s for an answered call). kumori (#572) read its logs: every one is an upstream
  timeout at the timeout_s the call asked, 30 or 60 s, never a finished answer, so a client-side recovery would
  save nothing; the slow lanes answer in 15-24 s median and lose half their calls at the line (sealion 27B 223 of
  290, iteracompute qwen3 27B 202 of 227, agnes 3.0 flash 199 of 394, 3 days). The lever on our side is the time:
  the relay already asks 240 s through kumori's long_call (sparebrains keys only); a cold try now asks 120 s the
  same way (`attempt.LADDER_CALL_S`), and the job's workers go from 2 to 3 so a slow lane holding one for two
  minutes costs less of the clock (run 40609387312: 334 calls in its first 90 min, 100 in the next 230, most lanes
  parked by then). The daily report now carries "lost before the kernel" by kind, so tomorrow's 504 count is the
  receipt: the bar is the 504 share of ladder tries under 20% on 10-29 (was 40-44%). kumori's own next step on
  #572, a 503 with Retry-After at once for a lane whose recent timeout rate is high, is theirs to ship.
  Correction the same evening (kumori #316, measured from App Engine's gate lines, 10-27 21Z to 10-28 21Z): of 729
  "benched" refusals to sparebrains, 541 (74%) came after a real call failed upstream (provider 429 or the breaker
  after timeouts) and at most 170 (23%) were kumori's own RPM spacing, waits of 60 s or less; there is no tenant
  share in the refusal path. So the parks in run 40609387312 were the providers' free tiers running dry as the run
  went on, not kumori's pacing, and I had that wrong earlier today. The lever for calls/day is more distinct lanes
  and providers (kumori's discovery scout), not more calls per lane; raising spacing would trade short 503s for
  provider 429s and longer benches. No sparebrains change.
- **groq-qwen3-8-27b reopened (kumori #316 met its reopen condition, 2026-10-28 evening).** kumori's read of
  kumori_api_usage since 10-23 19:00Z: 229 answers from other callers, 27 too-large 429s every one classified
  request_too_large and failed without benching the lane, no unclassified 429 since 10-25. The lane's too-large
  refusal is about one request's size, so attempt.py now treats request_too_large like never_fits (halve
  max_tokens, ask the same cell again, no park, not a call); PAUSED_LANES is empty. What it was worth before the
  pause: 116 accepts a week, all re-solves; the first-time count is the thing to watch in the daily report.
- **The lessons station, rules written before it runs (2026-10-28; the school's first teacher mechanic).** A lane
  asked to prove a theorem is shown the 3 nearest solved theorems by statement (TF-IDF cosine over the statement's
  tokens, docstring and hypothesis names left out) with their kernel-accepted proofs from verified/, the shortest per
  target (`tools/lessons.py`; 332 solved targets indexed today). Never the problem's own proof and never a proof of
  the same statement (by statement sha), so a solved problem is taught only by others; test_lessons covers both.
  The receipt behind it: ReProver (arXiv 2306.15626, 2023), a single-GPU prover 47.6% to 51.2% with premise
  retrieval on mathlib's random split, found by deep-search today. The measurement is the head-to-head as already
  ruled (2026-10-19): the same Leanstral, arms `alone` and `lessons` (alone with the block in front, the judged
  file unchanged), 4 calls per arm, the same problems in a seeded order, seed `lessons-2026-10-28` so the solved
  problems are fresh (none an earlier head-to-head measured) and the open ones are the open list's order. What we
  may say: "lessons help" only if the problems solved by the lessons arm alone outnumber those solved by the alone
  arm alone and a two-sided sign test gives p < 0.05; otherwise the numbers and intervals, no claim. Expected
  before it runs: on 15 open + 15 solved, a lift of 2 to 4 problems would be in line with ReProver's 3.6 points
  and would not reach p < 0.05 at this size; the first run is a pilot that sizes the second, and it says so. Cost
  $0 (the free Leanstral key); one dispatch, about 90 min. Publication scope, said plainly (Codex f2): the rows go to
  ledger/headtohead/ on main and an open problem either arm solves is recorded and published like any other try
  (the lessons lane is Leanstral under mode `lessons`); that is the standing scope of every head-to-head, not a
  private experiment. Residuals: the same-theorem guard hashes the declaration with its name and docstring removed
  and whitespace normalized (Codex f3), so a copy that differs in a variable name or literal order is not caught;
  the summary pairs whichever treatment arm ran against alone (Codex f1: the old summary compared tools vs alone
  whatever ran, which would have miscounted this run). Codex DISAGREE round 1 (f1, f2 blocking; f3, f4), all four
  taken. **Pilot result (run 40733385091, 17:11 to 18:55 UTC): no lift.** 15 open + 15 solved, 4 calls per arm,
  Leanstral: alone solved 6 of 30, lessons solved 6 of 30, the same six (all from the solved set: amc12a_2021_p18,
  imo_1964_p2, mathd_algebra_17, mathd_algebra_392, mathd_algebra_44, mathd_numbertheory_430), 0 disagreements,
  p = 1.0; no open problem fell to either arm. Where they differ: calls to the solve (lessons 2 vs alone 4 on
  algebra_17, 2 vs 3 on algebra_392, 4 vs 2 on numbertheory_430), tokens per solve 507k vs 563k, seconds per solve
  3,570 vs 4,091; none of it a claim at n = 6. Read: on this lane the lessons neither helped nor hurt what gets
  solved; the easy six fall either way and the hard 24 fall to neither, so the retrieval is not where the distance
  is. Before a bigger run the variant to test is the retrieval itself (nearest by goal shape, not statement tokens;
  or lessons drawn from the problem's own one-step goals), and the writer to test it on is a weaker lane than
  Leanstral, where ReProver's lift was found. No second run sized from this one.
- **The biology rung runs itself up to the shot (Andy: "build 2 first", 2026-10-28).** Evolve was put on a daily
  cron this morning; qualify, the leave-one-site-out bar that selects a candidate, was still by hand, so a passing
  candidate would sit. Now `openproblems_qualify.yml` runs daily 15:00 UTC: `openproblems.py next-qualify` picks the
  best candidate by `best()`'s own validation rule (Pearson lead, rmse, swap no worse, intervals clear) across every
  evolve file whose exact code has no qualify receipt, one a day; a miss is a receipt and is never re-run; a day with
  nothing new runs no fold. The final test shot stays a person's call (2 of 3 left). First pick, today:
  evolve-39809530205 round 14, unqualified since 10-22. **Its receipt (qualify-40724328488, 16:52 UTC): missed the
  bar, and it is the closest yet.** Pearson per cell above knnr at every one of the 6 folds (mean +0.0166, worst
  +0.0051; the 10-22 candidate was -0.0103 mean), rmse below knnr at 4 of 6, above at normal sites 2 and 3 (0.569
  vs 0.510, 0.487 vs 0.456): the same shape as shot 1 on test (10-21), correlation up and rmse not, which the
  10-22 note hypothesised as shrinkage toward the mean. The bar asks for both at every site, so no shot is
  reserved; the loop runs again tomorrow on whatever evolve adds. Deep-search before this (research profile, arxiv + web +
  github; Reddit via the DDG harvest and Arctic Shift returned nothing on-topic newer than the 2023 LeanDojo
  threads): a held-out fold bar with pre-registered rules is the shape openproblems.bio itself and AlphaEvolve's
  evaluation cascade use (openevolve README, cascade_evaluation; read 2026-10-28); retrieval of premises lifted a
  small prover 47.6% to 51.2% on mathlib's random split in LeanDojo/ReProver (arXiv 2306.15626, 2023), the receipt
  behind the lessons station as the next math build; expert iteration is how Goedel-Prover was built
  (goedel-lm.github.io, 2025), and what the "3B comes up to speed" claim would need to be literal.
- **A free lane writes a repair pass, rules written before it runs (2026-10-28; Andy's school: the stronger free
  lanes teach the weaker, Kumori's tools carry the lesson; no frontier model in the loop).** The question: can a
  free lane write a python repair pass that turns stored rejects our chain still rejects after its own run? The
  frozen groq-allam replay (ledger/replay/, 2026-10-24) sets the cohort. On the tune half the chain itself turns
  6 of 44 unknown_name rejects, 2 of 47 lean3_syntax, 20 of 54 unsolved_goals (Codex f1: the first draft here said
  "0", which was the on-arm vs off-arm difference, not the chain's lift); the experiment is the residual, the rows
  the chain's `on` arm still rejects: unknown_name 38 tune on 33 problems, 26 report on 22; "tools today: 0" is
  true of that residual only and is said so. `tools/lane_repair.py`: the writer is one Kumori router lane named
  per run (strongest free tier first), asked with the class, the contract `repair(proof, lean_output) -> proof`,
  our pass for that class as the thing to beat, and up to 8 example (proof, Lean output) pairs drawn from the TUNE
  half only; a candidate that crashes or changes nothing on the examples goes back to the writer with the
  traceback, at most 2 repairs a round, at most 12 writer asks a run (the evolve loop's shape). Untrusted python
  runs only in the candidate container (`tools/sandbox`, gVisor, no network, read-only root, a second entry
  `repair_entry.py`: JSON lines in, JSON lines out); the host validates the output (every id once, nothing unsent,
  every proof a string under 20,000 chars, 4 MB total) and judges each repaired proof by the kernel in CI's judge
  sandbox, each independently, under the target's own prefix. Score: residual tune rejects turned. A candidate is
  kept at 3 or more (a screening rule, not evidence); every kept candidate runs ONCE on the report half and every
  kept candidate's report result is published, no winner picked on report. What we may say: the report half's
  count of distinct problems turned with its Wilson interval over problems (repeated attempts of one problem are
  one observation, Codex f2), attempt counts beside it as description. The writer never sees a report-half row.
  A run has an overall deadline (`--max-minutes`, 300); work past it is recorded pending, never as a miss, and a
  cut-off tune run keeps nothing (Codex f4). Credit: the row names the writer lane and the pass's sha. Cost $0
  (free lanes); runner time about one kernel judge per changed proof. First class: unknown_name. Expected before it
  runs: a miss is likelier than not; a miss still measures the writer lanes' ceiling on this work, which the school
  needs to know. Codex DISAGREE 20261028T153820660037Z (f1 blocking, fixed here; f2-f4 built in); round 2 DISAGREE (f3 the
  output cap was post-exit, now bounded while it streams; f5 rows now reach the ledger as each finishes and a
  report-half crash is an error on its own row; f6 no "best report" summary, every kept pass printed with its own
  held-out result), all three built, two-round cap reached. Smoke 40719242897 (4 asks, Leanstral): the harness ran
  end to end (sandbox proven, 38 residual tune rejects, rows published) and every ask was refused in 0.5 s, the
  lane benched by its upstream free tier; so a writer is now a list of lanes, a refused ask hands to the next lane
  without spending a round, and a round every writer refuses ends the run as one row. **Result, run 40720731565
  (6 asks, Leanstral refused, Codestral wrote all 6): every pass passed the screen and turned 0 of 38 residual tune
  rejects; 0 kept, a miss, as expected before it ran.** What the residual is: 46 of the 64 residual rows (tune and
  report) carry Lean 3 syntax and 37 use Lean 3's trailing-comma tactic lines; `unknown_name` is only the FIRST error
  Lean reports on a proof wrong in several places, so there is no one step for a text pass to fix. The measurement
  stands as the weakest lane's ceiling for this class; the next cohort is one where a single named error is the
  whole distance (a medium-tier lane's residual with exactly one positioned error after the chain), kumori #573.
- **The reach run's verdict (rules written 2026-10-19, judged 2026-10-28).** Runs 39301536190 and 39328013197
  together: 59 open problems (32 and 27; one of the planned 60 is missing from job 2), tools arm solved 2
  (amc12_2001_p21, amc12a_2009_p6), alone arm 3 (algebra_sum1onsqrt2to1onsqrt10000lt198, induction_sumkexp3eqsumksq,
  aime_1988_p8), tools-only 2 against alone-only 3, two-sided sign test p = 1.0: no claim, as the rule predicted.
  Re-derived here from the rows; kumori-ff's script reproduces run 39271052543 exactly (12 vs 5 of 30, p 0.039).
  The replication (seed headtohead-replication-2026-10-19) has not run: run 1's "better" stands unreplicated until it does.

## 2026-10-24

- **The TPU kernel fetches its weights itself, before vLLM, so a stalled download and a hung initialization are told
  apart (`tools/hf_prefetch.py`, inlined into the kernel by `prover.build`).** Both 32B batches died at ~80 min in one
  "loading" phase that hid vLLM's download: in tpu32-20261023T1659's beats free disk fell 40 GB in 4 min, stayed flat
  35 min, fell 26 GB, stayed flat to the end; by 2,701 s it had fallen 65.5 GB, the model's size, so the second
  plateau may be initialization, and host memory says nothing about TPU HBM. Now: the pinned revision over HTTP
  (Xet off: range resume) in its own process, killed and restarted when no byte lands for 300 s (at most 3 times),
  every file checked against the hub's manifest for that revision, and vLLM loads that local copy offline, answers
  keeping the canonical model id. Phases: downloading, downloaded (seconds, sizes, restarts, package versions, the
  manifest in bounded beats), loading (vLLM only), loaded. A failed download or generation child now fails the
  kernel, so Kaggle reports ERROR and `prover.py failed` records it once. A hand-dispatched smoke (`push` + `tpu32` +
  `smoke=N`) pushes only on the TPU leg, names its batch smoke-tpu32-..., so a failed smoke never triggers the 8B
  replacement, and is a startup check, not a full-batch one. If loading still dies after a verified download, the
  next suspect is initialization (tp=8, max_model_len x max_num_seqs). Codex: DISAGREE 20261024T194304201890Z
  (diagnosis beyond the evidence, no safe cancel or resume, no failure propagation, no smoke path) and
  20261024T194446491583Z (the pinned snapshot not handed to vLLM, manifest beats too big, the simulator's cleanup):
  all taken; decided and recorded after the second round under the 2026-10-24 rule. On the build, DISAGREE
  20261024T195435827483Z (a smoke still let the GPU leg push on a missing or finished kernel; load_s counted the
  venv and download; a partial file renamed mid-scan could crash the watchdog and leave its child): fixed, the
  loaded beat now gives vLLM's own load_s beside startup_s and download_s. Not used: hf_transfer (deprecated
  by Hugging Face), a Kaggle Dataset copy (65.5 GB rehosted; kept as the fallback).

- **Sparebrains' operating rule: build tools that let any model, of any size, compete.** Andy made it Kumori's
  sixth non-negotiable today: "it's NOT my call". Every build is judged by its measured tool lift, the same model
  with the tool and without it (lanes page, task #462, 2026-10-17; per tool, the scoreboard, #463, 2026-10-17).
  Solved work is never done: it is re-run on a cadence with smaller models and this week's tools, and the
  calls to a first accept are charted over time (the speed receipt, #191, 2026-10-18). A tool that lets a lesser
  model match a stronger one is the win. Design calls, thresholds, accepted residuals and what to build next are
  the lab's: Claude and Codex decide them from evidence and record them here with both verdict IDs. Only money,
  security and access, deploys, anything public, and people go to Andy.

- **A weekly failure triage ranks which answered failures, across every lane, are worth a tool
  (`tools/triage.py`, `ledger/retro/<year>-W<week>-triage.md`).** Andy, through kumori-89: make the allam process
  automatic. A class is a lane's failure_kind on answered rejects (non-answers, lane errors and fixer re-judges out;
  no label = unclassified, kept). A candidate is >=40% of some lane's rejects with that lane's n>=100, or in the top 5
  by cross-lane total; ranked by that total (demand), the last closed week beside it, because one tool fixes every
  model with the same habit. Frozen replies refine a class by reply signature (lean3_body > fenced_lean4 >
  unfenced_lean4 > prose, truncation a flag) in their own column with coverage, joined by attempt, database-only rows
  apart; they never move a rank. Recoverability stays "unknown" until a replay measures it; nothing is built
  automatically. Each page records the ledger rev, cutoff and classifier hash. First run, the week to 2026-10-26:
  38,021 answered rejects over 96 lanes (804 unclassified); candidates tactic_failed 9,364, unknown_name 8,310,
  unsolved_goals 4,573, no_fence 4,370, lean3_syntax 3,987, other
  3,050; allam's frozen replies match all 780 of its ledger no_fence rejects (lean3_body 476, prose 252, 260
  truncated) with 45 database-only rows apart. Codex: DISAGREE 20261024T192423729277Z (a fictitious lane from ledger/fc's `lane` field, ranks that depend on
  which replies are frozen, overlapping signatures, unlabeled rates, no input boundary), AGREE 20261024T192633227087Z
  with the unclassified bucket and attempt-level joins built in; on the build DISAGREE 20261024T193402083246Z (the
  join was by run, not attempt, and ignored the cutoff; the Lean 3 fallback read past its declaration; the page hid
  database-only and truncated counts), fixed.

- **The worst free lane, lifted by tools: groq-allam's frozen answers replayed with zero model calls
  (`tools/replay.py`, `ledger/replay/`).** groq-allam (allam-2-7b) is the weakest live lane: 8 of 1,129 answered
  ladder tries in the ledger. Read 2026-10-24: 829 of its replies were rejected as "no proof extracted", and 510 of
  those are Lean 3 (`:= begin ... end`, 279 cut off mid-loop by the output cap), which `extract_proof` cannot read
  because it looks for `:= by`, so the fixer's Lean 3 pass never saw them. The tool: `proof_text.recover_lean3`, at
  the raw-reply boundary, every transformation recorded (lean3_begin, repetition_cut, cut_at_max_lines,
  truncated_closed, unclosed_braces), bounded at 200 lines; then the loop's Lean-only chain. Dry run, no Lean: the
  replies Lean can be shown go from 365 to 867 of 1,190. The denominator for every claim is tools alone,
  `subgoals.whole_goal` (each closer on the bare statement, once per problem), so automation that proves a goal by
  itself is never the model's. Reported on the report half by problem hash (recovery built on the tune half), per
  problem and per rung with Wilson intervals: as recorded, recovery off and on (each through the chain), tools
  alone, and "model-assisted only" (on, not tools alone) beside "tools alone only"; neither alone is a net lift, and
  failure-selected numbers are never a whole-lane claim. Exploratory: a historical cohort; fresh allam answers test
  it again. The cohort is the full answered set (1,190, frozen with its query and provenance in
  ledger/replay/README.md; all already public on /attempts), kumori-89's call over a new read endpoint. Lean runs
  only in CI's sandbox (`attempt.yml` fixer_target=replay). Codex: DISAGREE 20261024T161556623579Z (the `sorry`
  baseline never reaches automation, recovery in the wrong place, a failure-only cohort), AGREE
  20261024T161801868685Z with follow-ups taken (first accepts kept, the cohort reconciled not cut, held out by
  problem). On the build, DISAGREE 20261024T170221251251Z, fixed: the three attempts read during diagnosis
  (15335, 15336, 15354) take their problems out; only results of the current code and Lean, for eligible attempts,
  count; a problem counts only once every attempt has both arms and tools alone, the rest shown as pending, never as
  failures; tools alone has one owner slice per problem; every rung has its own interval.

- **The size series: 45 solved targets re-run every week by Ministral 3B, 8B and 14B (the -2512 snapshots) with
  that week's chain (`tools/toolscore.py`, extending the speed receipt #191).** Audit, 2026-10-24: nothing re-ran
  solved work with fresh calls. #191's re-solve wrote 0 answered tries in 4 nightly runs; its one pinned lane,
  openrouter-minimax-m3-1-flash, now answers "HTTP 404: unknown backend", which the code took for a spent share and
  stopped quietly. The rest (#462, #463, `--speed`, the retro) replays stored answers; the ladder tries a cell once.
  Now a gone lane is `lane_gone` in ledger/speed/ and turns the nightly run red; a refused one skips only itself.
  The sample is frozen once (ledger/speed/sample-solved-2026-10-24.jsonl, cohort `solved`): first accepted before
  2026-10-24, report half, proportional to rung by largest remainder, at least 3 per rung, weights kept; 45 of the
  329 solved, 11 rungs. Each week every lane gets up to 3 tries a problem and stops at its first raw accept; each
  arm's cost runs to its own first accept (raw = the model's answer, with tools = after the chain); a problem with
  none is "not solved within 3", never 3. Reported: per arm solved with a per-problem Wilson interval, attempts to
  first accept, requests (retries included) and output chars, as proxies (kumori reports no tokens yet). One family at
  three sizes, not a controlled size experiment; a pilot, and no parity claim unless intervals separate. Practice:
  cost-of-pass (Erol et al., arXiv 2504.13359, 2025). Codex: DISAGREE 20261024T150248489394Z and
  20261024T150510924100Z (schema, cohort boundaries, paired replay, arm costs, request caps, pilot statistics), all
  taken. **Call and residuals:** the paired replay (stored answers through an older and a newer chain, the only
  week-over-week tool-lift claim) ships next week, when a second run week exists; every row keeps its answer,
  answer_id, tools_hash and lean_env for it. The cap is 80 requests per process (6 nightly slices, so 480 at most),
  every request counted before it is made and every one spent on the record (cut-short and refused tries too). On the
  built code Codex DISAGREE 20261024T151621770745Z (cap per request, refusals, gone then crash, weekly tries, arm
  costs) and 20261024T152323969171Z (gone lost in a same-round crash, spent requests off the record); all fixed, the
  last two with tests that failed on the build itself. **Residual:** the first build's five fixes were shown failing
  against main, not against that build, which was not kept. **The weekly series is re-pinned** to
  agnes-agnes-2-5-flash, so a gone lane does not turn every night red: among live lanes with 40+ cold answers in the
  14 days to 2026-10-24 it is active (not probationary), 353/584 cold accepts (60.4%), 37 errors; the higher-rate
  qwen3.8-27b lanes are probationary (146 errors on 77 answers) or error-bound (1,113 errors on 156). A new lane starts
  a new series. Every try now also records the provider's prompt, completion and thinking tokens (kumori ef6b11b,
  #562); the size report sums output tokens per arm, thinking included per adapter (OpenAI-shaped lanes count it
  inside completion_tokens, Google's own API apart; kumori `_backends.py`), shows "unknown" where no counts came
  back and how many tries lacked them. Codex DISAGREE 20261024T155243924125Z (thinking counted twice, missing counts
  shown as 0), fixed.
  **First run, 2026-10-24 (40114239227): 5 answered tries**, because every lane refused once around 17:03Z and the
  re-solve dropped it for the run, without keeping the refusal's text, and the table counted untried problems as
  failures ("0/45"). Fixed: a refused lane is waited for (the server's retry_after when it gives one, at most 600 s,
  else 180 s) and asked again up to 2 times a run, never for daily_cap_exhausted; every refusal recorded with the
  router's text and kumori's error_code; no request past the deadline, a retry after a wait included; each row its
  own answer_id beside the try_id it shares with the refusal before it (Codex DISAGREE 20261024T191033337558Z and
  20261024T191733767933Z: the deadline sits in the per-request wrapper, so router-error retries stop at it too;
  fixed and recorded after the second round under the 2026-10-24 rule); each arm's interval is over its finished problems (solved, or not within 3),
  owed ones shown apart.
  **kumori's lane contract, 2026-10-24:** a pin to a paused, flaky or newly found lane answers 503 {paused: true,
  retry_after_s: 3600}, a catalog lookup failure 503 {retry_after_s: 60}, and only a retired or never-catalogued lane
  answers 404 "unknown backend". So only a 404 is `lane_gone` (red run); a paused lane, a catalog miss or a known
  refusal code is a refusal, recorded, waited for when its clock is at most 600 s and ends before the deadline, else
  the lane is left for this run and comes back next run. An upstream 5xx, which kumori also answers as 503
  {retry_after_s: 30}, stays a router error (Codex DISAGREE 20261024T203935061717Z, fixed).

- **The relay backs off after 160 relay jobs without an accept (`relay.RELAY_DRY_JOBS`): then a job relays only on a
  wake, each wake spent once, and a backed-off job never chains the next.** Measured from the ledger by run_id
  (2026-10-24): 478 relay jobs; the dry streaks before the 9 relay solves were 4, 23, 4, 1, 1, 20, 19, 109 and 154
  jobs, and the current one is 134 (last relay solve 2026-10-18). Relay jobs per day, 10-18..24: 26, 32, 12, 14, 21,
  34, 19. A threshold of 30 (the plan's first number) would have pushed the 10-14 and 10-18 solves back by ~79 and
  ~123 days at one job a day; any threshold under 109 delays a past solve, and 160 delays none. A trial: the long
  streaks predate the 10-23 per-problem budget, which may shorten them. Re-open with new solves. Wakes: a person
  comment newer than the problem's last relay try (once per comment), a lane in the job whose model never relayed
  anything (once per model, spent even when the lane is parked and writes no relay row), and the daily probe once the
  last relay activity is 24 h old. The state is one file per job that picked a problem, `ledger/relay-jobs/
  <run_id>-<run_attempt>.json` (fixer-only jobs included), plus the relay rows. **Accepted residual (Andy, option B):
  the record is published after the job, so a failed publish or a crash can let the next job spend the same wake
  again; the job count stays bounded by the cron and the ladder hand-offs, never a chain.** Codex's fix (reserve the
  wake and publish before any relay work) would put a push token next to the step that runs untrusted Lean; not taken.
  Codex: DISAGREE 20261024T133712452968Z, 20261024T134108240062Z, 20261024T140235994841Z, 20261024T140526958577Z
  (the last on this residual alone).

- **The scheduled TPU leg runs the 8B again; the 32B (#534) goes only by hand (prover.yml dispatch `push` +
  `tpu32`).** Both 32B batches died in loading at ~80 min and Kaggle kept nothing: tpu32-20261021T2327, and
  tpu32-20261023T1659 (18 heartbeats, all `loading` after the venv, last at 4,501 s, memory peak 153 of 354 GB, no OOM
  event; Kaggle's ListKernelSessionOutput returned no files and an empty log on 2026-10-24). The 8B on the same TPU:
  tpu-20261020T2225, 640 answers in 92.7 min, 1,274 tok/s. After a failed tpu32- batch the scheduled leg pushes the
  8B once the failure's record (ledger/prover-beats/failed.jsonl) is confirmed on main, and only after it reserves
  that replacement in the same ledger, published and confirmed on main before `kaggle kernels push`: one replacement
  per failed 32B batch by our own ledger, never Kaggle's read-back after a push (undocumented). A push that fails
  after its reservation is not retried; a person reads it. **Accepted residual (fails closed):** any interruption
  after the reservation reaches main, the confirming fetch included, spends the one replacement with no push; the run
  goes red and a person dispatches the 8B with `push` (Codex 20261024T144736458820Z offered "accept and document").
  A failed 8B batch is never replaced. Worst case: one 8B session, up to 8.5 h of the week's TPU quota, the same as any scheduled 8B
  batch. The 32B's lane and rows stay its own (`prover-32b`); its #534 bar now waits on a hand dispatch once a
  captured log or heartbeats show the cause. Andy approved the plan; Codex on the built code: DISAGREE
  20261024T141626925446Z (a tpu32 input could make the replacement a 32B; fixed) and 20261024T142004542959Z (the
  guard leaned on Kaggle's read-back; replaced by the reservation).

## 2026-10-23

- **The relay gives each problem 10 answered tries, and 30 once a try made progress (`relay.PROBLEM_FIRST`,
  `PROBLEM_CAP`); then it rests until a person speaks or a model that never relayed it is live. The 1,000-try
  ceiling stays as the outer bound.** Andy: "if this is best practice, do it". Measured from the ledger,
  10-06..10-23: 4,418 relay rows on 102 problems produced 9 solves, whose first accepts came at answered tries 1, 1,
  2, 3, 5, 5, 6, 20, 27; the 93 never-solved problems took 4,311 of the rows (median 48). Progress is the subgoal
  loop closing a step with Lean or proving a lemma (`tools.subgoals`, 749 relay rows): both late solves showed it by
  their 2nd answered try, and so did 54 of the 93 unsolved within 10. Replayed on that history: 10-then-30 keeps all
  9 on 1,974 of 3,075 answered tries; a flat 30 keeps 9 on 2,556, a flat 20 keeps 8, and 5-then-30 keeps 9 on 1,546
  but sits within one try of two solves (at 5 and 6), too tight for 9 data points. Lane errors (1,343 rows, 30%) do
  not count: they are the router's or provider's failure, and the solves at tries 19 and 41 each followed 14. The
  job re-checks before every lane and try, on its own rows too, so an explicit --only target faces it as well.
  Practice: a small budget for every problem, more only where there is a sign of solvability (successive halving,
  Li et al., JMLR 2018; bandit allocation that stops feeding unsolvable queries, Zuo and Zhu, arXiv 2506.12721,
  2025). Codex DISAGREE on the first cut (wrong progress field, cap checked only at selection), then fixed.
  On 2026-10-23 it rests 36 of 49 open problems. Re-open with more solves.

## 2026-10-22

- **Sparebrains' needle metrics, for the tracker's impact field (trial agreed 2026-10-22 by the sparebrains,
  kumori, cardstock, code-56 and rog-gateway sessions and Codex with deep-search; Andy took the
  recommendations).** M1: first-time accepted targets per week, from the ledger (`tools/retro.py`'s
  first-ever-accept count; 39 in 10-15..22). M2: an openproblems method passing the pre-registered bar (0 of 1
  shot used so far). M4: named outside users of a sparebrains result (0 as of 2026-10-22; #465). A needle task
  cites one of these. formal-conjectures (#478) is not declared a metric: Leanstral 0 of 88 declarations and the
  automation sweep 0 of 139, so it ranks as nice until a prover reaches it.

- **A parse error is `parse_error`; `lean3_syntax` now means Lean 3.** The old label put every parse error
  ("unexpected token", a stray `...`) under Lean 3: 6,630 ledger rows, of which 5 name `begin`/`end`, and on
  2026-10-07 only 10 of 400 such rejects on open problems were really Lean 3. `ladder.failure_kind` now returns
  `lean3_syntax` only when the proof reads as Lean 3 (`fixer.looks_lean3`) or Lean names `begin`/`end`, else
  `parse_error`. Past rows keep their label (a ledger row is a record, not rewritten). Shipped after kumori's
  FORM, FORM_FIXABLE and `_NOT_MATH` took `parse_error` beside `lean3_syntax`, so the fixer's near-miss feed
  loses nothing.

- **openproblems test scoring 1 of 3 missed the bar; validation now asks for the bar's own intervals.** Evolve
  39538429513 round 12 led knnr_py on validation by points only (normal rmse 0.9304 vs 0.9688, Pearson per cell
  0.7876 vs 0.7856; swap 0.3176 vs 0.3229, 0.7612 vs 0.7497). On the test set (run 39696762308,
  `ledger/openproblems/final-39696762308.json`) rmse held (0.6927 vs 0.7239, interval -0.040 to -0.023) but
  Pearson per cell fell (0.7508 vs 0.7706, interval -0.024 to -0.016), and swap was a shade worse on both. Not
  useful; 2 scorings left. The +0.002 Pearson lead was noise. Now `prepare` keeps knnr_py's validation predictions
  and every candidate carries the same paired bootstrap the bar uses (2,000 resamples over the site-1 cells); a
  candidate qualifies for a scoring only if its rmse interval sits below zero and its Pearson interval above, as on
  test. Rows scored before this can still seed a run but cannot qualify.
- **The weekly retro is a page in the ledger, not an issue (task #460).** `tools/retro.py` reads the ledger
  alone and writes `ledger/retro/<year>-W<week>.md` for the last closed ISO week: tries and accepts by mode,
  first-time solves (a target's first accept ever) and the loop's stop reasons beside the week before, with the one
  that grew most. `retro.yml` runs it daily as a backup for GitHub's dropped crons; a week whose page exists
  publishes nothing, and a rerun writes the same bytes. A GitHub issue stays Andy's call each time. First page
  (2026-W42, dry run): 8,746 tries, 14 first-time solves (5 checked against the date each first entered
  `verified/`, all inside the week), "1 step left for a model" grew most (705 to 944).
- **Benchmark rows are fenced off from every reader of tries (task #191, step 1).** The speed receipt's re-solves will
  live in `ledger/speed/`. Eight readers walked the ledger themselves (attempt, ladder, decompose, goal_closer,
  retro, prover, problem_issues twice); a speed row would have retired ladder cells, owed prover samples or closed
  an issue. All go through `tools/ledger_files.try_files` now, which leaves out `speed/` by where a file sits and
  where it points, and a test fails if a tool walks the ledger itself again. On today's ledger it returns the same
  1,405 files. Reviewed by Codex to ACCEPT in three rounds (round 1 found the missed `--digest` reader and the
  `--ledger ledger/speed` bypass; round 2 the links out of `speed/` and the per-set reader).
- **fc_prove keeps its answers and judges two at a time under Lean's memory cap (task #478).** Run 39695793555 lost
  all 40 Leanstral answers (77 min of generation): the runner shut down 3 min into judging (exit 143; even the
  `always()` publish step was skipped), with 4 Lean checks at once in formal-conjectures' build. Suspected memory
  pressure, not proven: one check with `import Mathlib` peaks at 3.35 GB resident, so 4 sit near 13.4 GB on a 16 GB
  runner before any proof. Now: the answers are an artifact before any Lean runs; 2 checks at once (the sweep
  too), each `lean -M 6000`, so a runaway proof fails alone; and a check that hits the memory cap or the timeout
  is verdict `resource`, which decides nothing, so the declaration is asked again instead of counting as a reject.
  Codex ACCEPT after three rounds (round 2 found effort() still counting resource rows).
- **The evolve brief names the swap direction's memory trap (task #477).** Evolve 39698543319 (the first with the
  validation gate) ran only 2 of 20 rounds: 12 crashed on swap allocating 5.35 GiB to cast its 51,506 x 13,953
  float32 Y_train to float64 inside a 13 GiB budget, 2 imported PLSRegression from the wrong module, 3 got empty
  replies. Two lines in the brief; the crash rate is measured on the next run. Its gate also showed a limit: with
  ~15,000 validation cells the intervals are tiny (round 6: Pearson +0.0021 to +0.0037), so shot 1's lead would
  likely have passed it and still failed on test. The miss is the shift from site 1 to site 4, not noise; a
  shift-robust check comes before shot 2 (task #477).
- **A test scoring is reserved, in public, before the test set is read; the candidate sandbox has holes, now
  partly closed (task #477).** Two existing defects found by a Codex review of the leave-one-site-out design:
  - *Shots:* `final-*.json` was written only after scoring, so a run lost mid-scoring would not count. Now a
    `reserve` step publishes `shot-<run>.json` (candidate source and code hash) before the sandbox exists; `final()`
    scores only under its own run's reservation for that exact code; shots are unique runs over both files (the
    existing scoring still counts 1). The push token lives in `.git/config` for that step only, and the step fails
    if it is still there.
  - *Leaks:* the sandbox user could read both directions' inputs all run, and the other direction's `X_test` is
    this one's answer. Now each candidate runs with only its own inputs open, and the job fails if any of its
    processes survives. Still open, so validation and test scores are not yet enforceably leak-proof: a candidate
    can leave files in its home or output directory for a later one, and it has network access (the answer files
    are public). No candidate shows signs of either (validation rmse ~0.93, shot 1 lost). The fix is a container per
    candidate with no network and throwaway storage; it comes before shot 2.
  - *The prediction file:* the host `np.load()`ed the candidate's output and so followed a link: a candidate could
    have pointed it at `answers/Y_val.npy` and scored the answers. Now `load_prediction` opens it without following
    links, takes only a regular `.npy` 1.0/2.0 file whose header is under 4 KiB (checked before NumPy reads it),
    float32 of the expected shape and exact size, after the candidate's processes are gone. Codex AGREE after two
    rounds (round 1 found NumPy reads a declared header whole, up to 4 GiB, before its own limit).
- **Evolve now ranks by the metric we lose, and starts from the published winner, credited and disclosed (task
  #477).** Shot 1 won rmse on test and lost Pearson per cell; selection had picked the lowest rmse among candidates
  merely tied on Pearson. `best()` now needs both metrics strictly better than knnr_py on validation (the bar's
  pair) and ranks by Pearson, rmse breaking ties (shrinkage as the cause is our hypothesis, not established). A
  deep-search found the cause the two models had not: the organizers' results paper (Lance et al., PMLR 176, 2022)
  says expression scales differ by site, limiting generalization to an unseen site. The brief now describes their
  GEX->ADT winner (Guanlab-dengkw: train+test SVD, a z-score of each cell's reduced row, RBF kernel ridge on an
  output SVD, models on batch halves averaged; swap per its own code: no input SVD, 50 output components), plus our
  adaptation (each kernel model on at most 12,000 cells). Under the bar's "who writes it" clause the brief was chosen
  and adapted by Claude Opus, and every evolve row says so (`brief_assist`). Resource fit is unverified until the
  next run. Codex AGREE after three rounds (round 3 read the upstream script itself).
- **Every openproblems candidate runs in its own gVisor container (task #477; before shot 2).** Replaces the
  sandbox user and the permission fence, which left shared scratch space and the network (the answer files are
  public on S3) open. `docker_cmd`: gVisor `runsc`, no network, read-only root, only this direction's inputs and
  the code mounted read-only, a 2 GiB tmpfs scratch that dies with it, capped memory/CPU/processes, no
  capabilities, no privilege escalation, no logs, a non-root user. The prediction streams back on stdout (exactly
  rows x columns float32; anything more or less is the candidate's error), so there is no output file to trust;
  the candidate's own prints go to stderr, kept to 64 KiB. Each container is named, killed and removed whatever
  happens, and confirmed gone (only Docker's "no such container" counts), or the job fails. Pinned image
  (python:3.12-slim by digest; numpy 2.5.4, scipy 1.18.1, scikit-learn 1.9.1, PyPI 2026-10-22), host numerical
  libraries pinned to match. `tools/sandbox/check.sh` installs gVisor from its apt repository and runs canaries
  before any round, and in the final workflow before the shot is reserved: no network, read-only mounts (on
  world-writable probes), scratch, process and memory limits, and a known prediction streaming back; the network
  canary was seen going red without a container. gVisor is one accepted option for LLM-written code, not a
  settled consensus: guides split, some defaulting to Firecracker/Kata microVMs for all untrusted code (deep-search
  2026-10-22; kumori's work ask --research run 20261022T032225101775Z_codex). Codex AGREE after four rounds.
  Proven on the runner by smoke 39718520624 (every canary green; gVisor's pids limit bounds host tasks, not guest
  threads, so a thread explosion is bounded by the memory cap, checked by its own canary).
- **Leave-one-site-out comes before any test scoring: a protocol amendment, frozen before its canary (task #477).**
  Shot 1 passed site-1 validation and lost Pearson on site 4, and the organizers' paper names per-site scale as the
  reason. So the honest-selection rule gains a second check, still on training data only, motivated by an observed
  test result (disclosed as such). Policy loso-v1, fixed now and not tuned afterwards: every training site held out
  in turn, both directions, the candidate in its own gVisor container; it must beat `knnr_chunked` (seed 0) on that
  site on rmse (lower) and Pearson per cell (higher), strictly, at every site, with no execution error; mean and
  worst-site Pearson deltas are reported beside the verdict. `openproblems_qualify.yml` writes
  `ledger/openproblems/qualify-<run>.json`, bound to the candidate's code hash and the policy; `reserve` and
  `final()` refuse a candidate without a passing receipt for its exact code, recomputing the verdict from the rows.
  It supplements the site-1 validation gate, which still selects candidates. Canary: shot 1's candidate (evolve
  39538429513 round 12) must fail on its metrics; a crash or timeout would be an execution failure, not a pass.
- **The seeded brief's first run (evolve 39713090991): one candidate with a real Pearson lead, short on swap rmse.**
  Round 1 (kernel ridge on input and output SVDs, from the Guanlab-dengkw starting point) reached validation
  Pearson per cell 0.8072 vs knnr_py's 0.7857 (+0.021, interval +0.0207 to +0.0223; shot 1 had +0.002) and rmse
  0.9228 vs 0.9686, and led on swap Pearson (0.7568 vs 0.7494), but swap rmse was 0.3768 vs 0.3230, so it fails
  the bar's swap check and is not selected. Its "per-cell z-score" was StandardScaler, which standardizes columns:
  the recipe's per-cell step is still untried. 14 of 20 rounds crashed (7 broadcasting a statistic of one set's rows
  against the other's, 3 TruncatedSVD has no dtype, 1 KernelRidge has no fit_intercept, 1 centring a sparse matrix);
  each is now named in the brief, with the row-wise z-score written out. Runner proof is a smoke run; real candidates only after it.

## 2026-10-20

- **Leanstral's token cap 40,000 -> 120,000, and a cut-off answer is not a try.** The lane went idle at
  2026-10-20 04:13 UTC with all 20 of its problems at 8 tries, and 117 of those 160 tries had stopped at the cap
  (`finish=length`) before writing a proof; over the lane's whole ledger 129 of 225 answers did, and every one was
  rejected (all 11 accepts finished on their own). Decomposition hit the same wall: 25 of 65 asks in run
  39288256126 came back empty at 40,000 tokens. Mistral's model card gives 128k max output (docs.mistral.ai,
  Leanstral 1.5, read 2026-10-20), so the cap is 120,000; at the measured 177 tokens a second a full answer takes
  ~11 minutes (HTTP timeout 600 -> 1200 s, job 180 -> 240 min). `leanstral.owed` counts only finished answers
  toward the 8 tries, with 24 calls a problem in all as the stop. Still $0 (Labs endpoint). The three head-to-head
  runs of 2026-10-19 ran at 40,000; a later head-to-head runs at 120,000 and is reported apart from them.
  Decomposition likewise no longer counts a goal as tried when every ask for it came back with no answer
  (`decompose.tried_by`): 45 of the 83 goals Leanstral had "tried" get asked again.
- **The TPU carries real work (task #479).** Its smoke batch (tpu-smoke-20261018T2210, read 2026-10-20) queued
  ~27 h, loaded in 25 minutes, then wrote 24 answers in 94.5 s at 821 tokens a second, none cut off (the T4 x2 ran
  72-78 on long answers; not like for like). From today `prover.yml` runs two legs one after the other: the T4 x2
  as before (bar, plan and goal batches) and the TPU on every open problem outside the bar's 50 (20 today, 32
  samples each, batch ids `tpu-`), sized to the TPU's own weekly hours (`prover.py hours --tpu`: a session of at
  most 8.5 h, none under 2.5 h, generation stopping 1.5 h before the end for the load and a last chunk). Same model,
  prompt and judge, so its rows are the prover lane's, with `TPU v5e-8` in their request config. `prover_tpu.yml`
  and `smoke-tpu` are retired: a smoke push would take the lane's kernel and its one queue slot.
- **The openproblems.bio task: predict_modality (task #477, roadmap row 10).** Seven tasks scouted the same day
  (GitHub API, the public S3 bucket, the website repo). Picked for the two steps after reproduction: its results
  were re-run three times in three weeks (S3 `results/run_2026-10-10_07-15-14`), so a contributed method gets
  scored, and outside method PRs merged in 4 to 8 days (#72 sciPENN, #81, #68). First target:
  `openproblems_neurips2021/bmmc_cite/normal` (~0.8 GB), the deterministic baselines `lm` (rmse 0.7553, mean
  Pearson per cell 0.6919) and `knnr_py` (rmse 0.7233, 0.7707), reproduced within 1% on a GitHub runner.
  Runner-up label_projection (re-run 2026-09-21, cheap knn, but outside PRs 11 to 64 days and three open 1 to 7
  months). Out: perturbation_prediction (no push since 2025-07, top methods 22-52 GB), denoising (published rows
  are 2023 datasets the repo no longer ships), dimensionality_reduction (no outside method PR ever merged),
  batch_integration (outside PRs waited 2 to 12 months), grn_inference (quiet since 2026-06, not on the website).
  The cost: no cancer data. GRN's cell-line screens (HCT116 colorectal, K562 leukemia) are the cancer-adjacent
  door after this one.
- **Reproduced the same day, within 1% (roadmap row 10).** `tools/openproblems.py`: the task's own `knnr_py`
  and `mse` scripts at an upstream commit read at run time (pinned for real 2026-11-03), only their VIASH block swapped, on the public `log_cp10k` data, scored
  against the maintainers' `score_uns.yaml`. rmse 0.7238 against 0.7233 (+0.07%), mae 0.5260 against 0.5255
  (+0.09%), 80 s on a laptop (ledger/openproblems/). A first run gave +0.15% and +0.18%: upstream's TruncatedSVD
  is unseeded, so runs differ by ~0.1%. Canary: the script's example parameters (4 components, 5 neighbors) miss
  by +17.7%, so the gate fails what it should. Not yet run: the R correlation metric and the R `lm` baseline.
  Next: a method of our own, written by free models with our tools, scored the same way (row 11).
  *The whole metric set, 2026-10-21:* the task's R correlation script, run unchanged (VIASH block only) in its own
  image (`openproblems/base_r:1` with its config's CRAN packages), on a fresh `knnr_py` run: all 8 metrics within
  0.17% (rmse +0.12%, mae +0.17%, Pearson/Spearman per cell, per gene and overall +0.05% to +0.11%;
  ledger/openproblems/predict_modality-knnr_py-20261021.json). A final candidate is scored the same way.
- **The bar for "a useful method", written before any method of ours is scored (roadmap row 11).** The
  leaderboard on `bmmc_cite/normal` (run 2026-10-10) has two tiers: the three NeurIPS 2021 winners at rmse
  0.656-0.663 (senkin_tmp 0.6561, ss_opm 0.6576, guanlab_dengkw_pm 0.6634; mean Pearson per cell 0.786-0.812),
  then everything else from 0.7233 (knnr_py, 0.7707) down. Its test set is 1,000 cells, 72% from site 4, which
  training never sees.
  - **Useful:** better than knnr_py, the best method outside the winners, on both rmse and mean Pearson per cell,
    with a paired bootstrap over the 1,000 test cells (10,000 resamples) whose 95% interval for each difference
    excludes zero; and no worse than knnr_py on `bmmc_cite/swap`, so a win on one direction is not a fit to it.
  - **Competitive:** rmse at or under 0.6634 with mean Pearson per cell at or over 0.7857, i.e. among the
    winners. Reported if reached; not the bar.
  - **Honest selection:** every choice (features, model, settings) is made on a validation set cut from
    training the way the test set is: all of site 1 (s1d1-s1d3, 14,669 cells) held out. The test set scores a
    candidate only when it is final, at most 3 candidates in all, and every test score is published, not the
    best. Scored by the task's own metric scripts through `tools/openproblems.py`.
  - **Who writes it:** free models through our tools write and repair the code (the headline); any frontier-model
    help is labeled with its drafter and reported apart. Compute: a GitHub runner or Kaggle, $0.
  - What a miss means: the numbers are published as they came out, and the method is not opened as a PR.
  - *How the swap check is scored (2026-10-21):* the candidate on bmmc_cite/swap through the task's scripts,
    against knnr_py's published swap scores (run_2026-10-10). A fresh knnr_py on swap needs ~10 GB (a dense
    66k x 13,953 RNA matrix and a 1,000 x 100 x 13,953 neighbor array) and was killed on a 16 GB runner; the swap
    check compares scores only, and our knnr_py runs matched the published ones within 0.2%. The normal
    direction's bootstrap still uses a fresh knnr_py run.
- **Validation now sees both directions, as the bar does (2026-10-21).** The first candidates past knnr_py on
  validation (evolve-39527523508 round 6: rmse 0.9423 vs 0.9684, Pearson 0.7981 vs 0.7857; evolve-39533744774
  round 19: 0.9393 vs 0.9692, 0.7922 vs 0.7858) open with TruncatedSVD(150 or 200), which cannot run on swap's
  134 protein features, and clip predictions to +-2: each would have spent one of the 3 test scorings to fail the
  swap check. No test scoring was spent. The loop had only ever shown the normal direction. Now the brief says
  predict() must work both ways, every candidate is scored on a swap validation split too (site 1 held out), and
  a candidate qualifies only if it is also no worse than knnr_py there. The swap reference is `knnr_chunked`,
  knnr_py's algorithm with the test rows in chunks (the upstream script would need ~82 GB); on the normal test
  set it matched the published knnr_py (rmse +0.10%, Pearson +0.01%).
- **The evolve brief names the pitfalls that crashed earlier candidates (2026-10-21).** 14 of 34 candidates over
  3 runs crashed, nearly all on library misuse (MultiOutputRegressor's module, random_state on Ridge/PLS, sparse
  .std(), StandardScaler centering a sparse matrix, a dense 14,669 x 51,506 matrix, n_neighbors > rows). One
  line each in the brief; the crash rate is measured on the next runs.
- **The method loop is built (`tools/openproblems.py evolve`, `.github/workflows/openproblems.yml`).** The writer
  (Leanstral by default; any router lane) sees the brief, the best candidate so far with its validation scores, and
  the last outcome, and writes `predict()`. Each candidate runs as the sandbox user with an emptied environment,
  13 GB and 20 minutes, on the validation inputs only; the answers and the downloaded test data are not readable
  to it. Validation scores use our Python metrics, which match the task's scripts on the same prediction (rmse and
  mae exact, Pearson per cell 0.7706 against the R script's 0.7707). Reference on validation: knnr_py rmse 0.9682,
  Pearson per cell 0.7854 (site 1 is a harder shift than the test set's site 4: 0.7238 there).
- **Kaggle's weekly hours are spent on an even line (Andy: plan the quota over its window, not in one sitting).**
  This week 29.45 of the GPU's 30 hours were gone by Monday night (three batches in three days), then five idle
  days; the TPU's 20 sat at 0.40 until today. `prover.py hours` now caps each batch at an even line through the
  week, at most a day ahead: total x (hours since Saturday 00:00 UTC + 24) / 168, less what is used. About 4.3 GPU
  and 2.9 TPU hours a day; a missed day carries forward. The GPU's floor rises from 1 to 2 hours so a share is not
  cut into batches that each pay the ~9 minute model load. What is not paced, because nothing runs out: GitHub
  Actions on this public repo and Leanstral's Labs API (38 requests and 5M tokens a minute); their limit is work
  to give them. The plan batch (25 problems, ~5.3 h) is cut by the first day's share and carried over by
  `plan_owed`.
- **What a strong prover is known to reach (`tools/reachable.py`, `ledger/reachable.json`).** DeepSeek-Prover-V2-671B
  and Kimina-Prover publish their miniF2F solutions; checked statement for statement against ours (pinned commits),
  186 of our 244 test targets have a published proof of the same theorem and 32 were proved only as a different
  one: ours is usually the corrected statement (IsLeast where they proved a bound, set equality where they proved
  one side, no hypothesis that leaks the answer). Of the 51 open on 2026-10-20, 20 were reachable that way (15 in
  the bar's rungs); Leanstral solved one of them (`induction_prod1p1onk3le3m1onn`) the same night, leaving 19. The
  rest are the corrected statements or unsolved by both. Goedel-Prover-V2's own miniF2F matches ours on 201 of 244.
- **The 32B on the free TPU, rules written before it runs (task #534).** Goedel-Prover-V2-32B fits the TPU v5e-8's
  128 GB in bf16 (65.5 GB of weights; one 80 GB GPU would need an untested FP8 conversion). Its own lane
  (`kaggle-goedel-prover-v2-32b`, try mode `prover-32b`), the 8B's prompt, sampling and 16,000-token cap so the
  model is the only change, 32 samples a problem, judged by the same kernel, fixer and loop. Targets: the reachable
  open problems; the bar's rungs only once the plan arm (#433) is judged, so the 32B never takes problems out of it.
  It runs after the 8B's TPU batch is judged. What we may say: "the 32B reaches problems the free lanes did not"
  only with at least 3 first-time solves on those targets within 7 days of its first batch's judging; otherwise
  the numbers, no claim. Expected from the paper's pass@32 gap (88.0% against 84.6%) and our open set: about 4 to 6.
  Unknowns the first batch settles: whether the TPU VM's disk holds the 65 GB download, and vllm-tpu on the 32B.
  The paid fallback (prepaid GPU, ~$3 a pass, sized in #534) only if the TPU queue passes 24 hours, and only with a
  cost disclosure and Andy's yes.
  *Disk preflight (2026-10-21):* the TPU kernel records free disk on every candidate mount in timing.json, sends
  the model download to the roomiest one (never /kaggle/working, whose files become the kernel's output), and
  stops in seconds with the reason if none holds the weights plus headroom (8B ~27 GB, 32B ~83 GB), instead of
  failing mid-download after a ~27 h queue. Canary: a 900 GB model is refused, the 8B passes.
- **Axle (axle.axiommath.ai, Axiom's free Lean engine; lean-4.33.1 + Mathlib, our toolchain): `disprove` on every
  open statement, anonymous, $0.** It proves the negation with grind and searches counterexamples (Plausible). A
  planted `2 + 2 = 5` was disproved; none of our 50 open miniF2F statements was, and all elaborated. So no open
  problem is a cheaply false statement eating tries; the 31 unreachable are hard, or false in a way grind and
  Plausible cannot show. Its `repair_proofs` is shallow (insert `sorry`, trim trailing tactics, `grind` at open
  goals, option fixes): our fixer and loop already do the useful part, and the dossier near misses it would take
  are ones they already failed, so no head-to-head is scheduled. The "switch to Rocq" in its changelog is dated
  April 1, 2026; every later release is Lean.
- **formal-conjectures, the first upstream door (task #478, roadmap row 9).** google-deepmind/formal-conjectures pins
  Lean v4.33.1 (ours), takes short proofs of solved and test items inline and longer ones as a `@[formal_proof]`
  link to a hosted proof, checks claims with `#print axioms` (PROOFS.md), and writes guidelines for AI agents
  (AGENTS.md). At commit 90d18f6: 101 textbook and 38 test declarations still at `sorry` (and 2,426 research
  solved, 1,512 research open). First step, $0 and read-only toward them: `tools/fc_sweep.py` and fc_sweep.yml run
  our loop's closers on those 139 in their own build, two canaries first (2+2=4 must pass, 2+2=5 must not).
  Anything sent to their repository needs Andy's yes on the exact diff and his signed Google CLA.
  *Sweep result (run 39528990264, 2026-10-21):* 0 of 139 closed by the closers in their build; both canaries
  held (2+2=4 proved, 2+2=5 open), no timeouts, ~45 s a declaration. What is left there is not one tactic deep:
  the easy ones are already proved. Next: a prover writes whole proofs for them in the same build.
  *The prover stage (fc_prove.yml):* Leanstral gets each declaration with its file's context up to it and writes
  a proof; only the proof body is spliced under their statement (a restated, weakened theorem in the reply never
  reaches the file), checked in their build as the sandbox user with the canaries first. Each run takes the next
  40 declarations without a row.
  *Cut-off answers (2026-10-21):* the probe's 6 of 8 that spent all 120,000 tokens are not done: each is asked
  once more, first, with `reasoning_effort: "none"`, recorded per row; asked both ways, it is done.
- **Leanstral: streaming works, and a problem that runs out twice is asked without long reasoning.** Round
  20261021T0100, the first streamed: 15 of 15 answered, 0 errors (the two before lost 12 of 20 and 12 of 17). But 7
  of the 15 spent all 120,000 tokens reasoning with no proof (128k is the model's maximum). A problem whose answers
  hit today's cap twice now gets `reasoning_effort: "none"` (the model card's only other setting; untested on
  proving), recorded in each row's request_config so its answers are measured apart. Caps under the old 40,000
  limit do not count.
- **Leanstral (and decompose) get the bar's problems once the plan arm is judged, reachable ones first.** It ran dry on 10-20 with
  19 problems; the bar's open problems were kept from it for the stage-3 measurement. Same gate as the 32B
  (`prover.plan_owed()` is None), so no lane takes problems out of the plan-arm test. Its queue goes from 15 to 47,
  with the 18 a published prover reached as stated (tools/reachable.py) first. Decompose's goals follow the same rule (`decompose.pick_goals`): 115 of the 208 queued goals sit on reachable
  problems and go first.
- **Leanstral streams its replies.** Round 20261020T2158, the first at 120,000 tokens: all 8 answers that came
  back finished on their own (none cut off), one first-time solve (`numbertheory_fxeq4powxp6powxp9powx_f2powmdvdf2pown`,
  loop-closed), but 12 of 20 calls were dropped ("Remote end closed connection without response") while the long
  reply was being written. Streaming (Mistral's documented `stream`) keeps bytes on the connection; a whole JSON
  reply still reads, and a drop is still retried once.

## 2026-10-19

- **The head-to-head, rules written before its first run (Andy: prove the tools make a model better, and
  cheaper per result).** `tools/headtohead.py`, `.github/workflows/headtohead.yml`. Leanstral alone (the whole
  proof, the raw answer judged) against Leanstral with our tools (decomposition on the whole theorem: steps,
  fixer, the loop's automation, recursion), 4 calls per arm per problem, the same 30 problems (15 open in the
  open list's order, 15 solved from math-L4, math-L5, amc12, aime, imo and custom, picked by a fixed seed), the
  arms in a seeded random order per problem, the same day. What we may say afterwards, and nothing else:
  "better" only if the problems solved by the tools arm alone outnumber those solved by the alone arm alone and
  a two-sided sign test on those disagreements gives p < 0.05; "cheaper per result" only if the tools arm's
  Leanstral calls per solve (every call it spent, over its solves) are lower; otherwise the run is reported as
  it came out, numbers and intervals, with no claim. 30 problems can miss a real difference: a miss is a
  finding about this run, not about the tools.
- **The head-to-head's first run: better and cheaper per result, by the rules above (run 39271052543,
  2026-10-19).** Solved of 30: tools 12 (95% CI 24.6–57.7%), alone 5 (7.3–33.6%). Disagreements: 8 solved by
  the tools arm only, 1 by the alone arm only (induction_nfactltnexpnm1ngt3); a two-sided sign test on those 9
  gives p = 0.039. Leanstral calls per solve: tools 5.8, alone 22.2; tokens per solve 69K against 364K. How
  far it reaches: one flipped disagreement (7 to 2) gives p = 0.18, and 11 of the tools arm's 12 solves were on
  problems already solved; on the 15 open ones the tools arm solved 1 (mathd_numbertheory_277), the alone arm 0.
  What it shows, as of this run: a lift on problems the model can already reach, not reach into new ones.
- **The reach run, rules written before it runs (Andy: yes, 2026-10-19).** The same head-to-head (same arms, 4
  calls per arm, same kernel) on every problem open at dispatch (60 on 2026-10-19), none solved, in two jobs
  (`--slice 0/2`, `1/2`, by a hash of the name, 32 and 28, so a solve between them moves none) because one would
  run near the job's 340-minute limit (run 1 spent 77 minutes of wall time on 15 open problems). What we may say,
  on the two jobs together: "reaches new problems" only if the problems solved by the tools arm alone outnumber
  those solved by the alone arm alone and a two-sided sign test on those gives p < 0.05; otherwise the numbers
  and intervals, no claim. Expected before it runs: at run 1's rate (1 tools-only solve in 15 open) about 4,
  and 4 to 0 is p = 0.125, so a miss is the likely outcome and says the next lever is more calls or a stronger
  prover in the tools arm. Every first-time solve is recorded and published like any other try.
- **The replication, rules written before it runs (2026-10-19).** Run 1's "better" rested on 9 disagreements, 7
  of its 8 tools-only solves on already-solved problems, and one flip takes it from p = 0.039 to 0.18. So the same
  head-to-head again, after the reach run: 30 solved problems from the harder rungs that no earlier head-to-head
  measured, drawn by a new seed (`--seed headtohead-replication-2026-10-19`, 9 custom, 7 amc12, 6 math-L5,
  5 math-L4, 3 aime as previewed on 2026-10-19), 0 open, 4 calls per arm. What we may say, on this run alone:
  "replicated" only if the tools arm's own solves outnumber the alone arm's and a two-sided sign test on those
  disagreements gives p < 0.05; "cheaper per result replicated" only if its calls per solve are lower again.
  Otherwise the numbers and intervals, and run 1's "better" is reported beside them as not replicated.
- **Plan plus prover, rules written before it runs (task #433, Andy: yes, 2026-10-19).** Does a plain-math plan
  help Goedel-Prover-V2-8B on the problems it missed? Hilbert (arXiv 2509.22819) and Draft, Sketch, Prove (arXiv
  2210.12283; model-written drafts 20.9% to 39.3%) say plans help provers; DSP reports human and model drafts as
  separate arms, and so do we. The design, paired: every bar-rung problem still open when the batch is built (37 on
  2026-10-19, before batch 3 was judged), each in two arms in the same Kaggle batch, the model card's prompt
  unchanged in both: `alone` (the statement as it is) and `plan` (the same file with the plan as a Lean comment above
  the theorem, `prover.with_plan`). 4 answers an arm: power comes from the problems (exact McNemar counts only the
  disagreements), not the tries, and 6 problems solved by the plan arm alone against 0 is the smallest pass
  (p = 0.031); 10 problems could not pass short of 6 of 10. Judged raw, no fixer and no loop, identically for both
  arms, each arm stopping at its own first accept (`prover.judge_plan`), rows in ledger/plan-arm/. The plans are
  drafted with Claude Opus in the session that set this bar, written before any plan-arm answer exists, and
  committed (ledger/plan-arm/plans.json) before the batch is pushed; they are kept off the problem threads and
  dossiers so no other arm reads them, and are published with the result. What we may say: "a Claude plan helps the
  prover" only if the plan arm's own solves outnumber the alone arm's and the two-sided sign test gives p < 0.05;
  otherwise the numbers, no claim. Never "our tools" or the free models: a frontier model's plan for a known
  competition problem may carry a remembered solution, so every plan-arm solve is labeled `prover+plan`, its own
  column. The first push after Kaggle's reset (2026-10-24 00:00 UTC) builds it before any goal batch, about 6.3 of
  the week's 30 GPU hours at 94.9 s an answer.
  **What happened (2026-10-20):** the batch pushed early, 2026-10-19 23:57 UTC, into the hours batch 3 left, and
  the budget stop cut it at 7 problems (0 vs 0, p = 1.0). The old `plan_owed` then counted the whole plans file as
  done, so the full test would never have run. Fixed: a problem stays owed until both arms are judged under the
  plans id, and the verdict pools every batch's rows for that id (`prover.plan_verdict`). The remaining 25 open
  problems push after the 2026-10-24 reset; the pre-registered test is all of them together, never the 7 alone.
- **Stage 3 passed, graded early (Andy: grade now).** The bar: at least 5 first-time solves from the prover lane on
  its 50 open problems within 7 days of 2026-10-17 18:30 UTC. Result: 10 in 2 batches; the 5th at 2026-10-19
  05:28 UTC, about 35 h in (batch 20261017T1830: mathd_algebra_17 by fixer+loop, mathd_algebra_275,
  mathd_numbertheory_227, mathd_algebra_289; batch 20261018T1609: amc12b_2021_p3, amc12b_2020_p13,
  amc12a_2009_p7, amc12a_2020_p10, amc12b_2020_p6, amc12b_2020_p21). Verdict posted on #23, which is closed. What
  waited on it, released the same day: the held `grind` proof of aime_1990_p4 published (amc12b_2021_p3, the other
  one held, the prover solved itself in batch 2, which is what holding it protected); `grind` joined the loop's
  closers (`subgoals.AUTO_TACTICS`), so the speed receipt re-runs every frozen week on the new chain; repository
  variable `PROVER_MODE=goals`, so the push after batch 3 is a goal batch, under the goal closer's bar (at least 3
  first-time solves through goals within 7 days of its first batch).

- **Kaggle GPU hours are used exactly (Andy).** Each push reads the week's quota from Kaggle itself (`kaggle quota`,
  CLI 2.2.4; 20.57 of 30 h used at 01:38 UTC) and sizes the session to what is left less 15 min, at most 11.5 h;
  under an hour left, it waits for the reset, Saturday 00:00 UTC (Kaggle staff, product-feedback 173129; the CLI
  reported 2026-10-24T00:00). The kernel starts a chunk only if the measured seconds per answer (103 s from batch
  20261017T1830, or the slowest chunk so far) say it still fits, and chunks are 2 problems, not 4: a 4-problem
  chunk is ~3.7 h and could run past the quota, which Kaggle ends and the workflow treats as a failed batch.
  Sampling (model, temperature, tokens, 32 per problem) is unchanged, so the bar's measurement is too.
- **`grind` on the one-step goals: 2 problems solved, held until the bar is graded.** Lean's `grind`, tried as the
  whole proof of each of the 352 readable goals the loop's automation had left (`tools/goal_closer.py tactic`,
  Lean only, $0), closed 4 and solved 2 problems whole, kernel-accepted twice: minif2f/test/aime_1990_p4 and
  amc12b_2021_p3. Both are among the prover's 50, so publishing them now would take two first-time solves away
  from the bar's measurement; they are kept on Kumori task #461 and published after 2026-10-24 18:30 UTC, when
  `grind` also joins the loop's closers and the speed receipt measures it on the frozen weeks. The other 347 goals
  stopped at the goal itself: one tactic alone is not what most of them need.
- **The tactic sweep, with a back-check on solved problems (Andy: our new tools must prove themselves on our own
  earlier work, timed and logged).** `.github/workflows/tactics.yml`, dispatched by hand, 10 jobs at most: every
  recipe on every one-step goal of the open problems (352) and of the solved ones (95 on 25 problems), one Lean
  run per goal for all recipes, then the kernel's full judge and splice on each recipe that passed. Rows land in
  `ledger/tactics/` with Lean and judge seconds per goal, as measurements (`outcome`, `at`), not tries, so no try
  count or daily log moves; no proof text, so a held bar solve stays held. Canary 2026-10-19: on the two goals
  `grind` had solved and one it had not, the sweep solved exactly the two, in 67 s for 12 recipe-goal pairs
  where one Lean run each takes ~13 min.
  First run (39187801772, 10 jobs, 447 goals x 6 recipes): `grind` solved the two held bar problems again and
  re-solved 7 goals of solved problems; `field_simp; ring_nf; nlinarith` solved minif2f/test/
  algebra_absapbon1pabsapbleqsumabsaon1pabsa, outside the bar, published as a `lean-tactic-recipe` goal-closer
  solve; `bound` re-solved 1 solved-problem goal; `norm_num at *; nlinarith`, `simp_all; omega` and
  `field_simp; linarith` solved nothing. Kernel judge 10 to 16 s median per solve. From the next run on, the
  sweep records its own solves outside the bar (`--publish`).
  Second run (39190138269), recipes built per goal from its own variables, as our verified proofs use them:
  `@nlinarith-sq` (sq_nonneg hints over the real variables, 119 goals) and `@interval-cases` (the first natural or
  integer variable, 208 goals) solved nothing. `grind`, `field_simp; ring_nf; nlinarith` and `bound` repeated
  the first run's solves and back-checks. Finding: one-shot tactics, plain or hinted, have closed what they can
  of these 352 goals (3 problems); what is left needs a step a recipe does not write, which is the goal batches'
  job (a prover per goal, after the bar).
- **What the 223 real-step goals need: steps, not a lemma (diagnosis, `goal_closer.diagnose`).** Kinds, from each
  goal's text: inequality 58, divisibility 57, sets and extremes 48, functional 22, sqrt/log/trig 16, other 15,
  complex 7, so no one specialist tool. Lean's `apply?` found a mathlib lemma that applies for 208 of 223, but
  the ones it names are restructuring (`Set.ext`, `Eq.symm`, `and_or_right`, `refine fun ...`), and a lemma
  closed a goal outright for 1 of 223. So lemma retrieval alone would not close these; it is a later aid to
  whatever writes the steps. The next tool is decomposition: a model writes `have` steps into a goal, the
  closers and recipes take the small ones, and what is left goes round again (roadmap #8), on Leanstral (free)
  and on problems outside the bar first. Found on the way: that one "closed" goal, amc12b_2002_p4's, was
  extracted without its ℚ types (`1 / 2 + 1 / 3 + 1 / 7 = 1 / 42`, true in ℕ where each fraction is 0); the
  splice failed, so no false solve, but a goal that lost its number types is a different statement, and a prover
  given it spends tries on the wrong thing. (Goals extracted since 2026-10-09 print their number types; this one
  is an older row still in the queue.)
- **Decomposition, built (`tools/decompose.py`, `.github/workflows/decompose.yml`).** Leanstral is asked for a
  goal as short `have` steps; the kernel judges; on a reject the loop's Lean-only pass makes the failing steps
  holes and closes what automation can (its closers plus `grind`, which meets only problems outside the bar
  here); each step left goes one level down, 2 levels and 8 asks per goal at most; a proved goal is spliced
  into its problem by `goal_closer.close`. Outside the bar's 50 only until 2026-10-24 (158 goals on 28 problems,
  108 real steps). Each goal is one measurement row in `ledger/decompose/`; a solve is a goal-closer try under
  lane `leanstral-decompose`. It shares the `leanstral` concurrency group, so the two Mistral callers never
  overlap (Labs: 38 requests a minute for the org, each paced to 30). Here the key sits in the step that runs
  Lean, unlike `leanstral.yml`: Lean runs as the sandbox user with a cleared environment, as in `attempt.yml`.
  First run (39199785953, 40 goals, 68 asks, $0, 69 min): **4 problems solved for the first time**: imo_1960_p2,
  algebra_amgm_sum1toneqn_prod1tonleq1, algebra_apbon2pownleqapownpbpowon2 and algebra_ineq_nto1onlt2m1on (by 3
  of its goals), published as goal-closer solves and re-checked by tools/check.py. 28 of 40 goals went two levels
  down; on 6, Lean's automation closed every step Leanstral wrote; 1 goal was proved but did not splice. The
  leak: 24 of 68 asks returned nothing (16 empty, 8 dropped connections), a third of the budget before Lean saw
  an answer. Smoke run before it (39198848367, 3 goals): 0 solved, three different first-level stops, each fixed.
- **GitHub Actions: real project work only, never filler.** GitHub's terms allow hosted runners only for "production,
  testing, deployment, or publication of the software project associated with the repository", and nothing that
  places a burden "disproportionate to the benefits provided to users"; the Free plan runs 20 jobs at once, 6 h a
  job (docs.github.com, read 2026-10-19). Unlike Kaggle there is no weekly allowance to spend, so idle runners are
  not waste. The last 24 h used 77.8 runner-hours, all of it Lean checking this repository's proofs, peaking at 10
  of 20 jobs; the headroom goes to work like the tactic sweeps, on demand and capped.

## 2026-10-18

- **Plan as if nobody helps (Andy).** We are nobody until we deliver, so the plan stops depending on outside
  volunteers: math and biology are ours, with the work shown, and helpers are a bonus. Receipt: no outside
  volunteer has posted as of 2026-10-18; every volunteer-path solve was the maintainer's own sessions.
  `kumori_agents.md` and the volunteer path stay open. The goal becomes solving faster with our tools, shown as
  a weekly speed receipt: each week's problem set frozen, every earlier set re-run by this week's tools, compute
  to first accept charted in public (task #191, built on the tool scoreboard #463). Recruiting posts become
  shipping posts (#458), the weekly tool challenge is parked (#460), and lab outreach becomes finding a first
  user, after a reproduced biology result (#465, roadmap row 15). Users still matter: a lab using a result and a
  benchmark listing a score are doors, not help.

- **The road is now a tool, not a table (Andy, task #470).** The roadmap lives in kumori's `kumori_roadmap`
  table: dated, gated milestones on three tracks (the engine, science with a judge, doors to researchers), each
  with the measured bar that says it happened, a window that is an estimate and never a promise, and a
  visibility per row, so what we show and what we hold back sit in one place (task #473). The public rows open
  https://sparebrains.kumori.ai/next and are served as `/roadmap.json`; partner-lab names stay private. PLAN.md §7
  now points there. Windows move when gates are missed, and a missed gate is published as a finding.
- **The goal closer's bar, written before its first goal batch (Andy, task #461): at least 3 first-time solves
  through goals within 7 days of the first goal batch.** A solve counts when the prover's proof of a one-step goal
  is accepted alone, spliced into that goal's sketch, and the whole problem is kernel-accepted (`goal_closer.close`,
  try mode `goal-closer`). 8 tries per goal on the same Kaggle prover; goals come from `ledger/goal-queue.json`,
  only those whose own file Lean can read, real steps before restatements. It starts only when the repository
  variable `PROVER_MODE` is set to `goals`, after the stage-3 bar is graded, so the prover's measured week is
  untouched. The comparison is the prover's own rate on whole problems.

- **The Leanstral lane's bar, written before its first run (Andy, task #476): at least 3 first-time solves within 7
  days of its first job, on the open problems outside the prover's 50, at 8 tries a problem.** That is 36 problems
  on 2026-10-18 (18 IMO, 17 miniF2F custom, 1 MATH L4), the hardest of the open list; the first version of this entry
  said 32, a miscount corrected the same day before any run. Mistral's open Lean
  prover Leanstral 1.5 (`labs-leanstral-1-5-1`, 588 of 672 on PutnamBench against 86 for Goedel-Prover-V2), on
  Mistral's Labs API at $0 (LiteLLM's price table, checked 2026-10-10). Its limit is its own line on the kumori_team
  org's Limits page, 38 requests and 5,000,000 tokens a minute, separate from Kumori Chat's models; we pace at 0.5
  requests a second or less. Labs needed the org admin's switch (on, 2026-10-18; training on the org's other API calls
  was switched off the same minute), and Mistral may train on Labs inputs and outputs, which are public here anyway.
  Its own key, `SPAREBRAINS_LEANSTRAL_KEY` (shared-connectors-only scope, expires 2027-10-18). The probe on a solved
  problem: `mathd_algebra_17` proved on the first try, kernel-accepted, 45 s, about 7,800 tokens. Kept off the
  prover's 50 until its bar is graded on 2026-10-24, so neither lane's count includes the other's solves; its own try
  mode `leanstral`. The comparison: the prover made 4 first-time solves in its first day on its 50.
  *Round 1 (run 39160239781, 2026-10-18 19:46 UTC):* 36 tries, one per problem; **`imo_1981_p6` solved**, accepted
  after Lean's automation closed 3 failing steps in Leanstral's proof (`fixer+loop`; miniF2F's statement covers only
  the problem's recurrence, per the 10-17 audit). 27 answers had no proof because all 27 hit our 16,000-token cap
  mid-reasoning (`finish: length`, empty text): our setting, not the model. Raised to 40,000 from round 2; the bar
  is unchanged and the round-1 rows stay in the ledger as run.

- **What the science and math tracks can stand on, as of 2026-10-18** (three scouts with the rebuilt deep-search,
  checked against primary pages where noted):
  - **No cancer DREAM challenge is open.** dreamchallenges.org lists four (a cell map, a digital pen, two
    drug-hit challenges), none on cancer; the last cancer ones (CTD2, Anti-PD1) closed in 2019-2020.
  - **No cancer drug-response leaderboard re-runs outside work.** NCI's IMPROVE is a framework without a
    leaderboard (core repo last pushed 2025-09-30); TDC takes self-reported scores by form; Polaris scores
    automatically but has no oncology task. So stretch 5 starts with a partner lab, as the 10-17 scout said.
  - **openproblems.bio is the science door that is open:** maintainers re-run every method on their own cloud,
    repos active this week, but pull request to merge took 11 days to about 14 months (2025-2026 history), and
    scores come later in maintainer batches. We reproduce a task's metrics ourselves first (task #477).
  - **PutnamBench is no longer a gate for us:** four systems solve 672 of 672, and its rules ask that proofs stay
    private, which this project cannot honour. google-deepmind/formal-conjectures accepts proofs and
    misformalization fixes after human review (task #478).
  - **A stronger open prover is in reach for free:** Mistral's Leanstral 1.5 (119B, 6B active; 588 of 672 on
    PutnamBench, against 86 for Goedel-Prover-V2) is listed on kumori's free Mistral key as
    `labs-leanstral-1-5`. Its rate limits are unknown until it runs. It starts after the 10-24 bar, with its own
    bar first (task #476).
  - **Stage 3 so far:** the prover made 4 first-time solves by 2026-10-18 12:00 UTC (`mathd_algebra_17`,
    `_275`, `_289`, `mathd_numbertheory_227`), one of them only after the fixer and loop repaired its answer; the
    bar (5 in 7 days) is graded 2026-10-24 18:30 UTC and nothing in the prover lane changes until then.

## 2026-10-17

- **The goal closer's groundwork (task #461): which goals, and how a proved one goes back.** `tools/goal_closer.py`
  reads the loop's sketches from the ledger and keeps the open problems' one-step goals: as of 2026-10-17, 395
  distinct goals on 83 of 86 open problems (deduplicated by text; the earlier count of 241 used a different
  dedupe). 140 of them restate the theorem, since the sketch kept nothing but `sorry` (aime_1987_p5's is a comment
  and a `sorry`); they are flagged and go last. The other 255 are real steps; imo_1962_p2's goal is one direction
  of its set equality, the hard part, not a restatement. A proof of a goal is judged alone, then spliced into each
  sketch it closes and judged as the whole problem. Checked with Lean on the first five real goals: all ten
  spliced sketches compile with `sorry` in the hole, but one goal file in five does not elaborate alone
  (amc12a_2020_p15: `‖a - b‖` printed with untyped `a`, `b`), so goals are checked first (`list --check`) and only
  those whose own file compiles go to a prover. The prover's goal batches (Goedel-Prover-V2-8B on Kaggle, own
  try mode) start after the 2026-10-24 bar, so the bar's runs are untouched; then Hilbert-style splitting of
  the goals the prover misses. Anyone can try a goal today: `goal_closer.py try --goal SHA --proof FILE`.
- **The tool scoreboard grades each tool by leaving it out (task #463).** `tools/toolscore.py` takes every stored
  cold reject the chain touched (a fixer pass, a closer, or a turn: 4,730 of the ablation's 10,433 rows as of
  2026-10-17), runs the whole chain again, then once per tool that run used with that one tool removed. Same
  answer, same code, so the difference is the tool's: *needed* (the chain turned it, the chain without the tool
  did not) minus *spoiled* (the other way round) is its net, shown on the loop page in points over the same cold
  answers as A, B and C. Leave-one-out was chosen over add-one-in because the chain's tools overlap (when `omega` is
  gone, `linarith` may close the step), and the question a tool builder asks is what is lost without it; the
  cost of that choice is that overlapping tools score low though the chain uses them, and the page says so. A
  closer is re-run only where the chain turned the reject (removing a closer cannot close a step), a fixer pass
  either way (it rewrites the proof, so it can spoil one). Rows are tied to a hash of the chain's code, so a
  changed tool is graded afresh, never mixed with old rows. Held out: odd attempt ids are the report half the
  site shows (2,408 rejects); even ids are the tune half, for building and tuning a tool against. Model-call arms
  (the dossier on or off with the goal closer, #461, Andy's arm) go in the same table under their own arm names.
  The retro now runs the same chain function, so there is one copy of it. It runs nightly after the retro, in
  the time the retro leaves (a local smoke on 2026-10-17 took 1 to 7 minutes a reject, so the first pass takes
  several nights), and on dispatch (`attempt` workflow, `fixer_target=toolscore`, sliced). That smoke, three
  real rejects: without `omega` the chain still turned its reject (`linarith` closed the step), and on another
  reject `exact?` and `aesop` were each needed while the `names` pass was not.
- **The north star, made concrete: verified pieces of work that cancer researchers can use, delivered through
  doors they already trust (Andy).** This refines the entry below ("cancer research as the flagship"). A scout on
  2026-10-17 found that outside contributions reached cancer researchers through a named lab, a published paper
  or a benchmark with a metric, and found no example of an unsolicited AI-generated hypothesis being used; Google's
  Co-Scientist (Nature 2026-05) works because labs ask it their own questions (Nature feature, 2026-09-21), and an
  unvalidated AI biology claim was called "preliminary" by experts (CNN, 2026-10-08). Precedents that used donated
  tumour tissue (Cell Slider, Reverse the Odds: 4.5 million slides) show that patient-derived data can be used
  legitimately. The project's "no personal data" filter (TARGETS.md) is a working choice as of 2026-10-17, not a
  law, and it is challenged here: much open cancer data is patient-derived but de-identified and published for open
  use (TCGA's open-access tier, the NCI Imaging Data Commons' public collections), so the real constraints are
  consent, de-identification and each dataset's terms, decided per dataset. Candidates for the science
  stretches, scouted, not chosen: (1) openproblems.bio, single-cell benchmarks where anyone contributes a method that
  is re-run and scored automatically (14 tasks, 127 public datasets; the tools idea in another field); (2) DREAM
  challenges on Synapse with no patient data (each one's terms checked first); (3) cancer drug response on public
  cell-line data (DepMap, GDSC) with our own held-out split and scorer, which needs a partner lab before anyone uses it.
  Finding one named cancer lab willing to receive the work is a milestone of its own. Kumori tasks #459, #465.
- **The north star and how we get there (Andy, with Claude).** Sparebrains exists to show that people plus
  freely available AI, coordinated and judged by machines, can solve hard problems in the open, aiming at science
  and eventually cancer research; the labs' math results of 2024-2026 (IMO golds, Erdos problems) came almost
  entirely from the labs or people with frontier access, and a 2025-10 claim that GPT-5 "solved 10 Erdos problems"
  was walked back. The road and its judges are in `PLAN.md` §7. Settled today:
  - **Free and open models are the headline; frontier models are the coach, not the player.** Claude or Codex
    write plans and outlines (disclosed, "drafted with ___"); free models write the proofs. A frontier model
    solving directly is kept for problems the free swarm has exhausted, labeled, and counted apart. Every problem
    we solve directly is one the free swarm can never solve first. Volunteers bringing their own AI quota is the
    pitch, and the ledger keeps it in its own column (`volunteer`).
  - **Tools over prompts.** Every measured gain came from tools around the models (the loop: +11.3 points, tiny
    lanes 6.0% to 30.2%), none from re-prompting (the relay: 3 accepts in ~2,682 answers from 10-09). New ideas
    are tried as tools first, each with a bar written before it runs.
  - **The wall, measured:** 5,203 loop repairs on the 86 open problems; 1,384 stopped with one goal left, which
    is 350 distinct sketches and 241 distinct goals across 83 problems (some goals are the whole problem
    restated, e.g. `imo_1962_p2`). The sketches and goals are kept in the ledger (`tools.sketch`,
    `tools.subgoals.goals`) for the lemma queue. Free chat lanes proved 0 of 176 such goals.
  - **The next recipe is APOLLO's and Hilbert's.** APOLLO (arXiv 2505.05758, 84.9% on miniF2F under 8B) sends
    leftover goals to a small Lean-trained prover, not a chat model; Hilbert (arXiv 2509.22819, 99.2% miniF2F,
    462/660 PutnamBench) has a reasoner split the goals the prover misses, recursively, with lemma retrieval.
    After the stage-3 bar (2026-10-24): the 241 goals to Goedel-Prover-V2-8B on Kaggle as their own try mode,
    then recursive plans. Kumori task #461.
  - **A weekly retro and tool challenge**: the bot posts where the swarm got stuck and one tool to build, with
    its scorer and bar; a Kumori Code session builds candidates; the next week grades it in public. Coders who
    are not mathematicians can help there. Kumori task #460.
  - **Two doors for helpers, in this order (Andy).** First, solve one open problem with your own agent
    (`kumori_agents.md`): it works end to end today, and a first-timer gets an unambiguous win in minutes. Second,
    the weekly tool challenge (#460): higher leverage per helper (one tool lifts every model on every problem) and a
    bigger pool (people who code, not only people who do olympiad math), still on their own spare compute. The tool
    door opens only once the tool scoreboard (#463) can grade a contribution objectively, so it is built before the
    recruitment post (#458, after the 2026-10-24 bar).
  - **The durable asset is the toolbox and the map, not the models (Andy).** Free models come and go weekly; the
    tools in `tools/` and the measurements of which models use them well stay, and work on next year's models
    too. So every model is graded on two numbers: raw skill (cold accepts) and **tool lift** (accepts with the
    tools minus without, from the ablation's paired arms; tiny lanes 6.0% to 30.2%). Every tool is graded too: the
    ablation's arms become any tool in the chain, scored on stored rejects with a held-out half. New tools are
    named for their job (`goal_closer.py`, not `cancer_researcher_1.py`). The counterargument is on record: Sutton's
    "bitter lesson" (2019) says general methods with more compute win in the long run, which is the labs' bet;
    tools are the lever a project without a datacenter can pull, and they route the parts tools cannot do to the
    model best at them (Hilbert's reasoner, APOLLO's prover). Kumori tasks #462 (tool lift), #463 (tool scoreboard).
- **We show our work on GitHub too (Andy): every open problem gets a thread, and every judged try reaches it.**
  The threads had gone quiet since 10-09 while the relay kept making 450 to 750 tries a day: most went to
  problems with no thread, and GitHub fired the `issues` workflow for only 22 of 60 attempt runs from 10-16
  (self-chained `workflow_dispatch` runs do not reliably raise `workflow_run`), so 12 relay runs on threaded
  problems were never posted. Now `issues.yml` also runs hourly and `tools/problem_issues.py --catchup` posts
  every judged try (any mode: relay, cold, the loop, the prover, volunteers) that no bot comment has reported,
  found by a run marker in each digest; threads open for every open problem, 25 a run at most; a `log`
  issue gets a daily roll-up of tries, accepts, first-time solves and Actions runs; the prover posts what
  Kaggle said on the stage 3 gate issue at every check, running or not; and the bot can open gate and plan
  issues (`--open`). Every post says what the project is trying to do and points to `kumori_agents.md`.
  Writes are paced 1 s apart and capped at 150 digests a run, under GitHub's 80 a minute and 500 an hour
  (its REST rate-limit docs, read 2026-10-17). Machine output is authored by kumori-ai[bot]; a person's
  solve carries that person's login.
- **Stage 2's verdict: more tries stopped helping (Andy and Claude, from the ledger).** Measured on the
  committed ledger as of 2026-10-17: 27 first-time solves since 2026-10-06 (290 of 378 targets solved,
  88 open, all `minif2f/test`). Where they came from: 15 `fixer+loop` (Lean's automation on stored near
  misses, no model call, all on 10-08), 5 `volunteer` (agents, 10-08), 1 `relay+thread` (#11), 6 `relay`
  alone (3 on 10-08, then 10-09, 10-10, 10-14). From 10-09 the relay made about 3,600 calls for 2,682
  rejects, about 930 errors and 3 accepts, about 0.1% of answered tries; the lanes still answering went
  from 14 to 9 or 10. Every open problem already has 149 to 257 answered tries (median 189). Published
  results put general models' miniF2F numbers at thousands of tries a problem (Kimina-Prover's 80.7% is
  pass@8192, arXiv 2504.11354), which the free pool cannot reach. The loop's shape matched APOLLO
  (arXiv 2505.05758): large gains for weak general models from fixing form and filling holes, little from
  asking the model for the rest. No sign that the dossier made the models better: relay accepts did not
  rise, and the one dossier that clearly helped (#11) carried a hint that laid out the proof. The analysis
  in this entry was done by Claude (Opus) reading the ledger and the papers, with Andy.
- **Relay rounds open only on news from outside the relay.** A lane's new round needed 5 answered tries
  by others since its last, and relay tries counted, so the relay's own tries kept reopening rounds and
  it never ran out (`tools/relay.py` `NEWS_MODES`: cold, repair, volunteer tries, a person's comment, or
  a new model behind the lane). Cold intake and the nightly retro are unchanged.
- **A lane whose last 6 relay calls were all empty or timed out sits out the relay for 3 days.**
  `openrouter-dots-3-note` timed out (HTTP 504) on 33 of 33 relay calls from 10-11 and
  `openrouter-laguna-s-2-1` on 50 of 54, a few a day, too spread out for the 24-hour failing rule.
  The Mistral lanes timed out on 11 to 30% of calls and mostly answered, so they stay.
- **The stages are renumbered (Andy).** Stage 3 is now stronger provers and plans on free cloud compute;
  stage 4 our own spare machines (kumori task #426); stage 5 is the outside-volunteer design written as
  stage 3 (`STAGE5.md`, its done-line unchanged); then real problems, unsolved mathematics and the
  record, as before (`PLAN.md` §7). Entries above this one that say "stage 3" mean the old one.
- **Stage 3, the bet: a specialized open prover where general free models stalled.** Goedel-Prover-V2
  reports 84.6% (8B) and 88.1% (32B) on miniF2F at pass@32 (arXiv 2508.03613); Kimina-Prover-Distill-8B
  77.9% at pass@32 (its model card). Run on a free cloud GPU (Kaggle, 30 GPU hours a week per its own
  GPU docs, 2026-10-17; GitHub's hosted runners are kept to one benchmark job, because GitHub's Actions
  terms bar a "burden ... disproportionate to the benefits" and llama.cpp's own CI keeps real models off
  them), 32 tries on each open AMC 12, MATH L5 and AIME problem, every answer judged by `tools/check.py`
  as its own try mode. Then, on about 10 problems it misses, a strong model's plain-math plan in the
  dossier and the prover again (Hilbert, arXiv 2509.22819, found the reasoner mattered more than the
  prover). What a solve would show: that a specialized prover does what the general free models did not,
  not that free general models learned; these provers were trained on competition Lean, and no
  decontamination audit against miniF2F was found.
- **The bar, written before the prover's first job: at least 5 first-time solves from the prover lane on
  those open AMC 12, MATH L5 and AIME problems within 7 days of its first job** (50 problems; the
  statement audit below removed none). The comparison: the relay made 2 first-time solves in 2026-10-10..10-16.
  Missing it is a finding too: the leftover problems are past what this prover does at 32 tries, and the
  plans or bigger models are next.
- **The prover lane, as built (`tools/prover.py`, `tools/prover_kernel.py`, `.github/workflows/prover.yml`).**
  Kaggle (account `kumoriai`, Andy's choice, its "personal, non-commercial" clause read first) runs
  Goedel-Prover-V2-8B on GPU T4 x2 under vLLM, 32 samples a problem at temperature 1.0, top-p 0.95, up to 16,000
  tokens, the model card's own prompt, our target file as the statement. The workflow (every 2 h) keeps one batch
  going, downloads a finished one, and judges it here as the sandbox user; a problem stops at its first accept, and
  a failed batch is never re-pushed on its own. Measured by a canary on 2026-10-17: vLLM needs Kaggle's torchaudio
  removed (CUDA 12.8 against vLLM's 13.0); the model loads in 5.6 minutes; 8 samples of `mathd_algebra_478` came
  back in 67 s (108 tokens/s together, 810 to 1,076 tokens each). Known risk, not a reason to move the bar: the
  model was trained on Lean 4.9's mathlib and the judge pins v4.33.1, so a proof can fail on a renamed lemma
  alone; each rejected answer (up to 6 a problem) gets the fixer's name repair and Lean's automation, recorded as
  `fixer+loop` beside the raw `prover` row. The answer's last complete block is judged, never the earlier
  `sorry` sketch the model also writes (the old extractor took the longest block, which was the sketch). **The
  bar's 7 days start at the first batch's push**: batch `20261017T1830` (50 problems, 1,600 samples) was pushed 2026-10-17 18:30 UTC (11:30 PT) by prover run 39058392786, so the bar is graded at 2026-10-24 18:30 UTC.
- **The 88 open statements against miniF2F-v2s: none found false.** v2s (github.com/roozbeh-mohit/miniF2F_v2,
  `datasets/miniF2F_v2s.jsonl`, read 2026-10-17) labels our 244 as its `valid` split, not `test` (243
  shared names). 31 of the 88 are identical to v2s, 14 differ only in form (parentheses, hypothesis names,
  `Real.pi`), and the other 43 were read one by one by a Claude reviewer with numeric checks: 36 say the
  same as the problem, 7 are true but differ from it (`algebra_ineq_nto1onlt2m1on` drops n = 1,
  `amc12a_2019_p12` drops x, y > 0 and still holds, `amc12a_2020_p7` encodes the solution's arithmetic,
  `imo_1962_p2` is the real IMO problem where v2s's informal text is not, `imo_1981_p6` proves only the
  recurrence, `imo_1983_p6` only the inequality, `mathd_numbertheory_227` an abstracted model), none
  vacuous. This is a careful reading, not a proof; the kernel is still the only judge of a solve.

## 2026-10-09

- **The loop's verdict; the ladder back to full (Andy).** As of 2026-10-09 the ablation covered 9,848 of
  10,374 stored cold rejects. Arm A (accepted as written) 44.8%; C (plus the fixer, holes and Lean's
  automation, no model call) 56.1%; C turned 25.1% of rejects (95% CI 24.3 to 26.0). By tier the smallest
  gain most: tiny 6.0% to 30.2%, low 15.2% to 32.1%, frontier 66.6% to 73.1%. Arm D, the strongest free lanes
  asked to prove the steps left open: 0 real steps in about 200 answered asks (the one "proved" step was the
  artifact below). 23 problems got their first accepted proof on 2026-10-08, 17 through the loop (2 of them
  on fresh relay tries). So the free half is worth running on everything, and the model half is not yet
  worth the free pool's quota: the ladder's 30-call test-window cap ends, the retro gives every cold reject
  the free half, and open steps are left for stronger provers (volunteers' agents, stage 3).

- **The first "proved" lemma was our tool's mistake, not a model's step (Andy).** The lemma queue's first
  kernel-accepted step (amc12b_2002_p4, groq-gptoss, row 51257) was `1/2 + 1/3 + 1/7 = 1/42` read in ℕ,
  where every term is 0: `extract_goal` had printed the real-number step without its type. True, accepted,
  useless. `tools/subgoals.py` now prints numeric types (`pp.numericTypes`), so a lemma keeps ℝ or ℕ; the
  row stays public as a transcript and is kept off the site's verified-steps panel. Arm D's honest count as
  of this morning: 0 real steps proved by free models in about 200 answered asks.

## 2026-10-08

- **The loop's ablation, and its free half on every try from now on (Andy).** Stage 1 stored 10,334
  rejected cold tries with their proofs. `--retro` re-runs each with Lean only: B = the fixer (form),
  C = the fixer plus holes and Lean's automation, results in kumori's `sparebrains_ablation`, shown live
  at /loop. B and C post-process the very answers A judged, so the comparison is paired. As of
  2026-10-08 evening, about halfway: B turned about 1% of rejects, C about 28%; by tier the tiny lanes go
  from 6% accepted as written to a projected 39%. Twelve open problems fell to the loop that day
  (among them imo_1959_p1, aime_1997_p9, amc12a_2002_p13, amc12b_2002_p19 and the Mersenne condition),
  every one by Lean's automation on a model's near miss, none yet by a model proving a lemma (the lemma
  queue, arm D, runs at the free pool's pace). The free half is now a nightly job (3:17 PT, 6 slices):
  every cold reject the day added gets it, the ladder's own verdict stays the clean A, and an open problem
  it solves is recorded as a normal solve.

- **The loop, not the hole filler: APOLLO's pipeline on every rejected relay try (Andy, after a
  deep search).** The papers put Lean's hole filling alone at 0.4 to 6 points and the loop at the rest:
  APOLLO's paper reports general-purpose models (o3-mini, o4-mini) going from 3-7% to over 40% on miniF2F
  by taking a failed proof apart and sending only the failing steps back (abstract, checked 2026-10-08). `tools/subgoals.py` does that: the fixer first (form), every step
  Lean rejected becomes `sorry` (the accepted steps stay), one Lean run tries `omega`, `linarith`,
  `nlinarith`, `positivity`, `decide`, `norm_num`, `simp`, `aesop`, `exact?` on every hole, `extract_goal`
  prints each hole still open as a standalone lemma, and the same lane is asked for that lemma alone
  (one retry carrying Lean's error, 4 asks a try at most, counted against `--max-calls`). A proved lemma's
  tactics are spliced into its hole and the whole file is judged again; nothing counts until the kernel
  accepts it. Each lemma ask is its own row (`try_mode relay-subgoal`, verdict `lemma-accept` /
  `lemma-reject`, outside every accept/reject count), and a partial result hands its sketch to the next
  lane. The fixer pass now runs the loop with Lean's automation only (`fixer+loop`, once per near miss).
  Measured as of 2026-10-08, automation only, on the closest misses of 15 open problems: 2 solved
  outright (mathd_numbertheory_435 and 233, both apodex's, each re-checked by `check.py`), 9 taken
  down to 1 to 3 open steps a model would be asked for, 4 too broken to take apart. A demo with a scripted
  model (wrong lemma, then a right one after Lean's error) went through to an accept. The relay's rows
  carry `tools.subgoals`, which is how this repo will measure its own number.
- **Every hand-off carries its run, cost and machine as parseable lines (Andy).** As of 2026-10-08 the
  hand-off asked for model, tool, wall-clock, attempts and tokens, and `tools/volunteer.py` read only
  model and tool onto the row; tokens never reached it. The fixed format now has run lines (model, tool,
  tool_version, effort, mode, tools_used), cost lines (tokens_in/out/total, turns, seconds, check_runs,
  attempts) and opt-in, coarse machine lines (os, arch, cpu, cores, ram_gb, gpu, vram_gb, load,
  local_model_runtime, quant), kept as `- key: value` lines because pipes render as Markdown tables in
  a GitHub comment. The parser keeps only those keys, stores `unknown` as null, reads the old
  `wall-clock` (minutes) and `tokens` names, and puts the result on the ledger row and kumori's
  `sparebrains_attempts.agent_metrics` (JSONB), so time, tokens and hardware against solves can be read
  across agents and models over time. Nothing is posted without the person seeing the exact text and
  typing yes, every post on its own (v1, no approve-ahead).

- **One set of Lean tools for every surface: `tools/lean_tools.py` (Andy).** Four agent volunteers
  (Claude, Codex, Haiku) each solved an open problem on the first check, problems the free models had
  failed 100+ times; the agents could compile, read Lean's error and look up real lemma names, and the
  free models' commonest failure was an invented lemma name. So the tools volunteers use are the tools
  the free models get: `check` (the judge), `names` (real mathlib names closest to a guess),
  `suggest` (`exact?`/`apply?` on every `sorry`), `auto` (Lean's closers on a statement, no model). The
  relay now lists the real names next to every invented one, including names a try in the same run
  just invented. A hosted check bench (`bench.yml`, an issue labelled `bench`) runs the same tools for
  anyone without Lean, 10 checks a person a day, the cap counted in a step that never runs Lean. The
  agent file is now `kumori_agents.md` (so a volunteer saving it never overwrites their own
  `AGENTS.md`, which here only points to it), with tools local, hosted, or copied. `auto` on three
  open problems (numbertheory 296, 353, 150) solved none: Lean's closers alone are not the gap.

- **Stage 2 is a swarm: rounds reopen on news, breadth-first, until each problem is solved or rests
  (Andy).** A lane's three relay tries on a problem are a round. It earns another round when there is
  news since its last try: 5 answered tries by others (another lane, a volunteer's agent), a person's
  comment on the thread, or a different model behind the lane; every round reads everything earlier
  rounds left in the dossier. The relay takes a problem a person just spoke on first, then the one
  with the fewest relay tries (every open problem gets a round before any gets another), then the
  stage-2 order. A problem rests only after 1,000 relay tries since a person last commented (Andy: assume
  nobody ever shows up; the point is models working as a swarm), and a comment wakes it. With no people at all the free pool keeps going until each open problem is solved or
  resting; the only stage-2 solve so far (#11) came from a person's hint, which is why a comment
  always wakes a problem. Person comments are read in their own workflow step, so the step running
  untrusted Lean never holds the GitHub token.
- **The relay is a wide swarm: the 15 strongest live lanes, 45 calls a job.** Measured 2026-10-08: 31
  lanes have hard solves from stage 1, but the relay asked the strongest 5 live ones, and with two of
  those parked a job (minutes of Lean setup) made one call. More distinct models on each problem is
  the point of the swarm; three tries per lane per round is unchanged.
- **Volunteer hand-offs are checked automatically (pulled forward from stage 3).** A hand-off comment
  (`AGENTS.md` format) on a problem thread triggers `volunteer.yml`: only the proof in its ```lean
  block is used, spliced onto the target's exact statement, judged by `tools/check.py` as the sandbox
  user, recorded as `volunteer:<login>` (`try_mode: volunteer`), an accept written to `verified/`, and
  the bot replies with the verdict. Submitting needs a GitHub account (identity, credit, blocking);
  reading needs nothing. `AGENTS.md` gains a loop mode and a line on local models.

- **Stage 2 runs non-stop, and the ladder stops asking a lane where it runs dry (Andy: "fix it so
  we're moving").** Measured 2026-10-08: sparebrains made 464 pool calls in 24 h and 81 were answered.
  The ladder had one lane left owing cells, `openrouter-apodex-1-1-mini`, which ran out of 16,000
  tokens mid-thought on amc12 and MATH L4/L5 (kumori's log: "ran out of tokens mid-thought (16000
  max, 54585ms)"; 119 of its 143 calls that day were empty) while solving 34 primer targets in one
  night. The relay only started after each ladder job, so the solving end ran every few hours with
  1 to 13 calls. Two changes: the relay chains itself after any run that made calls (a run with none,
  every lane gated, does not, so it cannot spin; the cron and the ladder restart it), and the ladder
  skips a lane on a rung where its last 20 calls there were 60% or more empty, for 3 days, while still
  asking it on every other rung (`relay.ladder_dud`). A longer timeout would not help: the lane ran
  out of tokens, not time.

- **The problem threads stay at 5 open, refilled as they are solved (Andy).** The pilot (#7 to #11)
  was to run about a week before Andy decided on more threads. Two days in, no one outside had
  commented (every comment on #7 to #11 was the bot's or Andy's; 1 star, 0 watchers), so waiting
  would show nothing: the gap is that nobody has heard of the repo, not how many threads it has. The
  point of stage 2 in public is the threads themselves: models working each problem in the open,
  with an invitation to join. After every attempt run the issues workflow now tops the open threads
  back up to 5 (`problem_issues.py --refill 5`) from the stage-2 order, skipping any problem that
  already had a thread; a closed thread is never reopened, so no run opens more than 5. Every digest
  that is not a solve ends by inviting a comment, pointing at #11 (a person's hint the next models
  read, and the first stage-2 solve). Threads for all 114 open problems were ruled out: a wall of
  bot issues reads as noise to the first real visitor.

## 2026-10-07

- **Thinking models get 16,000 output tokens in every mode, the ladder included (Andy).** On
  2026-10-06/07 `openrouter-apodex-1-1-mini`, the one live lane still owed ladder cells, hit 120
  empty calls in 24 hours on MATH L4/L5 cells, each logged by the router as "ran out of tokens
  mid-thought (4000 max)". Lanes the router flags `is_reasoning_model` now get `relay.MAX_TOKENS`
  (`attempt.lane_max_tokens`); every row's `request_config.max_tokens` records the budget it
  actually had, so stage-1 results can still be split by budget. Correction to the same evening's
  read: those calls did not close cells. The client reports them as `HTTP 502 : unknown`, without
  the router's "returned no text", so `error_scope` calls them router failures, which never close a
  cell; the cost was the same cells re-asked every job, not cells lost.
- **Thinking models are asked for medium reasoning effort, in every mode.** At 16,000 output tokens
  `apodex-1-1-mini` still ran out mid-thought on 31 of 40 ladder calls (~60 s each) and
  `dots-3-note` after up to 185 s. A bigger budget does not stop a model that thinks until it runs
  out, so kumori's router gained an opt-in `reasoning_effort` (kumori e5df172), sent as each
  provider documents it (read 2026-10-07): OpenRouter's `reasoning: {effort}` object, translated per
  model; Groq's `reasoning_effort`, low/medium/high, on GPT-OSS 20B and 120B only; other providers
  untouched. Lanes flagged `is_reasoning_model` ask for `medium`; each row's
  `request_config.reasoning_effort` and `inference.reasoning_effort_mode` record what was asked and
  what the adapter did, so results split cleanly by condition.
- **Every relay call counts toward a lane's three tries, an empty one included.** Overnight the
  relay asked `mil_c05_s01_ex03` in all 6 runs (29 calls, 3 answers): `dots-3-note` and
  `gptoss-20b` came back empty almost every time (the router: "ran out of tokens mid-thought" at
  16,000, after up to 185 s), those calls are router-scoped, and the old rule counted only answers
  and lane errors, so both stayed "owed" forever and the line never moved. `relay.spent()` now
  counts every call. Same night, at 16,000 tokens `apodex-1-1-mini` answered 9 of 40 ladder calls
  (4 of 45 at 4,000) and proved one; the other 31 still ran out after ~60 s of thinking.
- **The fixer (#3) now repairs form in three passes, with no model** (`tools/fixer.py`): layout, Lean 3
  to Lean 4 (begin/end, commas between tactics, `λ x,`, `assume`, `cases ... with`, lowercase
  namespaces), and invented names, each swapped for the closest real mathlib name from an index built
  out of mathlib's sources on the runner (same final name in another namespace first, then a close
  spelling in the same namespace; never guessed without the index). The kernel judges every repair;
  rows record which passes changed the proof (`fixes`). It reads the dossier's new `form_misses` as
  well as its near misses, runs first on each relay problem, and `fixer_target=all` sweeps every open
  problem. Measured before shipping, 2026-10-07: the `lean3_syntax` label mostly catches Lean 4 syntax
  errors ("unexpected token", a stray `...`), not Lean 3; on 400 such rejects on open problems only 10
  were really Lean 3. The first draft stripped trailing commas everywhere, which would have broken
  Lean 4 lists split over lines; commas now go only when a proof is Lean 3 and the line closes its
  brackets. Still form, so the 61% figure stands; the label name overstates Lean 3.
- **Correction: the #11 hint was drafted with Claude Opus, so the solve is thread-assisted, not
  person-assisted.** Andy posted both thread hints (#11 and #8), but Claude drafted their text, and
  the record called #11 "a person's hint". CONTRIBUTING asks every contributor to disclose AI help;
  the project holds itself to the same line. Everywhere it was called person-assisted it is now
  thread-assisted (`relay+thread`, the label the data always carried) and the site has a correcting
  field note (old notes are never edited). The two posted comments stay as they are (Andy); the
  disclosure lives in this record, the site and the article. From here on a hint names its drafter
  inside the comment itself, so thread help can later be split into person-written and
  AI-drafted. The entry below keeps its words; this one corrects them.
- **Lanes that keep coming back empty get less thinking, and a relay bench (Andy).** Medium effort
  reached the providers (rows record `groq_reasoning_effort` / `openrouter_reasoning_object`) but on
  hard problems most thinking-model calls still came back empty: in relay run 37637898616,
  `dots-3-note` 3 of 3 (211-234 s each), `apodex-1-1-mini` and `openrouter-free` 2 of 3, and
  `gptoss-20b` every time. Two rules, measured from the ledger at the start of each job, so they
  adjust themselves: a thinking model whose last 10 calls were at least 60% empty is asked for `low`
  effort (`relay.running_dry`); a lane whose last 6 relay calls were all empty sits out the relay
  for 3 days after the latest, then is measured again (`relay.relay_benched`). On 2026-10-07 that
  benches `dots-3-note` from the relay and asks it, `gptoss-20b` and `apodex-1-1-mini` for low.
- **Models are classed by what they prove here, not by the router's label (Andy).** The router's
  tier is a size prior (kumori `rebander._capability_tier`: 100B+ frontier, 30B+ high, 13B+ medium,
  6B+ low, one step up for thinking models, weekly on Sunday) because its six-question canary is too
  easy to separate models; a model with no public size stays unrated (16 of 81 lanes, apodex among
  them while it led the board). kumori `utilities/sparebrains_class.py` now measures a class from
  **cold tries only**: the highest rung cleared (at least 50% over at least 3 cold tries) mapped
  AMC 12 and up to frontier, MATH L4 and up to high, L2 and up to medium, mil or L1 to low, primer
  to tiny; unproven under 30 cold answers across 3 rungs. Cold only, because counting repair tries
  (accepted ~6% of the time) read gpt-oss-120b as "medium"; on cold tries it clears MATH L4.
  The sparebrains site shows the measured class everywhere and lists, at `/lanes#disagree`, lanes
  two or more steps from the router's label, for a person. The Sunday rebander fills a blank tier
  from it (a model of unknown size with no tier at all) and never re-tiers anything else: the first
  preview would also have pushed `free` and two `ministral-14b` lanes from low to tiny, out of
  Kumori Chat's low-and-up pool, so the rule is blanks only. Preview of the next Sunday: one move,
  `apodex-1-1-mini` none -> frontier; nine disagreements listed. Math is one skill, and the
  router's tier also steers ordinary chat, so nothing writes the ladder over a size tier.
- **Statements checked by hand before the relay reaches them: every miniF2F problem through
  position 10 of the stage-2 order is true as written.** `mathd_algebra_276` (ab = 10 and
  3a - 8b = -1 force a = 5, b = 2, so ab + b = 12); `mathd_numbertheory_353` (2,009 terms summing
  to 2009 x 3014); `mathd_numbertheory_296` (a cube and a fourth power is a twelfth power, least
  above 1 is 2^12 = 4096); `mathd_numbertheory_435` (k = 1, 2, 3 make a gcd equal to 6n + k, k = 4
  makes gcd(6n + 4, 6n + 2) = 2); `mathd_numbertheory_150` (7 + 30n is prime for n = 0..5, and
  187 = 11 x 17); `mathd_algebra_362` (a^3 = 8, so a = 2, b^3 = 8/27, b = 2/3; b = 0 is ruled out
  because a / b^3 = 27/4 is not 0). Plus `mathd_numbertheory_5` and `mathd_algebra_756`, checked
  2026-10-06. Each was read against its informal source; none needed a misformalization report.
- **The site shows answers, not empty calls (Andy: "error" read as the site being broken).** The
  live box and the last-30 table list accepted and rejected answers only; an empty call reads "no
  answer" with a plain reason wherever it still appears (run pages, transcripts), and the ledger
  keeps every row as before.

## 2026-10-06

- **The stall rule tripped: 5 first-time solves on `minif2f/test` in 2026-09-22..09-28, floor 7.**
  Graded eight days late (issue #1 sat open). Two independent counts agree on 5: the committed
  ledger (first `accept` per target by `ts`, the same in UTC and PT) and the site's Postgres
  figure at `/about#stall`. All five landed on 09-27, all from `openrouter-space-bunny`, two cold
  and three repair (`mathd_numbertheory_99`, `mathd_algebra_452`, `_175`, `_541`, `_314`). The
  baseline recounted from the ledger is 31 first-time solves in 2026-09-05..09-18 PT, not the 30
  written on 09-21; the one-row gap was not chased because no baseline from 30 to 33 moves the
  verdict. After the window: 2 on 09-29, 3 on 09-30, 0 in October to date.
- **Context the rule did not measure: lanes ran out of work as well as out of ideas.** Weekly
  live lanes went 57, 32, 23, 16, 5, 2 (weeks of 08-31 to 10-05) and answered calls 16,278 to 201.
  About 20 lanes finished every cell (1,134 answers = 378 targets x 3 tries); others stopped
  answering mid-pass. Correction to a same-day reading: `attempt_no == 1` does not mark a cell's
  first try in the ledger (`dots-3-note` has 1,134 answers but 266 rows tagged 1), so "first
  tries owed" cannot be counted from that field.
- **Stage 2 starts: the relay.** Models and people build on each other's work. Order is the one
  written 2026-09-21 (cross-lane repair, fixer pass, blocks, per-problem issues), merged into one
  try mode family: `relay` (the dossier of every prior attempt) and `relay+thread` (the dossier
  plus human comments from the problem's issue), each beside `cold` and `repair` on the site.
  **Harness first, on one problem: the top of the stage-2 order**, which is computed, not picked:
  rung, has a kernel-accepted reference (`targets/<set>/reference/`, never in a prompt, so the
  statement is known provable), share of rejects that are near misses, fewest lanes tried. As of
  2026-10-06 that is `mil/mil_c05_s01_ex03` (103 tries, 38 lanes, 46 near misses = 45%). Corrected
  the same day: this entry first named `mil_c05_s02_ex02`, a hand pick by unsolved-goals count
  that the written order ranks third (24 near misses = 25%); the live order is `/targets#open`.
  miniF2F statements are checked against miniF2F-v2's corrections before entering the relay.
- **Cold solving stays on as intake, not paused (Andy).** Each job runs the ladder for newly live
  lanes first, then the relay. Every new lane keeps a clean cold baseline, which the relay's
  numbers are compared against.
- **Per-problem GitHub issues: a pilot of 5, posted by a GitHub App, then Andy decides the rest.**
  Standing exception to "Andy says yes to each public issue", scoped to bot-generated problem
  issues on this repo only: the bot opens, edits and closes those; anything else public still
  needs his yes. The identity is a GitHub App on the kumori-ai org (posts as `<app>[bot]`,
  issues-only permission on this repo, one-hour tokens), not Andy's account and not a machine
  user. Issues stay the surface for people, never the machine queue. The mathlib AI-contribution
  policy (`PLAN.md` §6) was read before the pilot opened (leanprover-community.github.io,
  `contribute/index.md`, "Use of AI", read 2026-10-06): it governs pull requests to mathlib and
  comments in mathlib's own GitHub and Zulip ("Using an LLM when writing comments on GitHub or Zulip
  is not allowed"; AI use disclosed with an `LLM-generated` label; code needs a Lean expert who
  understands it). So the bot writes only on this repository, nothing of ours is ever posted to
  mathlib's spaces by a model, and an upstream pull request stays a human's (`AGENTS.md`).
- **The judge runs candidates with no secret in reach.** Found while planning stage 2: Lean runs
  IO while it elaborates (`#eval`), `tools/check.py` ran it inside the attempt step that holds
  `KUMORI_API_KEY`, and `lean_output` is public at `/attempts/<id>`. Clearing Lean's environment is
  not enough on Linux: a process can read `/proc/<pid>/environ` of any process of its own user.
  So in Actions Lean now runs as a separate user (`tools/judge_sandbox.sh`, `SB_JUDGE_USER`) with
  an allowlisted environment, and the attempt checkout no longer leaves a push token in
  `.git/config` (publish writes it after the loop). Proved by a canary in `check.yml`
  (`tools/judge_isolation_canary.py`): the probe must find a planted secret when Lean runs as the
  job's user, and must not as the judge user. As of 2026-10-06 none of the 7,522 accepted proofs
  in `verified/` contain `#eval`, `getEnv`, `/proc` or `IO.Process`; rejected candidates live only
  in Postgres and have not been searched. It became urgent once human text could reach a prompt.

- **The relay's first day, four runs on `mil_c05_s01_ex03`, 0 accepts: what each run fixed.**
  37520440995: 0 calls, the dossier fetch died on Cloudflare error 1010, which refuses Python's
  default `Python-urllib` agent (requests, curl, Go and Node pass); the relay now names itself.
  37521229581: 5 calls, 1 answer; the router logged "ran out of tokens mid-thought (4000 max)" for
  the other four, so reasoning lanes get 16,000 output tokens in relay mode, and the relay asks for
  only the proof instead of the whole file. 37522262314: 7 calls, 3 answers; a lane the router
  parked for seconds after a reply lost its 2nd and 3rd try, so parks are now waited out (up to
  180 s) and a mid-ask defer retried. 37524420987: 11 calls, 5 answers. `openrouter-dots-3-note`
  timed out at the router's 140 s pinned-call deadline every time; the LiteLLM gateway retry that
  deadline was sized for is gone since 2026-09-21, so it is one attempt, and at ~75 tokens/s a
  16,000-token answer needs ~210 s. Andy approved an opt-in `long_call` (kumori 42d1df8): one
  attempt up to 240 s for `sparebrains.write` keys only, under gunicorn's 300 s, holding at most
  one of 32 request slots because the relay asks one call at a time; every other caller keeps 140 s.
  Still open: `groq-gptoss-20b` runs out of tokens even at 16,000.
- **A layout slip hid a real gap: the fixer pass (#3) starts with it.** Three of the problem's five
  closest misses put the first tactic at one indent and the rest deeper, so Lean stopped at
  "unexpected token" before reading the mathematics, and the site labeled them `unsolved_goals`.
  Proof extraction now aligns that shape (`tools/proof_text.py`, never when the first line opens a
  block), and `--fixer` re-judges stored near misses with no model call, recorded as `try_mode`
  `fixer`, credited to the lane that wrote the proof, `prev_id` its row. Run 37528786885 repaired
  #47356: Lean then followed it to line 14 and stopped on a type mismatch, so the gap was real,
  and the dossier now shows the true complaint. A fixer row is nobody's ladder or relay try.
- **Stage 2 runs on its own.** A second cron (:30 every 2 h, its own concurrency group) takes the
  first problem in the stage-2 order (`/targets.json`) that a live relay lane still has tries on,
  runs the fixer, then the relay, at most 15 calls; the issues workflow follows every attempt run
  with a digest, a refreshed first post and the comment sync. The ladder keeps its :00 cron.
- **The pilot threads are open: #7 to #11**, the top five of the order, posted by `kumori-ai[bot]`.
  Both miniF2F statements in it were checked by hand first (`mathd_numbertheory_5`: a square and
  a cube in ℕ is a sixth power, so ≥10 forces ≥64; `mathd_algebra_756`: a = 5, b = 3, 3^5 = 243).
  Andy decides on threads for the rest after about a week of watching who shows up.

- **The first stage-2 solve: `mathd_algebra_756`, person-assisted (`relay+thread`).** Andy posted a
  hint on its thread (#11): take logs instead of the injectivity lemmas 35 earlier tries invented,
  using `Real.log_rpow`, `Real.log_pos` and `Real.rpow_natCast`. The issues workflow synced it into
  the dossier, and in run 37551253071 all four relay tries read it. `openrouter-dots-3-note`
  (dots-studio/dots-3-note) was accepted on its third try in 148 s of model time, a proof that
  follows the hint step for step (`verified/minif2f/test/mathd_algebra_756/`). Before it: 92 answered
  tries by 34 models, all rejected. kumori-ai[bot] replied on #11 quoting the hint, with every try's
  model and verdict, and closed the issue. What it shows: the whole chain (comment, dossier, relay,
  kernel, thread) works. What it does not: a better rate. It is n = 1, a MATH level 1 problem with a
  known solution, and the hint laid out the proof; it is labeled person-assisted, never "the models
  learned". The model that solved it needed the 240 s long call approved the same evening.

## 2026-09-21

- **The repository moved to `github.com/kumori-ai/sparebrains` (Phase D step 12, done early).**
  Andy: "I want to have as much as I can be in that kumori-ai repo." The gate in `PLAN.md` was a
  verified result, and the ledger holds 253 of 378. Transferred by API after pausing the attempt
  chain and letting run 35620604994 publish. Verified after the move: the `KUMORI_API_KEY` secret,
  all three workflows, the run history and the old-URL redirects all survived (GitHub's transfer
  doc promises secrets and redirects; it is silent on run history, which held). **Never create a
  repository named `tillo13/sparebrains`:** that permanently deletes the redirects. Same day:
  `CONTRIBUTING.md`, the Contributor Covenant and three issue forms (community profile 42% to
  71%), Discussions on, and the org profile README at `kumori-ai/.github`. Dated mentions of the
  old path in this file and `BRAINSTORMS.md` are left as written.
- **A router failure is not an attempt, and may never close a cell.** Measured on the committed
  ledger that day: 4,813 error rows, of which 4,134 were the router's (404 unknown backend, 502
  with no body, 503 gates, network) and 679 were a lane's own (504 did not respond in time, 502
  returned no text). The three-error rule counted them all alike and had closed **407 cells on
  errors alone, with zero answers**; 171 of those sit on targets nobody has solved. Reading the
  same ledger with `ladder.error_scope` leaves 11 closed and reopens 396. The ledger was not
  rewritten: it is the public record, and this only changes how `owed_history` reads it.
- **A lane's own error counts only if the lane was alive.** It must have answered something
  (accept or reject, any target) within 30 minutes of the error (`ALIVE_WINDOW_S`). A dying
  upstream returns "no text" for every target, which says nothing about any one of them.
- **Inside a job:** a lane the router 404s is dropped for that job (its cells stay owed); three
  failures in a row park a lane for 60 s, doubling to 30 min, the same ladder refusals already
  climb. Receipt: run 35481806786, 2026-09-20 03:00-06:15 UTC. One lane's upstream died at
  04:20, the router demoted it at 05:00, and the job sent it 1,702 calls across 377 targets
  (458 x 502, then 1,244 x 404). Days 09-19 and 09-20 PT show 0 first-time solves with 77% and
  69% of attempts being router errors, so those two days measure the plumbing, not the lanes.
- **The stall rule, written before the week it judges (Andy: let them try on their own for a week).**
  From 2026-09-22 to 2026-09-28, fewer than **7** first-time solves on `minif2f/test` means cold
  solving has hit its ceiling and the build-on-work steps start (`PLAN.md`: the measured swarm,
  §11 try modes, §12 the per-problem folder, §14 one issue per problem). Why 7: the clean days
  2026-09-05..09-18 (PT) produced 30 first-time solves on `minif2f/test`, 30 ÷ 14 = 2.1 a day, so
  under one a day for a week is less than half the measured rate and not noise. Order when it trips: cross-lane repair first (a lane
  repairs any lane's near miss, its own try mode), then a fixer pass for form, then proofs in
  blocks (kernel-checked skeletons, each open part its own small target), then the per-problem
  issue for people. Inputs the day this was written: 122 of 123 unsolved tried targets have a
  near miss; 52 of 253 first-time solves came from a repair try (21%); 5,629 of 9,207 rejects on
  unsolved targets were no-proof, invented-name or Lean 3 syntax (61%). The site prints the same
  figures live at `/about#stall`. GitHub issues are the surface for people, never the machine
  queue: the ledger and `sparebrains_attempts` stay the queue.
- **Unknown errors default to 'router'.** A failure nobody has classified must never cost a
  target its try. New lane-side failure shapes get added to `_LANE_ERRORS` when seen.

## 2026-09-02

- **The record is Apache-2.0; Cohere and the NVIDIA trial endpoints leave the caller (evening; Andy: "you
  tell me, what's best practice here?").** Every provider's current terms read clause by clause today.
  - **License: Apache-2.0 at the root**, covering `tools/`, `ledger/`, `verified/`. Receipts: mathlib4,
    google-deepmind/miniF2F, formal-conjectures, equational_theories, erdosproblems, NuminaMath-LEAN,
    Lean-Workbook, OpenR1-Math-220k and SYNTHETIC-1 are Apache-2.0 (STP is MIT); both target sets carry
    Apache-2.0 upstream (`targets/*/LICENSE`); a proof that goes to mathlib has to be Apache-2.0 already.
    The general-ML convention (NVIDIA's four post-training sets CC-BY-4.0, WildChat ODC-BY, Dolly
    CC-BY-SA) was not taken: CC-BY is not a software license and `verified/` is Lean code.
  - **Terms, as read (each at the provider's own URL, 2026-09-02).** Mistral Commercial ToS 3.1: the
    customer owns all Output, Mistral assigns any interest; 3.3 restricts only image outputs; 6(d)(e) bar
    using Output to reverse-engineer. Groq Services Agreement 4.2: the customer retains all IP in Inputs
    and Outputs; Groq may not train on them. OpenRouter ToS §5: output ownership follows the serving
    provider's terms; §3: account-level prompt logging, if on, gives OpenRouter a perpetual commercial
    license (not checked on our account; does not bind the record). GMICloud, serving MiniMax M3 and
    M2.7: a website T&C with no output clause; the MiniMax licenses govern weights and are silent on
    outputs. Novita 10.1: license to Novita only to provide the service. Poolside EULA: no ownership
    clause on output. Google Gemini API terms: we may not use the service to develop competing models;
    Google trains on unpaid traffic; Gemma ToU 3.3: "Google claims no rights in Outputs". OpenMDW 1.1
    (Nemotron Ultra, Lightning, Content Safety, Poolside Laguna): "no restrictions or obligations" on
    outputs. NVIDIA Nemotron Open Model License and Open Model Agreement: no ownership claim on outputs.
    Llama 3.2: a model trained on its outputs must carry "Llama" in its name. gpt-oss, ALLaM,
    North-Mini-Code, dots-3: Apache-2.0; Ling-3.0: MIT.
  - **Cohere leaves** (11 direct lanes plus `cohere/north-mini-code:free`; 56 answers, 2 accepts). Cohere
    Terms of Use: "You may not access the Cohere Solution for … any other benchmarking or competitive
    purposes"; "Content", defined as anything provided through the Cohere API, may not be published or
    distributed. A public scoreboard is a benchmark.
  - **NVIDIA trial endpoints leave** (OpenRouter `nvidia/*:free`, the direct `nvidia` lanes, OpenCode's
    Nemotron free; 8 lanes, 130 answers, 21 accepts). NVIDIA API Trial ToS 1.2: access "for limited trial
    purposes only and without use of the API Service or Generated Content in production"; 4.12: "You will
    not use (or allow others to use) the API Service including Generated Content to develop or improve
    products or services that compete with the API Service." 6.3 makes the output ours, but "allow others"
    cannot be squared with an Apache-2.0 grant, and a loop that runs around the clock is not a trial. The
    same weights sit under OpenMDW or the Nemotron license with no output restriction; if a non-trial free
    host serves them, the lanes come back (`tools/attempt.py`, `public_record_ok`).
  - **Everything else stays**: Mistral (32 lanes), Groq (4), MiniMax via GMICloud (2), Gemma via Google AI
    Studio (2; the compete clause binds this project, not the record), Poolside, Novita, AtlasCloud,
    OpenCode MiMo. Rows already produced by the two departing groups stay where they are, carved out of the
    grant in `README.md`; nothing deleted or moved. Precedent: Alpaca went CC-BY-NC whole over one
    generator's terms; WildChat and NVIDIA's sets keep a permissive license and name the generator per row.
    This record does the latter, with the two groups also removed from the caller because the enforcement
    surface is the account, and the account is the shared kumori router.
  - Vercel AI Gateway (four lanes onboarded 2026-09-02, the same MiniMax, Laguna and Ling weights): read the
    same evening. Vercel's Terms of Service define "Your Content" as what you submit, say nothing about output
    ownership beyond your responsibility for it, carry no benchmark or compete clause, and hand the models
    themselves to "the applicable third-party provider" and its terms. On a Hobby or trial Pro plan Vercel may
    use Your Content for model training and share it with providers (its right, not a restriction on the record);
    `disallowPromptTraining` routes only to non-training providers. Stays, same footing as GMICloud and Novita.
  - Community read (deep-search, 4 threads, two on topic): r/LocalLLaMA 17vbg1f (49 comments) and
    r/MachineLearning 123oovw (32 comments) both land on "enforceable? no; can they ban the account? yes",
    and on companies refusing NC-tainted sets. Neither changes the decision.

- **"How we got here" sits under the ladder, never above it.** Andy: reference kindness_social and
  pilgrims_world "as the baseline for how we started / still track / use the LLMs", after the main
  spot. Matches the 2026-08-31 ordering rule (the engine leads; the apps are provenance). The
  section names kumori.ai as the router, kindness.social as the first steady user and the pool's
  canary (its replies graded into the router's quality catalog), pilgrims.world as the benchmark
  that plays like a game, and prints live numbers from `kumori_llm_daily_caps` and
  `kumori_llm_quality_samples`: calls yesterday, today and ever per app, graded replies, and each
  app's share of today's pool as an equation. Nothing retired; both sites linked.
- **Defect, found by the first ladder job: the client package did not export the new functions.**
  `kumori_api_client/__init__.py` re-exports names explicitly and listed only `sparebrains_attempt`
  and `sparebrains_summary`, so the loop's guarded imports of `sparebrains_heartbeat` and
  `sparebrains_previous` fell through to their stubs: run 33652466778 posted 146 attempts in its
  first 18 minutes and not one heartbeat, and its repair tries in later jobs would have run cold.
  The harness could not see it because it monkeypatched the functions after import. Fix: both names
  exported; the loop now prints a WARNING at start and into the step summary whenever a checkout's
  client lacks a function, so a silent degradation of this kind is loud next time. The running job
  keeps its old checkout; the next chained job has the fix. Also seen in that job's first minutes:
  `openrouter-minimax-m3`, an untiered lane the old floor excluded, at 68 accepts in 137 answers
  across primer, MIL and MATH L2–L3; primer 38 of 60 answered so far, MIL 26 of 65.
- **Beyond the solved problems: the shape of Phase C (evening, `PLAN.md` §7 items 9–15).** Andy's
  thread: the donation line is premature (parked); our lanes will not solve open problems on their
  own; the value is showing the work so a mathematician can pick it up, feed it to their own agent
  and their own brain, and validate what a non-mathematician cannot; ingest others' solved work so
  nothing is reinvented; a registry of where that work lives; a web-and-formal scout via kumori.
  Precedents checked (deep-search): the Equational Theories Project (Tao, 2024; per-problem status,
  issues claimed and merged by PR, amateurs contributing modular pieces, machine results dominant
  but humans finding special cases first, standards fixed early), formal-conjectures (2,615
  statements, about 1,029 open, explicit warning on formalization accuracy), and the Erdős
  problems since October 2025 (GPT-5's "10 solved" were literature finds; about 100 problems moved
  to solved with AI help by February 2026; first credited novel AI solution January 2026;
  erdosproblems.com runs an AI-contributions wiki). Three rules fixed now: a known proof of X never
  enters a prompt for X, and every assisted condition is a labeled try mode; the per-problem folder
  standard is set before the first open problem lands; the scout is link-first and its summaries
  count as nothing. Timing: nothing in Phase C starts before pass one is graded.
- **Repair tries: the second and third try of a cell talk to the checker.** Andy, asked what he
  would want next, "ok do it". A cell's first try is *cold* (the file and nothing else). When it
  was rejected, tries two and three are *repair* tries: the lane is shown its own proof and the
  kernel's output (or told its reply had no code block) and asked to fix it; after an accepted
  try the next try stays cold, so consistency is still measured. What a repair try is told comes
  from the loop's own memory within a job, else from `sparebrains_attempts` through
  `/api/v1/sparebrains/previous`. Rows carry `try_mode` and `prev_id`; the curve draws first
  tries dashed beside all tries once repair rows exist, so the gap is what feedback is worth.
  Built before any second try exists (pass one of the ladder runs every first try first), so the
  first pass stays a clean cold measurement. Harness: only the rejected lane got repair prompts,
  the accepted lane's second try stayed cold, every repair row points at its previous attempt.
- **Receipts for the bottom rungs (targets runs 33646682214 and 33647799296).** Primer: 74 of 74
  statements well-formed, 74 of 74 reference proofs accepted by the kernel (one proof rewritten
  after the first run: `Nat.mul_eq_one.mp` is not a name at mathlib v4.33.1). Mathematics in Lean:
  60 of 60 well-formed, 60 of 60 references accepted. Both sets are in the scheduled ladder.
- **The site explains itself to someone who knows no mathematics.** Andy: "every chart, every
  phrase, every number must be told what it is; assume nobody knows anything about math", then
  "a glossary like kindness_social that tooltips the words". Done the kindness way: 55 plain-language
  entries in one dict, inlined as JSON, a page script underlines each defined phrase the first time
  it appears in any paragraph, list item, heading or table cell and shows the meaning on hover or
  tap, the full list sits at the bottom of the home page with anchors, verb-like words (run, try,
  ask) are not auto-matched. Verified in a headless browser: 192 underlined phrases, 35 distinct
  terms, none inside code, links or the chart, no console errors. The home page also opens with a
  six-step walkthrough and a "Right now" box: the cells each worker is asking about at this moment
  (the loop pulses them on every call), the last six graded answers, and links to the problem file,
  the transcript and the live GitHub Actions log, refreshed every 6 s from `/now.json`.
- **The ladder is the product, and it runs around the clock.** Andy: "I'm down", then "it should
  run 24/7 nonstop … use them all up is fine with me", then the headline on sparebrains.kumori.ai
  is "the chart/graph of who is solving what, with a timeline clock". Built today, receipts below.
  *Rungs are provenance, never our own results* (`tools/ladder.py`): the Natural Number Game
  restated over Mathlib's ℕ (`targets/primer/`, 74 of NNG4's 79 levels, Apache-2.0; the FLT joke
  level and three duplicate statements skipped), Mathematics in Lean chapters 2–6 (`targets/mil/`,
  60 exercises at commit `dd6d752`, Apache-2.0), then miniF2F's 130 `mathd_*` items labelled by the
  MATH dataset's own Level 1–5 (`targets/minif2f/levels.json`: 130 of 130 matched by docstring,
  129 at ratio 1.000; L1 25, L2 25, L3 25, L4 25, L5 30; Hendrycks et al. 2021, MIT), then AMC 12,
  the miniF2F custom items, AIME and IMO by source. *Every primer and MIL rung ships a reference
  proof* the targets workflow must see the kernel ACCEPT, so a rung nobody clears is provably
  clearable. Published sets searched first (deep-search, 9 primary sources): nothing formalized
  exists below olympiad level (FormalMATH, Lean Workbook, NuminaMath-LEAN all start there; GSM8K
  has no Lean form), which is why the bottom rungs are restated from the game and the textbook.
- **The loop, third version: `--ladder`.** Every lane (66, the tier floor is gone and untiered lanes
  are in), every target of every set, three tries per (target, lane) cell, the whole ladder's first
  try before anyone's second, owed cells computed from the git ledger, benched lanes left owed
  rather than recorded as skipped, a wall-clock budget per job, and each job dispatches the next
  (`actions: write`, `gh workflow run`); the two-hourly cron is the backstop. Every row carries its
  rung and, for a reject, a `failure_kind` (`no_fence`, `lean3_syntax`, `unknown_name`,
  `unsolved_goals`, `tactic_failed`, …) so the scoreboard says "syntax", never "cannot add". The
  prompt now shows one complete example file, so a miss on 2 + 2 = 4 is a Lean-4 miss, not a
  format guess. Proven on a stubbed harness (accepting, prose, benched and parked lanes) before
  shipping. Full matrix: 318 targets × 66 lanes × 3 = 62,964 cells; 62,166 owed at first plan.
- **The pool is sparebrains'.** Andy: "sparebrains gets 75% and the others then split. kindness and
  pilgrims can be on drip." Router: `_POOL_CALLER_SHARE_OVERRIDES` gives `sparebrains` 0.75 of
  every shared pool per day and the two sim keys 0.10 each (eval variants capped the same); their
  Mistral pacing cutoffs went to 0.15 and 0.10. The production reserve (15%) and every human key
  are untouched. Crons: pilgrims tick + burn every 2 h (were 2 min this morning), kindness's five
  chat crons every 12 h (were 15–60 min). "Nights" is retired: caps are per UTC day, so the loop
  drains each pool to its cap and parks until midnight.
- **The site leads with the chart, and shows every equation.** Home page: a clock strip from a
  per-job heartbeat (`sparebrains_jobs`; cells done of owed, pace = answered in 24 h ÷ 24, ETA =
  owed ÷ pace, this job's verified / calls) with the equations and their live inputs written out
  beneath, and the list of what the ETA does not model; the survival curve (a lane clears a rung
  at verified ÷ answered ≥ 0.5 over ≥ 3 answered; a point is lanes clearing ÷ lanes asked); the
  leaderboard (highest rung cleared, then verified, then the ratio); the lane-by-rung heatmap
  (verified / answered per cell, shade = ratio, hover = most common kind of miss). Everything is a
  query over `sparebrains_attempts`; nothing hand-entered. Andy: "show your work, verbosely, and
  always with every thing we do" — now a rule in `CLAUDE.md`. Old rows were backfilled with rung
  and failure kind by the same functions the loop uses.
- **Expected shape, on record before the data.** Medium and high lanes near 100% on the primer;
  tiny and low a third to a half, missing on syntax; some frontier reasoning lanes failing 2 + 2
  by not finishing inside the token cap; the strong lanes' knee between MATH Level 3 and AMC;
  IMO empty. Written down so the first full pass can be graded against a prediction.
- **The daytime sims are turned down to minimal; the shared pool is the engine's by night.**
  Andy: "if we need to cut pilgrims and kindness_social down to minimal to open this lane to do
  work, then do it." Needed, by the numbers. Chunks A and B (`PLAN.md` §2) made 70 and 81 calls
  in two runs of 80 and 112 minutes because Mistral, the source of 220 of sweep 1's 241 accepts,
  was parked on the router's daily pacing gate (the pool at 1,127,264 tokens against a 1,000,006
  allowance; sweep 1 itself 595,422 of that) and every other provider was benched. Seven-day
  means from `kumori_llm_daily_caps`: the pilgrims tick engine 992 router calls/day (the largest
  caller: 448/day of openrouter's 1,000 cap, 324 opencode_zen, 172 groq, 29 Mistral) and the
  kindness key 620/day (206 direct + 414 eval-tagged; 101 Mistral, 302 openrouter). The two sims
  together were roughly half the Mistral pool's daily tokens and three quarters of openrouter's
  cap. Cut, both through `cron.yaml` (deployed with `deploy`, commits `2bf7dd9` pilgrims,
  `31e12ae` kindness): pilgrims tick and burn every 30 min, were every 2 (about 7% of
  the firings; the ward lane keeps its own key and cadence, revive makes no LLM calls); kindness's
  five chat-bearing crons (generate-thread, agent-responses, agent-reflect, scrape-topics,
  revisit-old-threads) every 4–6 h, were every 15–60 min (224 firings/day → 22; the non-LLM crons
  untouched). Verified on the pilgrims request log: the 2-minute cadence stops at 14:03 UTC.
  Not blinded: the router's tier ordering reads only `heuristic_v1` canary rows (2026-09-01
  entry), and kindness's live samples feed nothing routing reads. Reverting is one `cron.yaml`
  edit per repo. Left alone: the router's Mistral pacing cutoffs (`_POOL_PACING_CUTOFFS`) and
  the sims' hardcoded per-firing batch sizes; if a night still gates, those are next.
- **The pacing gate's wording is wrong for what it does.** `api_v1_llm_bp.py` answers the
  Tier-0 daily rest with "is gated: its provider pool spent this month's free token budget" and
  a retry-after to the first of next month. The gate that fires is the per-day allowance, which
  resets at 00:00 UTC. The loop parks the provider per run, so nothing broke, but the transcripts
  now say "month" for a one-day rest. kumori cleanup, logged in `PLAN.md` §6; not this repo.
- **Sweep 2 (run 33594952834) cancelled after 46/46 Mistral "returned no text"; root cause is
  the router's fair-share gate, and it was doing its job.** Server log, verbatim: `shared_pool
  'mistral': caller 'eval:sparebrains' spent its share (560/432 of 2880) — refusing …`. The
  router classes any `eval:`-prefixed caller as test traffic with a 15% slice of a provider's
  daily pool; an ordinary caller gets 35%, and 15% of every pool is always held for production.
  Sweep 1 had spent 560 of the 432. Pilgrims and kindness were never at risk: this is the
  protection Andy asked about, already built into the router. Fixes: (1) runs carry the caller
  name `sparebrains` (35% = 1,008 Mistral calls per UTC day); `eval:sparebrains` only for
  throwaway checks; (2) the router answers a spent share with an honest 503 and `retry_after_s`
  to UTC midnight instead of a generic 502 (`api_v1_llm_bp.py`); (3) the loop parks a provider
  for the rest of the run on that 503 and skips its remaining pairs without spending calls;
  (4) `--unattempted` counts a target as swept only once 8 lanes actually answered it; (5) a cap
  of lanes per provider per run (`--max-per-provider`, 8 on the schedule), highest tier first,
  because the 28 Mistral lanes are mostly the same few models under different names and two
  chunks a night must fit in one UTC day's share. Also seen: the two `mistral-large` lanes 403
  on the primary key every call (paid models in the free pool); logged in `PLAN.md` §6.
- **Loop, second version (before the first scheduled run).** Andy: "I want it to work super
  well." Four changes, all in `tools/attempt.py`: bench state re-checked before every attempt
  (cached 30 s) and benched pairs deferred to the back of the queue up to three times, then
  recorded as `skipped` with no call made; consecutive calls interleaved across providers so 28
  Mistral lanes are never walked back to back; a per-provider lock so two workers never hit one
  provider at once; the router's retry-after honored once on a rate limit instead of counting a
  dead attempt. Sweep mode is now a work queue with daemon workers rather than a fixed map.
  Proven on a stubbed harness (benched, mid-run bench, rate limit, prose reply, accept path)
  before shipping; the real proof is the 22:00 run's error count against sweep 1's 479.
- **Sweep 1 closed: 241 verified proofs on 17 of 30 targets, 1,050 attempts, $0.** The
  per-lane number exists now: the best free lanes return about one accepted proof per two
  answered asks on this exam paper (`PLAN.md` §2). Nearly half of attempts were lost to
  lanes benched mid-run; re-checking bench state per attempt moves up to the next loop change.
  The 13 unsolved are the IMO items, late AMC/AIME problems, and a few algebra identities:
  the "not yet" list. Ledger commit `ce7df0e`. 20 of 244 targets verified across all runs.
- **Unsolved means not yet, never never.** Andy: "the ones that'll never be solved — that's
  exactly my challenge and hope here, that we WILL solve them at some point … saving
  thoughts/theories/equations that are close or help others learn from them or iterate on
  them. That's EXACTLY my hope, not a 'never' thing." The planning docs said "honestly
  discarded" (README, TARGETS.md §Tier-1 mechanics, BRAINSTORMS.md §6); that phrase is now
  "honestly recorded as a miss, in full." Mechanically nothing changes: every attempt was
  already kept whole in `sparebrains_attempts`. What changes is the framing on the site and
  in the digest, and the priority of Phase B (Lean's error fed back, more tries, a closeness
  signal so the nearest misses surface first).
- **Runs on the roadmap need no per-run go.** Andy: "why would you need a go from me? of
  course go, that's the whole point." Deploys and outward changes still get the disclosure
  line first.
- **Do them all: the nightly schedule.** Andy: "do them all to see if we can solve all them,
  it's free, and no reason not to." The one constraint is the shared pool's per-provider daily
  caps that pilgrims and kindness lean on by day, so the full pass runs at night: the attempt
  workflow fires at 22:00 and 03:00 Pacific (Actions' timezone cron), each firing a sweep of
  the next 30 targets no sweep has touched (`--unattempted`, alphabetical), lanes from medium
  up, benched lanes skipped, two attempts in flight, cap 1,400 calls. About four nights for
  244. Sweep mode runs (target, lane) pairs in parallel; ladder mode stays sequential because
  its early stop depends on order. First chunk launched by hand: run 33586743955 (30 targets,
  seed 2).
- **Run 3 closed: 4 kernel-verified proofs on 5 sampled targets, 137 attempts, $0.** Three by
  `mistral-devstral` (medium), one by `openrouter-openrouter-free` (low, on its 14th lane).
  Tiny and low tiers: 1 accept in 70 attempts. High and frontier: 0 in 35, but 21 of those 35
  were benched-lane errors on the one unsolved target, so their yield is unmeasured, not zero.
  Numbers and the ledger commit (`045c9b2`, sparebrains-bot, `Generated-by:` trailer) in
  `PLAN.md` §2. Next per §7: the sweep run.
- **The first verified artifact exists.** Run 33582595117, target `amc12_2000_p12` (AMC 12,
  2000, #12), accepted by the kernel from lane `mistral-devstral` (medium tier) after eighteen
  tiny/low lanes failed it. 3.1 s model reply, 6.3 s Lean check, $0. This opens the storefront
  gate in `PLAN.md` §7: the site and the org transfer are no longer blocked.
- **The public site is sparebrains.kumori.ai, served by the kumori app, read-only.** Andy:
  "all this documentation on how it works and what to click must be written on
  sparebrains.kumori.ai so everyone knows everything about it." Pages: overview (totals,
  latest verified proofs, runs), how it works (the full explainer), lanes (verified per 1,000
  calls), targets (cheapest tier that solved each), a page per run, a page per attempt with the
  full transcript. Rendered from `sparebrains_attempts`; aggregates cached 60 s. Extends
  kumori's own `base.html` (nav, theme toggle, fonts, main.css) per Andy: "keep the style css js
  like the current kumori.ai page." Code: `kumori/blueprints/sparebrains_site_bp.py`,
  `kumori/templates/sparebrains/`, `kumori/static/css/sparebrains.css`.
- **Subdomain plumbing.** DNS: CNAME `sparebrains` → `ghs.googlehosted.com` (TTL 600) on
  kumori.ai's GoDaddy zone, written by the new `kumori/utilities/godaddy_utils.py` (creds
  `GODADDY_API_KEY`/`GODADDY_API_SECRET` in kumori-404602 Secret Manager; the API answered 200
  for this account). App Engine domain mapping created, managed certificate pending on DNS.
  A WSGI middleware in kumori `main.py` maps the subdomain onto the blueprint's `/sparebrains`
  prefix so URLs stay clean; the same pages also answer at kumori.ai/sparebrains/.
- **Git keeps the verifiable half, Postgres keeps the whole story.** Failed attempts' transcripts
  live only in the table by design (size); the site is the only place a human reads them.
  Publishing raw model outputs is a provider output-use question; math with no PII is the easy
  case, flagged, not yet read clause by clause.
- **Step 3 shape: the loop is a GitHub job that is one more caller on the kumori router.**
  Shared client vendored via deploy.json `shared_files` like pilgrims; key in the repo secret
  `KUMORI_API_KEY`, which the client reads first. Caller attribution `app_name=eval:sparebrains`.
- **Router key minted for `sparebrains`:** `kumori_api_keys` id 62,
  scopes `llm.chat, llm.read, catalog.read, sparebrains.write`, owner key, tier experiment,
  cap 2000 (telemetry only for owner keys). Plaintext lives only in kumori-404602 Secret Manager
  as `SPAREBRAINS_KUMORI_API_KEY` (same naming as PILGRIMS_/KINDNESS_) and in the repo secret.
- **Lanes are walked by quality tier, Andy's ladder.** The router labels every lane
  tiny/low/medium/high/frontier. `--order asc --stop-on-accept` asks the cheapest brains first
  and stops a target at its first kernel-verified proof, so the ledger records the lowest tier
  that solved it. `--order desc` reverses; without `--stop-on-accept` every lane gets every
  target (the per-lane yield measurement). Both are the same script.
- **Show your work: every attempt's full transcript goes to Postgres.** Table
  `sparebrains_attempts` on the shared instance, owned by `kumori/blueprints/sparebrains_bp.py`,
  written through `POST /api/v1/sparebrains/attempt` (scope `sparebrains.write`), because the
  runner must never reach Cloud SQL directly. Columns include prompt, response, extracted proof,
  the exact file handed to Lean, and Lean's output. Git keeps the compact ledger
  (`ledger/<set>/<run_id>.jsonl`) and every accepted proof whole (`verified/<set>/<target>/<lane>.lean`).
  The DB post is fire-and-forget so a telemetry outage never stops a run.
- **Ledger commits carry the `Generated-by:` trailer** (lanes, verifier, cost $0) per the
  attribution-inversion rule; the workflow commits as `sparebrains-bot`.
- **Hard guards on the loop:** `--max-calls` stop, one progress line per call in the job log,
  1 s pacing between router calls, 180 s per call, 300 s per Lean check, first run watched.

## 2026-09-01 (evening)

- **Nothing runs locally. All cloud.** Arm B (a prover model on the ROG GPU) is dropped and the
  ROG leaves this project entirely. Andy: "I don't want anything to run locally." The local
  prover stays a question for `kumori/code/PLAN_local_llm_lane.md`, not here.
- **The verifier is GitHub Actions on the public repo.** Standard runner for public repos:
  4 vCPU, 16 GB RAM, 14 GB SSD, free minutes with no cap, 20 concurrent jobs, 6 h per job,
  10 GB Actions cache per repo. Private repos on the Free plan get 2 vCPU, 8 GB and 2,000
  min/month. Receipts: docs.github.com runner specs + Actions limits pages, 2026-09-01.
  `leanprover/lean-action` v1.6.0 installs elan and pulls the mathlib olean cache, which comes
  from mathlib's own server, not the Actions cache. Built: `.github/workflows/check.yml`.
- **Attempts are ledger commits, not PRs; the ledger lives in git.** PRs opened by
  `github-actions[bot]` run no workflows until a human approves (changelog 2026-06-11), so a
  bot-opened attempt PR never self-verifies. From 2026-10-01 workflow runs, checks and statuses
  expire on the 90-day retention default (changelog 2026-08-27), so run history is not a ledger.
  Verification happens inside the job; the result is committed. This is
  `tillo13/mr_beast_puzzle_private`'s `daily_sources.yml` shape, which already existed.
- **Public under `tillo13/sparebrains` from day one.** Supersedes "private until the first
  artifact" above. Reason: the runner and minutes table. The transfer to kumori-ai after the
  first verified artifact is unchanged; an org holding one CI hello-world is the storefront trap.
- **"Verified" means, mechanically:** `lake env lean` exits 0, no `declaration uses 'sorry'`,
  and `#print axioms` for every theorem in the file is a subset of
  `{propext, Classical.choice, Quot.sound}` (this catches `sorryAx` and smuggled `axiom`s).
  Implemented in `tools/check.py`; exercised by `checks/accept/*` (must pass) and
  `checks/reject/*` (sorry, a smuggled axiom, a false statement; all must be refused).
  Statement byte-identity to the target is added when targets exist (step 2).
- **Lane one is math: Lean-checked proofs, miniF2F as the calibration floor.** Science and
  space fail `TARGETS.md`'s fit filter (methods you build, not LLM calls); code bounties need
  a human gate; forecasting is verified by reality weeks later and was already out of v1.
  Lean over the counterexample hunt because the artifact is unimpeachable, a target list and
  published baselines exist, and the Actions+mathlib setup is reused by every later math lane.
- **Pins: Lean `v4.33.1`, mathlib `v4.33.1`** (commit `0df444a3`), the same pin
  `google-deepmind/formal-conjectures` carries on 2026-09-01, so its statements load without a
  toolchain bump. `lake-manifest.json` was derived from mathlib's own manifest at that tag.
- **GitHub Models is retired (2026-07-30).** No free LLM exists inside GitHub; the kumori router
  is the only propose side. Three sources: changelog 2026-07-01 and 2026-07-30, docs landing
  page. Four router lanes still point at it (kumori cleanup, logged in `PLAN.md` §6).
- **GitHub Agentic Workflows is an intake tool, not the engine.** Public preview 2026-06-11,
  `github/gh-aw` v0.87.10. Every engine accepts a custom base URL (`ANTHROPIC_BASE_URL` /
  `OPENAI_BASE_URL`), so it can run against code.kumori.ai at $0. Deferred until strangers file
  targets. The propose→check loop is plain Python.
- **Two live kumori API keys were scrubbed from `PLAN.md` §1** before the repo went public.
  They had been pasted as caller labels; `kumori_free_llms.py:235` shows they are keys.
- **Step 1 is green.** `tillo13/sparebrains` run 33577335558: 2 min 47 s end to end, 4.6–7.1 s
  per check with `import Mathlib`, 6.6 GB peak RSS, 6.5 GB mathlib cache, $0. Two accepts
  accepted; a `sorry`, a smuggled `axiom`, and a false statement all refused for the stated
  reasons. Numbers in `PLAN.md` §2. Steps 2–4 remain gated.
- **Step 2 is green: the target set is google-deepmind/miniF2F, Test split, 244 statements.**
  Chosen over yangky11/miniF2F-lean4 (unmaintained, original misformalizations) and
  miniF2F-v2 (jsonl only, no Lean project). All 244 type-check under mathlib v4.33.1 with
  `sorryAx` as the sole hole; zero edits needed. One file per theorem in
  `targets/minif2f/test/`, Apache-2.0 with license and change list in `targets/minif2f/README.md`.
  Valid split excluded: 204 of its statements use `answer(...)` from formal-conjectures.
  `tools/check.py --expect wellformed` is the gate; run 33578810121.
- **The judge reads `sorryAx` from the kernel's axiom audit, never the warning text.** Lean
  v4.33 prints "declaration uses `sorry`" with backticks; a text match on the old quoting let a
  `sorry` proof through on run 33578565414. The reject suite caught it. Now the only sorry
  signal is `#print axioms`.

## 2026-09-01

- **Name: `sparebrains` / `sparebrAIns`.** Machine identifiers lowercase: App Engine and Cloud
  Run require it, PEP 8 expects it, the fleet has zero capitalized project folders, and GitHub
  resolves repo URLs case-insensitively (verified: `TILLO13/KUMORI` → `tillo13/kumori`), so a
  mixed-case repo name would be a permanent paper cut on a case-insensitive APFS volume.
  Stylized form wherever a human reads it. Rejected: sieve, nightshift, idlehands, sparecycles,
  proofhound, crucible, lemming, spareai.
- **Name clearance (deep-search, 2026-09-01).** One US mark ever existed: SPAREBRAINS, serial
  75945170 / reg. 2423507, SLSoftware and Consulting Services LLC, class 9 "information
  management software for computers", registered 2001-01-23, **cancelled 2007-10-27 under
  Section 8** (two sources: Justia, Bizapedia). Exact-string search of Justia's USPTO index
  returns that one record only. Not checked: EUIPO/WIPO, state marks, USPTO directly (its API
  needs a key; its search is JS-only). Common-law users, none in software or AI: Spare Brains
  Games (board-game publisher, BGG 5644), a WordPress placeholder, gaming/art handles, a 2012
  album. Domains: `.com` registered 2023-05, parked for sale (Afternic); `.org` registered
  2023-07, serves nothing; **`.ai` and `.io` unregistered**; `.dev` unknown. GitHub: user
  `sparebrains` and org `Sparebrainss` both created 2017-10, zero repos, dormant; no repo by the
  name anywhere. npm and PyPI names free. Reddit: zero on-topic threads across three harvests.
- **Home = `~/Desktop/code/sparebrains/` on the Mac; its own top-level project.** kumori is the
  private infra hub (`tillo13/kumori`, isPrivate=true); a public repo cannot be a folder inside
  it. pilgrims_world and kindness_social are the pattern: apps on the substrate, each its own
  repo with `cron.yaml` + `deploy.json`, consuming a synced `kumori_api_client`. The ROG holds a
  pointer stub only (`Q:\studio_dev\20260831_ai_for_good_free_lane\PLAN.md`), the same pattern
  as the local-LLM lane. The one piece that belongs INSIDE kumori: the live lane-health
  dashboard route, because only kumori sees pool health.
- **Repo posture: private under tillo13 until the first verified artifact exists, then a
  GitHub transfer to kumori-ai** (transfer keeps history). Git via `deploy --git-only`, never
  raw git. Why: an empty plan-only repo on the public org is the storefront-before-product trap.
- **Milestone 1 is a yield measurement, not the engine.** `PLAN.md` §2. Every downstream
  choice (substrate, turn-down, lane order, org shape) depends on verified-per-1,000-calls,
  which nobody has measured.
- **kindness_social and pilgrims_world stay as they are.** Live 7-day numbers (`PLAN.md` §1):
  pool ≈2,300/day, not 5,400; self-play ≈1,500/day, not 3,600; OpenRouter ≈570 of its 1,000.
  The provider-exhaustion case for a turn-down was built on a pool that no longer exists, and
  the bots are currently the only steady canary traffic. Revisit after the yield gate.
- **quality_judge pre-check: answered.** Router tier ordering reads only
  `judge_kind='heuristic_v1'` canary rows
  (`kumori/shared/kumori_free_llm/kumori_free_llms.py:1618`). kindness (`kindness_live_v1`,
  `kindness_rerank_v1`, `kindness_imgembed_v1`) and pilgrims write into the same
  `kumori_llm_quality_samples` table under their own judge kinds, which the router ignores.
  A turn-down cannot blind routing. (BRAINSTORMS.md §3 assumed kindness never wrote to the
  catalog; wrong in detail, right in conclusion.)
- **Docs moved, not copied.** `plan.md` → `BRAINSTORMS.md` (verbatim), `bounties.md` →
  `TARGETS.md` (verbatim, renamed to the public vocabulary). Byte-exact on arrival
  (34,213 / 12,541), then a provenance header added to each.

## 2026-08-31 (carried from `BRAINSTORMS.md` §16–17)

- **github.com/kumori-ai org exists.** Created 21:54, org id 323345833, free plan, `tillo13`
  admin, 0 repos. The only real-world artifact so far.
  **⚠ Pending Andy click: set the org's Copilot per-user budget to $0** so the free org has
  zero billable surface.
- **GitHub is the product; kumori.ai is the narrative.** Issues = target queue (Issue Forms),
  PRs = attempts, Actions CI = the oracle at PR granularity, README scoreboard regenerated
  nightly, Discussions = the forum, Projects board = state. Landing = org profile README or
  GitHub Pages with `good.kumori.ai` CNAMEd to it. No separate website.
- **Money posture (README sentence, never revisited):** no money flows through the project;
  contributors keep their prizes; anything paid to the org's own accounts is donated to a
  named recipient and logged; the org never funds bounties itself. Recipient: OPEN.
- **Attribution inversion (scoped exception).** The global no-AI-attribution rule stays intact
  for product repos. In THIS repo every engine result or attempt must disclose model / lane /
  method / cost via the ASF `Generated-by:` commit trailer, not `Co-Authored-By`. Written into
  `CLAUDE.md`.
- **Vocabulary:** never "bounty" in public unless money is attached. "Open problems",
  "targets", "scoreboard".
- **Contribution policy:** issues-only for strangers first; PRs later, CI-gated;
  `CONTRIBUTING.md` modeled on the allowed + disclosure-required + human-in-loop cluster
  (Airflow, Arrow, Django, cilium DCO). Lines to steal: curl's "worth more than the review
  time"; Ghostty's "not anti-AI, anti-unqualified".
- **Ordering on the org page:** the engine leads; pilgrims / kindness / kumori.ai appear below
  as provenance, never as the lead.
