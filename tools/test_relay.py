"""Stage-2 relay contracts (no LLM calls, no network): what a relay prompt may carry, how its
rows are labeled, and that relay rows never close a ladder cell."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import relay
from attempt import owed_history, extract_proof, align_tactics
from ladder import RUNGS

TARGET = "import Mathlib\n\ntheorem t (n : ℕ) : n = n := by\n  sorry\n"


def dossier(**kw):
    d = dict(target_set="mil", target="t", solved=False, answered=94, lanes_tried=36,
             failures=[dict(kind="unknown_name", n=48, lanes=21), dict(kind="unsolved_goals", n=11, lanes=7)],
             unknown_names=[["Nat.fake", 3], ["h", 9]],
             near_misses=[dict(id=101, backend="lane-a", failure_kind="unsolved_goals", proof="  intro x", lean_output="unsolved goals"),
                          dict(id=102, backend="lane-b", failure_kind="tactic_failed", proof="  simp", lean_output="simp failed")],
             thread=[])
    d.update(kw)
    return d


class RelayPromptTests(unittest.TestCase):
    def test_a_solved_problem_is_refused(self):
        with self.assertRaises(ValueError):
            relay.relay_prompt(TARGET, dossier(solved=True, near_misses=[]))

    def test_dossier_alone_is_relay_and_points_at_the_best_near_miss(self):
        prompt, meta = relay.relay_prompt(TARGET, dossier())
        self.assertEqual(meta["try_mode"], "relay")
        self.assertEqual(meta["prev_id"], 101)
        self.assertIn("Nat.fake", prompt)
        self.assertNotIn(", h\n", prompt + "\n")                       # a local name is not a missing library name
        tried = prompt[len(relay.RELAY):]                              # the fixed preamble names tactics too
        self.assertLess(tried.index("intro x"), tried.index("simp"))
        self.assertTrue(prompt.endswith(TARGET))

    def test_the_proof_only_answer_it_asks_for_is_one_the_extractor_takes(self):
        prompt, _ = relay.relay_prompt(TARGET, dossier())
        self.assertIn("only the proof that replaces `sorry`", prompt)
        self.assertEqual(extract_proof("```lean\nintro x\nsimp\n```", "t"), "  intro x\n  simp\n")

    def test_a_comment_makes_it_relay_plus_thread(self):
        c = dict(comment_id=7, author="someone", body="try induction on n")
        prompt, meta = relay.relay_prompt(TARGET, dossier(thread=[c]))
        self.assertEqual((meta["try_mode"], meta["comment_ids"]), ("relay+thread", [7]))
        self.assertIn("try induction on n", prompt)

    def test_the_bots_own_digests_are_not_the_thread(self):
        bot = dict(comment_id=8, author="kumori-ai[bot]", author_type="Bot", body="Relay run 1: 5 calls")
        prompt, meta = relay.relay_prompt(TARGET, dossier(thread=[bot]))
        self.assertEqual(meta["try_mode"], "relay")
        self.assertNotIn("Relay run 1", prompt)

    def test_this_jobs_rejects_come_first(self):
        prompt, meta = relay.relay_prompt(TARGET, dossier(), [("lane-z", "type_mismatch", "  exact rfl_new", "mismatch")])
        self.assertLess(prompt.index("exact rfl_new"), prompt.index("intro x"))
        self.assertEqual(meta["prev_id"], 101)          # this job's own row has no site id yet

    def test_the_cap_never_cuts_the_target_file(self):
        huge = [dict(id=i, backend="b", failure_kind="unsolved_goals", proof="x" * 50_000, lean_output="y" * 50_000)
                for i in range(5)]
        prompt, _ = relay.relay_prompt(TARGET, dossier(near_misses=huge, thread=[dict(body="z" * 90_000)] * 20))
        self.assertLessEqual(len(prompt), relay.PROMPT_CAP + len(TARGET))
        self.assertTrue(prompt.endswith(TARGET))


class DossierFetchTests(unittest.TestCase):
    def test_the_fetch_names_itself(self):
        seen = {}
        class Reply:
            def __enter__(self): return self
            def __exit__(self, *a): return False
            def read(self): return b'{"target": "t"}'
        def fake_urlopen(req, timeout):
            seen["ua"] = req.get_header("User-agent")
            return Reply()
        orig = relay.urllib.request.urlopen
        relay.urllib.request.urlopen = fake_urlopen
        try:
            self.assertEqual(relay.fetch_dossier("mil", "t"), {"target": "t"})
        finally:
            relay.urllib.request.urlopen = orig
        self.assertEqual(seen["ua"], relay.USER_AGENT)       # Cloudflare 403s the default Python-urllib agent

    def _fetch_with(self, replies):
        """Run fetch_json against a scripted site: each reply is an HTTP status to raise, or bytes to return.
        Returns (result or the exception raised, the waits it slept)."""
        class Reply:
            def __init__(self, body): self.body = body
            def __enter__(self): return self
            def __exit__(self, *a): return False
            def read(self):
                if isinstance(self.body, Exception): raise self.body
                return self.body
        script, waits = list(replies), []
        def fake_urlopen(req, timeout):
            r = script.pop(0)
            if isinstance(r, int): raise relay.urllib.error.HTTPError(req.full_url, r, "scripted", {}, None)
            if isinstance(r, Exception): raise r
            if isinstance(r, tuple): return Reply(r[1])      # ("body", exception): the reply opens, its body fails
            return Reply(r)
        orig, orig_sleep = relay.urllib.request.urlopen, relay.time.sleep
        relay.urllib.request.urlopen, relay.time.sleep = fake_urlopen, waits.append
        try:
            try: return relay.fetch_json("/targets.json"), waits
            except Exception as e: return e, waits
        finally:
            relay.urllib.request.urlopen, relay.time.sleep = orig, orig_sleep

    def test_a_site_deploy_does_not_end_the_job(self):
        # 2026-10-11: three jobs of one run died on a single 503 while kumori.ai switched versions.
        got, waits = self._fetch_with([503, 502, relay.urllib.error.URLError("reset"), b'{"open": []}'])
        self.assertEqual(got, {"open": []})
        self.assertEqual(waits, list(relay.FETCH_WAITS[:3]))

    def test_a_connection_dropped_mid_body_is_tried_again(self):
        # 2026-11-17: slice 3 of retro run 44155732212 died on one ConnectionResetError raised by r.read(), after the
        # reply had opened; urlopen wraps only the errors of opening it, so the retry never saw this one.
        import http.client
        got, waits = self._fetch_with([("body", ConnectionResetError(104, "Connection reset by peer")),
                                       ("body", http.client.IncompleteRead(b"{")), b'{"open": []}'])
        self.assertEqual(got, {"open": []})
        self.assertEqual(waits, list(relay.FETCH_WAITS[:2]))

    def test_a_body_that_keeps_dropping_still_fails(self):
        got, waits = self._fetch_with([("body", ConnectionResetError(104, "reset"))] * (len(relay.FETCH_WAITS) + 1))
        self.assertIsInstance(got, ConnectionResetError)
        self.assertEqual(waits, list(relay.FETCH_WAITS))

    def test_a_site_that_stays_down_still_fails(self):
        got, waits = self._fetch_with([503] * (len(relay.FETCH_WAITS) + 1))
        self.assertIsInstance(got, relay.urllib.error.HTTPError)
        self.assertEqual(waits, list(relay.FETCH_WAITS))

    def test_a_wrong_address_fails_at_once(self):
        got, waits = self._fetch_with([404])
        self.assertEqual((got.code, waits), (404, []))


class LadderDudTests(unittest.TestCase):
    """A lane that runs dry on a rung leaves the ladder on that rung only; the relay keeps it."""
    NOW = "2026-10-08T12:00:00+00:00"

    def calls(self, empty, answered, rung="math-L5", mode="ladder-x3", day="2026-10-08"):
        rows = []
        for i in range(empty + answered):
            e = i < empty
            rows.append({"backend": "b", "rung": rung, "verdict": "error" if e else "reject", "try_mode": mode,
                         "reason": "KumoriAPIError: kumori /api/v1/llm/chat HTTP 502 : unknown" if e else "type mismatch",
                         "ts": f"{day}T{i // 60:02d}:{i % 60:02d}:00+00:00"})
        return rows

    def test_dry_on_a_rung_is_out_there_and_just_under_is_in(self):
        self.assertTrue(relay.ladder_dud(self.calls(12, 8), "b", "math-L5", self.NOW))
        self.assertFalse(relay.ladder_dud(self.calls(11, 9), "b", "math-L5", self.NOW))

    def test_dry_on_one_rung_says_nothing_about_another(self):
        rows = self.calls(20, 0, rung="math-L5") + self.calls(0, 20, rung="primer")
        self.assertTrue(relay.ladder_dud(rows, "b", "math-L5", self.NOW))
        self.assertFalse(relay.ladder_dud(rows, "b", "primer", self.NOW))

    def test_too_few_calls_is_not_evidence(self):
        self.assertFalse(relay.ladder_dud(self.calls(15, 0), "b", "math-L5", self.NOW))

    def test_relay_calls_do_not_count_against_the_ladder(self):
        self.assertFalse(relay.ladder_dud(self.calls(20, 0, mode="relay"), "b", "math-L5", self.NOW))

    def test_the_bench_expires(self):
        self.assertFalse(relay.ladder_dud(self.calls(20, 0, day="2026-10-01"), "b", "math-L5", self.NOW))


def row(backend, minute, verdict="reject", mode="relay", model="m1", target="a", tset="mil"):
    return {"backend": backend, "verdict": verdict, "try_mode": mode, "model": model, "target_set": tset,
            "target": target, "ts": f"2026-10-08T10:{minute:02d}:00+00:00"}


class RealNamesInPromptTests(unittest.TestCase):
    def test_invented_names_come_with_the_closest_real_ones(self):
        d = {"target": "x", "answered": 3, "lanes_tried": 2, "unknown_names": [["Nat.Prime.dvd_pow", 5]]}
        prompt, _ = relay.relay_prompt("theorem x : True := by\n  sorry\n", d,
                                       real_names={"Nat.Prime.dvd_pow": ["Nat.Prime.dvd_of_dvd_pow"]})
        self.assertIn("`Nat.Prime.dvd_pow` does not exist; real names close to it: `Nat.Prime.dvd_of_dvd_pow`", prompt)
        bare, _ = relay.relay_prompt("theorem x : True := by\n  sorry\n", d)
        self.assertIn("`Nat.Prime.dvd_pow` does not exist", bare)


class RoundTests(unittest.TestCase):
    """A lane's three relay tries are a round; news since its last try earns another (the swarm)."""
    def test_a_round_is_spent_after_three_tries_with_no_news(self):
        prow = [row("x", m) for m in (1, 2, 3)]
        self.assertEqual(relay.tries_left(prow, "x", "m1"), 0)
        self.assertEqual(relay.tries_left(prow[:1], "x", "m1"), 2)
        self.assertEqual(relay.tries_left([], "x", "m1"), relay.RELAY_TRIES)

    def test_five_answers_by_others_open_a_new_round_and_four_do_not(self):
        mine = [row("x", m) for m in (1, 2, 3)]
        self.assertEqual(relay.tries_left(mine + [row(f"o{i}", 10 + i, mode="cold") for i in range(4)], "x", "m1"), 0)
        self.assertEqual(relay.tries_left(mine + [row(f"o{i}", 10 + i, mode="cold") for i in range(5)], "x", "m1"), relay.RELAY_TRIES)

    def test_others_relay_tries_are_not_news(self):
        mine = [row("x", m) for m in (1, 2, 3)]
        self.assertEqual(relay.tries_left(mine + [row(f"o{i}", 10 + i) for i in range(20)], "x", "m1"), 0)
        self.assertEqual(relay.tries_left(mine + [row(f"o{i}", 10 + i, mode="volunteer") for i in range(5)], "x", "m1"),
                         relay.RELAY_TRIES)

    def test_others_errors_are_not_news(self):
        prow = [row("x", m) for m in (1, 2, 3)] + [row(f"o{i}", 10 + i, verdict="error") for i in range(9)]
        self.assertEqual(relay.tries_left(prow, "x", "m1"), 0)

    def test_a_persons_comment_opens_a_new_round(self):
        prow = [row("x", m) for m in (1, 2, 3)]
        self.assertEqual(relay.tries_left(prow, "x", "m1", ["2026-10-08T10:30:00+00:00"]), relay.RELAY_TRIES)
        self.assertEqual(relay.tries_left(prow, "x", "m1", ["2026-10-08T09:00:00+00:00"]), 0, "an older comment was already read")

    def test_a_new_model_behind_the_lane_opens_a_new_round(self):
        prow = [row("x", m) for m in (1, 2, 3)]
        self.assertEqual(relay.tries_left(prow, "x", "m2"), relay.RELAY_TRIES)

    def test_the_round_counts_only_tries_since_the_last_news(self):
        prow = ([row("x", m) for m in (1, 2, 3)] + [row(f"o{i}", 10 + i, mode="cold") for i in range(5)] + [row("x", 20)])
        self.assertEqual(relay.tries_left(prow, "x", "m1"), 2)


class NextProblemTests(unittest.TestCase):
    LANES = [dict(backend="x", model="m1"), dict(backend="y", model="m1")]

    def opens(self, *names):
        return [dict(target_set="mil", target=n, order=i) for i, n in enumerate(names)]

    def test_breadth_first_fewest_relay_tries_then_order(self):
        by = relay.problem_rows([row("x", 1, target="a"), row("x", 2, target="b"), row("y", 3, target="b")])
        self.assertEqual(relay.next_problem(self.opens("a", "b", "c"), self.LANES, by), ("mil", "c"))
        self.assertEqual(relay.next_problem(self.opens("a", "b"), self.LANES, by), ("mil", "a"))

    def test_a_fresh_comment_jumps_the_queue(self):
        by = relay.problem_rows([row("x", m, target="b") for m in (1, 2, 3)])
        people = {("mil", "b"): ["2026-10-08T10:30:00+00:00"]}
        self.assertEqual(relay.next_problem(self.opens("a", "b"), self.LANES, by, people), ("mil", "b"))

    def test_nothing_owed_is_none(self):
        by = relay.problem_rows([row(b, m, target="a") for b, ms in (("x", (1, 2, 3)), ("y", (4, 5, 6))) for m in ms])
        self.assertIsNone(relay.next_problem(self.opens("a"), self.LANES, by))

    def test_a_problem_rests_at_the_ceiling_until_a_person_speaks(self):
        rows = [dict(row(f"l{i % 9}", 0), ts=f"2026-10-08T{(i // 60):02d}:{i % 60:02d}:00+00:00")
                for i in range(relay.PROBLEM_CEILING)]
        prow = relay.problem_rows(rows)[("mil", "a")]
        self.assertTrue(relay.resting(prow))
        self.assertFalse(relay.resting(prow, ["2026-10-08T23:00:00+00:00"]))


    def _answered(self, n, verdict="reject", start=0, model="m1"):
        return [dict(row(f"l{i % 9}", 0, verdict=verdict, model=model),
                     ts=f"2026-10-08T{((start + i) // 60):02d}:{(start + i) % 60:02d}:00+00:00") for i in range(n)]

    def test_a_problem_rests_after_its_first_budget_unless_a_try_made_progress(self):
        """2026-10-23: 9 relay solves since 10-06 came at answered tries 1,1,2,3,5,5,6,20,27, and both late ones
        had a subgoal closed by Lean by their 2nd answered try. 10, then 30 with progress, keeps all 9 on 1,974 of
        3,075 answered tries; a flat 30 spends 2,556."""
        prow = relay.problem_rows(self._answered(relay.PROBLEM_FIRST - 1))[("mil", "a")]
        self.assertFalse(relay.resting(prow))
        rows = self._answered(relay.PROBLEM_FIRST)
        prow = relay.problem_rows(rows)[("mil", "a")]
        self.assertTrue(relay.resting(prow), "no progress in its first budget: rests")
        rows[3]["tools"] = {"subgoals": {"closed_by_lean": 2, "lemmas_proved": 0}}
        prow = relay.problem_rows(rows)[("mil", "a")]
        self.assertFalse(relay.resting(prow), "a step closed by Lean earns the rest of the cap")
        rows = self._answered(relay.PROBLEM_CAP)
        rows[0]["tools"] = {"subgoals": {"lemmas_proved": 1}}
        prow = relay.problem_rows(rows)[("mil", "a")]
        self.assertTrue(relay.resting(prow), "progress or not, the cap holds")
        self.assertFalse(relay.resting(prow, ["2026-10-08T23:00:00+00:00"]), "a person speaking wakes it")
        lanes = [{"backend": "l0", "model": "m1"}, {"backend": "l1", "model": "m2"}]
        self.assertFalse(relay.resting(prow, (), lanes), "a model that never relayed it wakes it")
        self.assertTrue(relay.resting(prow, (), lanes[:1]))
        self.assertTrue(relay.resting(prow, (), [{"backend": "l9", "model": None}]), "an unknown model is no news")

    def test_a_job_crossing_the_budget_stops_on_its_own_rows(self):
        """Codex 20261023T172344238733Z: the cap was checked only when a problem was picked; a job's own tries
        must count, and an explicit --only target faces the same check."""
        by = relay.problem_rows(self._answered(relay.PROBLEM_FIRST - 1))
        job = []
        self.assertFalse(relay.rests_now(by, job, ("mil", "a")))
        job.append(dict(self._answered(1, start=50)[0], try_mode="relay"))
        self.assertTrue(relay.rests_now(by, job, ("mil", "a")))
        job.append(dict(job[0], try_mode="fixer+loop", target="a"))          # the fixer's re-judging never counts
        self.assertTrue(relay.rests_now(by, job[:1], ("mil", "a")) == relay.rests_now(by, job, ("mil", "a")))
        self.assertFalse(relay.rests_now(by, job, ("mil", "b")), "another problem's rows are not this one's")

    def test_lane_errors_do_not_spend_the_problems_cap(self):
        """The solves at relay tries 19 and 41 each came after 14 lane errors (2026-10-23)."""
        errs = [dict(r, verdict="error", failure_kind="lane_error") for r in self._answered(relay.PROBLEM_CAP)]
        prow = relay.problem_rows(errs + self._answered(relay.PROBLEM_FIRST - 1, start=relay.PROBLEM_CAP))[("mil", "a")]
        self.assertFalse(relay.resting(prow))

    def test_a_resting_problem_is_not_picked(self):
        rows = [dict(r, target="b") for r in self._answered(relay.PROBLEM_FIRST)]
        rows += [dict(r, verdict="error", failure_kind="lane_error") for r in self._answered(relay.PROBLEM_FIRST + 10)]
        by = relay.problem_rows(rows)                    # "a" has more relay rows: breadth-first alone would pick "b"
        self.assertEqual(relay.next_problem(self.opens("a", "b"), self.LANES, by), ("mil", "a"))


class TokenBudgetTests(unittest.TestCase):
    def test_thinking_models_get_room_in_every_mode(self):
        from attempt import lane_max_tokens
        self.assertEqual(lane_max_tokens({"capability": {"is_reasoning_model": True}}, 4000), relay.MAX_TOKENS)
        self.assertEqual(lane_max_tokens({"capability": {"is_reasoning_model": False}}, 4000), 4000)
        self.assertEqual(lane_max_tokens({}, 4000), 4000)
        self.assertEqual(lane_max_tokens({"capability": {"is_reasoning_model": True}}, 20000), 20000)

    def test_thinking_models_are_asked_for_medium_effort(self):
        from attempt import lane_effort
        self.assertEqual(lane_effort({"capability": {"is_reasoning_model": True}}), "medium")
        self.assertIsNone(lane_effort({"capability": {}}))


class EmptyLaneTests(unittest.TestCase):
    EMPTY = "KumoriAPIError: kumori /api/v1/llm/chat HTTP 502 : unknown"

    def rows(self, b, verdicts, mode="relay", day="2026-10-07"):
        return [dict(backend=b, verdict=v, try_mode=mode, ts=f"{day}T{10 + i:02d}:00:00+00:00",
                     reason=self.EMPTY if v == "error" else "lean exit 1") for i, v in enumerate(verdicts)]

    def test_running_dry_needs_ten_calls_mostly_empty(self):
        self.assertTrue(relay.running_dry(self.rows("d", ["error"] * 6 + ["reject"] * 4), "d"))
        self.assertFalse(relay.running_dry(self.rows("d", ["error"] * 5 + ["reject"] * 5), "d"))
        self.assertFalse(relay.running_dry(self.rows("d", ["error"] * 9), "d"))          # not enough calls to judge

    def test_relay_bench_needs_six_empty_relay_calls_and_expires(self):
        rows = self.rows("d", ["error"] * 6)
        self.assertTrue(relay.relay_benched(rows, "d", "2026-10-08T00:00:00+00:00"))
        self.assertFalse(relay.relay_benched(rows, "d", "2026-10-11T00:00:00+00:00"))   # three days on, back in
        self.assertFalse(relay.relay_benched(self.rows("d", ["error"] * 5 + ["reject"]), "d", "2026-10-08T00:00:00+00:00"))
        self.assertFalse(relay.relay_benched(self.rows("d", ["error"] * 6, mode="cold"), "d", "2026-10-08T00:00:00+00:00"))

    def test_timeouts_bench_a_lane_like_empty_answers(self):
        timed_out = "KumoriAPIError: kumori /api/v1/llm/chat HTTP 504 : unknown"
        rows = self.rows("d", ["error"] * 6)
        for r in rows[::2]:
            r["reason"] = timed_out
        self.assertTrue(relay.relay_benched(rows, "d", "2026-10-08T00:00:00+00:00"))
        rows[-1]["reason"] = "KumoriAPIError: kumori /api/v1/llm/chat HTTP 503 : pacing"
        self.assertFalse(relay.relay_benched(rows, "d", "2026-10-08T00:00:00+00:00"), "a pacing refusal is not the lane's")

    def test_the_routers_error_codes_count_as_empty_and_timed_out(self):
        """kumori 4e0f0c98 (live 2026-11-08 17:25Z) answers its own failures as 503 + error_code; the old patterns matched
        none of them, so a lane out of thought was never asked for less (#658)."""
        for reason in ("KumoriAPIError: kumori /api/v1/llm/chat HTTP 503 [reasoning_truncated] : backend x returned no text",
                       "KumoriAPIError: kumori /api/v1/llm/result/0abf HTTP 503 [empty_answer] : backend x returned no text"):
            self.assertTrue(relay.is_empty({"verdict": "error", "reason": reason}), reason)
        for reason in ("KumoriAPIError: kumori /api/v1/llm/result/0abf HTTP 503 [upstream_timeout] : x",
                       "KumoriAPIError: kumori /api/v1/llm/chat HTTP 503 [deadline_exceeded] : x"):
            self.assertTrue(relay.is_timed_out({"verdict": "error", "reason": reason}), reason)
        busy = {"verdict": "error", "reason": "KumoriAPIError: kumori /api/v1/llm/chat HTTP 503 [provider_busy] : one at a time"}
        self.assertFalse(relay.is_empty(busy) or relay.is_timed_out(busy))

    def test_running_slow_needs_ten_cold_calls_half_timed_out(self):
        timed_out = "KumoriAPIError: kumori /api/v1/llm/result/0abf HTTP 503 [upstream_timeout] : x"
        def rows(n_out, n_ok, mode="cold"):
            rs = self.rows("s", ["error"] * n_out + ["reject"] * n_ok, mode=mode)
            for r in rs[:n_out]:
                r["reason"] = timed_out
            return rs
        self.assertTrue(relay.running_slow(rows(5, 5), "s"))
        self.assertFalse(relay.running_slow(rows(4, 6), "s"))
        self.assertFalse(relay.running_slow(rows(9, 0), "s"), "not enough calls to judge")
        self.assertFalse(relay.running_slow(rows(10, 0, mode="relay"), "s"), "relay calls already ask the long bound")

    def test_a_slow_lane_gets_the_long_bound_on_a_cold_try(self):
        import attempt
        attempt.RUNNING_SLOW.add("slow-lane")
        try:
            self.assertEqual(attempt.ladder_call_s({"backend": "slow-lane"}), relay.LONG_CALL_S)
            self.assertEqual(attempt.ladder_call_s({"backend": "ok-lane"}), attempt.LADDER_CALL_S)
        finally:
            attempt.RUNNING_SLOW.discard("slow-lane")

    def test_a_dry_thinking_model_is_asked_for_low_effort(self):
        import attempt
        attempt.RUNNING_DRY.add("dry-lane")
        try:
            self.assertEqual(attempt.lane_effort({"backend": "dry-lane", "capability": {"is_reasoning_model": True}}), "low")
            self.assertEqual(attempt.lane_effort({"backend": "ok-lane", "capability": {"is_reasoning_model": True}}), "medium")
        finally:
            attempt.RUNNING_DRY.discard("dry-lane")

    def test_a_dry_thinking_model_gets_twice_the_room_and_the_long_bound(self):
        import attempt
        dry = {"backend": "dry-lane", "capability": {"is_reasoning_model": True}}
        attempt.RUNNING_DRY.add("dry-lane")
        attempt.RUNNING_DRY.add("dry-chat")
        try:
            self.assertEqual(attempt.lane_max_tokens(dry, 4000), relay.DRY_MAX_TOKENS)
            self.assertEqual(relay.DRY_MAX_TOKENS, 2 * relay.MAX_TOKENS)
            self.assertEqual(attempt.lane_max_tokens(dict(dry, backend="ok-lane"), 4000), relay.MAX_TOKENS)
            self.assertEqual(attempt.lane_max_tokens({"backend": "dry-chat", "capability": {}}, 4000), 4000)
            self.assertEqual(attempt.ladder_call_s(dry), relay.LONG_CALL_S)
        finally:
            attempt.RUNNING_DRY.difference_update({"dry-lane", "dry-chat"})

    def test_dry_benched_parks_a_lane_still_empty_at_doubled_budget_and_expires(self):
        def rows_at(verdicts, max_tokens=relay.DRY_MAX_TOKENS):
            rs = self.rows("lfm", verdicts, mode="cold", day="2026-12-23")
            for r in rs:
                r["request_config"] = {"max_tokens": max_tokens}
            return rs
        self.assertTrue(relay.dry_benched(rows_at(["error"] * 6 + ["reject"] * 4), "lfm", "2026-12-24T12:00:00+00:00"))
        self.assertFalse(relay.dry_benched(rows_at(["error"] * 5 + ["reject"] * 5), "lfm", "2026-12-24T12:00:00+00:00"))
        self.assertFalse(relay.dry_benched(rows_at(["error"] * 9), "lfm", "2026-12-24T12:00:00+00:00"), "needs 10 calls at 32k")
        self.assertFalse(relay.dry_benched(rows_at(["error"] * 10, max_tokens=relay.MAX_TOKENS), "lfm", "2026-12-24T12:00:00+00:00"),
                         "16k cuts enter RUNNING_DRY first; only 32k failures trigger dry_benched")
        self.assertFalse(relay.dry_benched(rows_at(["error"] * 10), "lfm", "2026-12-27T00:00:00+00:00"), "expires after BENCH_DAYS")
        # Codex f4: after a >= BENCH_DAYS rest gap, 1 fresh call (even alongside 9 pre-rest empties) starts a new window
        old_nine = rows_at(["error"] * 9)
        fresh_one = [dict(backend="lfm", verdict="accept", try_mode="cold", ts="2026-12-28T01:00:00+00:00",
                          reason="ok", request_config={"max_tokens": relay.DRY_MAX_TOKENS})]
        self.assertFalse(relay.dry_benched(old_nine + fresh_one, "lfm", "2026-12-28T02:00:00+00:00"),
                         "a rest of BENCH_DAYS resets the measurement window")


class LayoutTests(unittest.TestCase):
    def test_the_first_line_shallower_than_the_rest_is_aligned(self):
        # #47356's shape (2026-10-06): Lean stopped at "unexpected token 'have'" before any math
        broken = ["  intro h", "    have hp : p ∣ m := by", "      exact x", "    exact y"]
        self.assertEqual(align_tactics(broken), ["  intro h", "  have hp : p ∣ m := by", "    exact x", "  exact y"])

    def test_a_block_opener_keeps_its_body_nested(self):
        lines = ["  have a : 1 = 1 := by", "    rfl"]
        self.assertEqual(align_tactics(lines), lines)
        self.assertEqual(align_tactics(["  refine ⟨_, ?_⟩ <;>", "    simp"]), ["  refine ⟨_, ?_⟩ <;>", "    simp"])

    def test_extraction_applies_it(self):
        self.assertEqual(extract_proof("```lean\nintro h\n  exact h\n```", "t"), "  intro h\n  exact h\n")


class RelayLedgerTests(unittest.TestCase):
    def ledger(self, rows):
        root = Path(tempfile.mkdtemp())
        (root / "mil").mkdir()
        (root / "mil" / "1.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
        return root

    def test_relay_rows_never_close_a_ladder_cell(self):
        rows = [dict(target_set="mil", target="t", backend="b", verdict="reject", try_mode=m, ts="2026-10-06T00:00:00+00:00")
                for m in ("cold", "relay", "relay+thread", "relay", "fixer")]
        root = self.ledger(rows)
        self.assertEqual(owed_history(root)[("mil", "t", "b")]["answered"], 1)
        self.assertEqual(owed_history(root, relay_rows=True)[("mil", "t", "b")]["answered"], 3)

    def test_strength_counts_distinct_hard_targets_and_skips_lanes_with_none(self):
        rows = [dict(backend="a", target_set="m", target="x", rung="amc12", verdict="accept"),
                dict(backend="a", target_set="m", target="x", rung="amc12", verdict="accept"),
                dict(backend="a", target_set="m", target="y", rung="math-L1", verdict="accept"),
                dict(backend="b", target_set="m", target="z", rung="imo", verdict="reject")]
        strength = relay.lane_strength(rows, RUNGS)
        self.assertEqual(strength["a"], 1)
        lanes = [dict(backend="a"), dict(backend="b")]
        self.assertEqual([l["backend"] for l in relay.strongest(lanes, strength, 5)], ["a"])


class FailingLaneTests(unittest.TestCase):
    NOW = "2026-10-09T18:00:00+00:00"

    def rows(self, verdicts, hours_ago=1):
        from datetime import datetime, timedelta
        base = datetime.fromisoformat(self.NOW) - timedelta(hours=hours_ago)
        return [{"backend": "lane", "try_mode": "relay", "verdict": v, "reason": "HTTP 502 : unknown" if v == "error" else "",
                 "ts": (base + timedelta(minutes=i)).isoformat()} for i, v in enumerate(verdicts)]

    def test_eight_errors_in_twelve_sits_the_lane_out(self):
        self.assertTrue(relay.relay_failing(self.rows(["error"] * 8 + ["reject"] * 4), "lane", self.NOW))
        self.assertFalse(relay.relay_failing(self.rows(["error"] * 7 + ["reject"] * 5), "lane", self.NOW))

    def test_a_day_later_the_lane_is_asked_again(self):
        self.assertFalse(relay.relay_failing(self.rows(["error"] * 12, hours_ago=30), "lane", self.NOW))

    def test_lemma_rows_do_not_count(self):
        rows = self.rows(["error"] * 6) + [{"backend": "lane", "try_mode": "relay-subgoal", "verdict": "lemma-reject",
                                            "ts": "2026-10-09T17:50:00+00:00"}] * 6
        self.assertFalse(relay.relay_failing(rows, "lane", self.NOW))


class FailureKind(unittest.TestCase):
    """2026-10-22: every parse error was labeled lean3_syntax; 2026-10-07 found 10 of 400 really were Lean 3."""
    def test_a_parse_error_is_lean3_only_when_the_proof_or_the_error_says_so(self):
        from ladder import failure_kind
        lean4 = "  nlinarith [sq_nonneg (a - b)]\n  ..."
        lean3 = "begin\n  intros x y,\n  linarith,\nend"
        err = "proof.lean:3:2: error: unexpected token '...'; expected command"
        self.assertEqual(failure_kind("reject", err, lean4), "parse_error")
        self.assertEqual(failure_kind("reject", err), "parse_error")
        self.assertEqual(failure_kind("reject", err, lean3), "lean3_syntax")
        self.assertEqual(failure_kind("reject", "error: unexpected identifier; expected 'begin'"), "lean3_syntax")
        self.assertEqual(failure_kind("reject", "error: unknown identifier 'Nat.foo'", lean3), "unknown_name")


if __name__ == "__main__":
    unittest.main()


class BackoffTests(unittest.TestCase):
    """Relay backoff (DECISIONS 2026-10-24): after RELAY_DRY_JOBS relay jobs without an accept, a job relays only on a
    wake (a new person comment, a model that never relayed, or the daily probe), each wake spent once by its job
    record, and a backed-off job never chains the next."""
    NOW = "2026-10-24T15:00:00+00:00"
    OPEN = [{"target_set": "minif2f/test", "target": "p", "order": 1}, {"target_set": "minif2f/test", "target": "q", "order": 2}]
    LANES = [{"backend": "lane-a", "model": "m-a"}, {"backend": "lane-b", "model": "m-b"}]

    def row(self, run, ts, verdict="reject", target="p", model="m-a"):
        return {"run_id": run, "ts": ts, "verdict": verdict, "try_mode": "relay", "target_set": "minif2f/test",
                "target": target, "backend": "lane-" + model[-1], "model": model}

    def dry(self, n, last="2026-10-24T14:00:00+00:00"):
        """n dry relay jobs after one that solved something; the last at `last`."""
        rows = [self.row("r0", "2026-10-01T00:00:00+00:00", "accept")]
        rows += [self.row(f"r{i}", f"2026-10-02T{i // 60:02d}:{i % 60:02d}:00+00:00") for i in range(1, n)]
        rows.append(self.row(f"r{n}", last))
        return rows

    def choose(self, rows, records=(), people=None, lanes=None):
        return relay.choose_problem(self.OPEN, lanes or self.LANES, relay.problem_rows(rows), people or {}, rows,
                                    list(records), self.NOW)

    def test_the_streak_counts_jobs_not_rows_and_a_fixer_only_job_counts_and_moves_the_clock(self):
        rows = [self.row("a", "2026-10-24T01:00:00+00:00", "accept"), self.row("b", "2026-10-24T02:00:00+00:00"),
                self.row("b", "2026-10-24T02:05:00+00:00"), self.row("c", "2026-10-24T03:00:00+00:00")]
        recs = [{"run_id": "d", "run_attempt": "1", "ts": "2026-10-24T09:00:00+00:00", "accepts": 0, "relay_rows": 0},
                {"run_id": "c", "run_attempt": "2", "ts": "2026-10-24T03:00:00+00:00", "accepts": 0, "relay_rows": 1}]
        self.assertEqual(relay.dry_streak(rows, recs), (3, "2026-10-24T09:00:00+00:00"))   # b, c (one job, 2 attempts), d

    def test_below_the_threshold_nothing_changes(self):
        rows = self.dry(relay.RELAY_DRY_JOBS - 1)
        self.assertEqual(self.choose(rows), (("minif2f/test", "q"), None, False))   # next_problem: fewest relay tries

    def test_at_the_threshold_without_a_wake_the_job_relays_nothing(self):
        rows = self.dry(relay.RELAY_DRY_JOBS)
        lanes = [{"backend": "lane-a", "model": "m-a"}]                          # every lane has relayed before
        self.assertEqual(self.choose(rows, lanes=lanes), (None, None, True))

    def test_the_daily_probe_after_24_hours_once(self):
        rows = self.dry(relay.RELAY_DRY_JOBS, last="2026-10-23T14:00:00+00:00")
        lanes = [{"backend": "lane-a", "model": "m-a"}]
        key, woken, off = self.choose(rows, lanes=lanes)
        self.assertEqual((key, woken, off), (("minif2f/test", "q"), {"kind": "daily"}, True))
        rec = {"run_id": "x", "run_attempt": "1", "ts": "2026-10-24T14:59:00+00:00", "accepts": 0, "relay_rows": 0,
               "woken_by": woken}
        self.assertEqual(self.choose(rows, [rec], lanes=lanes), (None, None, True), "its own record moves the clock")

    def test_a_new_model_wakes_once_even_when_it_never_writes_a_relay_row(self):
        # Codex 20261024T140235994841Z: a new model parked when reached leaves no relay row; its wake must still be spent
        rows = self.dry(relay.RELAY_DRY_JOBS)
        key, woken, off = self.choose(rows)
        self.assertEqual((woken, off), ({"kind": "model", "model": "m-b"}, True))
        rec = {"run_id": "x", "run_attempt": "1", "ts": "2026-10-24T14:59:00+00:00", "accepts": 0, "relay_rows": 0,
               "woken_by": woken}
        self.assertEqual(self.choose(rows, [rec]), (None, None, True))

    def test_a_person_comment_wakes_its_problem_once(self):
        rows = self.dry(relay.RELAY_DRY_JOBS)
        lanes = [{"backend": "lane-a", "model": "m-a"}]
        people = {("minif2f/test", "p"): ["2026-10-24T14:30:00+00:00"]}
        key, woken, off = self.choose(rows, people=people, lanes=lanes)
        self.assertEqual((key, woken), (("minif2f/test", "p"),
                                        {"kind": "comment", "problem": "minif2f/test/p", "comment_ts": "2026-10-24T14:30:00+00:00"}))
        rec = {"run_id": "x", "run_attempt": "1", "ts": "2026-10-24T14:59:00+00:00", "accepts": 0, "relay_rows": 0,
               "woken_by": woken}
        self.assertEqual(self.choose(rows, [rec], people=people, lanes=lanes), (None, None, True))

    def test_an_accept_ends_the_streak(self):
        rows = self.dry(relay.RELAY_DRY_JOBS) + [self.row("win", "2026-10-24T14:30:00+00:00", "accept", target="q")]
        self.assertFalse(self.choose(rows)[2])

    def test_a_backed_off_job_never_chains_and_a_rerun_writes_its_own_record(self):
        self.assertFalse(relay.chains(backed_off=True, picked=True, calls=40))
        self.assertTrue(relay.chains(backed_off=False, picked=True, calls=40))
        self.assertFalse(relay.chains(backed_off=False, picked=True, calls=0))
        with tempfile.TemporaryDirectory() as d:
            a = relay.write_job_record(Path(d), "123", "1", self.NOW, ("minif2f/test", "p"), 5, 0, 3, None, False)
            b = relay.write_job_record(Path(d), "123", "2", self.NOW, ("minif2f/test", "p"), 7, 0, 4, None, False)
            self.assertNotEqual(a, b)
            self.assertEqual(len(relay.load_job_records(Path(d))), 2)
            self.assertEqual(a.suffix, ".json", "never *.jsonl: try_files must not read it as tries")

    def test_codex_case_two_jobs_parked_new_model_while_other_lanes_call(self):
        # 20261024T140235994841Z: job 1 is woken by m-b, m-b is parked (no relay row), lane-a makes 30 calls
        rows = self.dry(relay.RELAY_DRY_JOBS)
        with tempfile.TemporaryDirectory() as d:
            jobs = Path(d)
            key, woken, off = self.choose(rows, relay.load_job_records(jobs))
            self.assertEqual(woken["kind"], "model")
            rows = rows + [self.row("job1", "2026-10-24T14:50:00+00:00", target=key[1])]   # lane-a's rows only
            relay.write_job_record(jobs, "job1", "1", "2026-10-24T14:45:00+00:00", key, 30, 0, 1, woken, off)
            self.assertFalse(relay.chains(off, True, 30), "job 1 does not chain")
            self.assertEqual(self.choose(rows, relay.load_job_records(jobs)), (None, None, True),
                             "the next cron job finds m-b's wake spent and the clock fresh")
