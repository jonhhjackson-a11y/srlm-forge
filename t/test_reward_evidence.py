"""End-to-end checks for evidence shared by specification consumers."""
import contextlib
import hashlib
import io
import json
import random
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import py_sandbox
import rl_reward
import rl_spec_pool
import rl_teacher_expert_iter as teacher
import spec_check
import spec_first
import spec_gate
import spec_scorecard
from test_rl_reward import ADD_ONE, ENTRY


def checked(**changes):
    """A checked comparison with three held examples and both sides of the domain count."""
    result = {"status": "agrees", "reference_tests": "pass", "draws": 20, "outside_requires": 0, "unjudged_draws": 0,
              "points_total": 3, "points_held": 3, "points_failed": 0, "points_excluded": 0,
              "exploited_by": None, "completeness": 1.0}
    return dict(result, **changes)


class Evidence(unittest.TestCase):
    def test_invalid_reference(self):
        reply = ADD_ONE.replace("ensures r == x + 1",
                                "ensures (x == 1000 and r == 2000) or (x != 1000 and r == 2*x + 1)")
        reply = reply.replace("r := x + 1;", "if x == 1000 { r := 2000; } else { r := 2*x + 1; }")
        entry = {"fn": "inc", "rec": {"code": "def inc(x): return 2*x + 1"},
                 "points": [{"args": [("int", 1000)], "expected": ("int", 2000)}]}
        sig = rl_reward.local_signals(1, reply, entry)
        self.assertEqual(sig["tests"], "pass")
        self.assertEqual(sig["drawn"]["status"], "reference does not reproduce its tests")
        self.assertEqual(rl_reward.tier(sig, rl_reward.CLEAN), "proved-weak")

    def test_examples_only_domain(self):
        reply = ADD_ONE.replace("  ensures", "  requires x == 1 or x == 5\n  ensures")
        sig = rl_reward.local_signals(1, reply, ENTRY)
        self.assertGreaterEqual(sig["spec"]["draws"], spec_gate.MIN_DRAWS)
        self.assertEqual(sig["spec"]["completeness"], 1.0)
        self.assertEqual(rl_reward.tier(sig, rl_reward.CLEAN), "proved-weak", sig["spec"])

    def test_supplied_contract_cache(self):
        item = {"name": "inc", "stem": "inc", "prompt": "Signature:\nt 0\ntask inc(x: int) returns (r: int)\n"
                "  ensures r == x + 1\n{\n", "completion": "  r := x + 1;\n}"}
        body = rl_spec_pool.answer_task(item["prompt"], item["completion"])
        key = hashlib.sha256(f"spec:inc\n{body}".encode()).hexdigest()
        legacy = {"key": key, "signals": {"stem": "inc", "stage": "task"}, "proof": rl_reward.CLEAN, "version": 4}
        with tempfile.TemporaryDirectory() as tmp, patch.object(rl_reward, "prove") as prove:
            path = Path(tmp) / "cache.jsonl"
            path.write_text(json.dumps(legacy) + "\n")
            prove.return_value = {}
            result = rl_spec_pool.score_spec_answers([item], path)
            self.assertEqual(prove.call_count, 0)
            self.assertEqual(result[0]["tier"], "proved")

    @unittest.skipUnless(py_sandbox.available(), "the gate runs the oracle in the Python sandbox")
    def test_extra_larger_counterexample(self):
        sig = rl_reward.local_signals(1, ADD_ONE, ENTRY)
        primary = ENTRY["rec"]["code"]
        other = "def inc(x): return x + (1 if x <= 10 else 2)"
        check = spec_gate.judge(sig["task"], ENTRY, other)
        self.assertEqual(check["agreement"]["status"], "agrees")
        witness = check["larger"]
        self.assertEqual(witness["status"], "disagrees")
        combined = spec_gate.judge_all(sig["task"], ENTRY, primary, [other])
        self.assertFalse(combined["passes"], (combined.get("solutions_agreeing"), witness["args"]))
        self.assertEqual(combined["solutions_agreeing"], 1)
        self.assertEqual(combined["ambiguous"]["args"], witness["args"])
        self.assertEqual(combined["ambiguous"]["another_solution_said"], witness["reference_said"])

    def test_pre_failure_leaves_post_unknown(self):
        reply = ADD_ONE.replace("  ensures", "  requires x < 0\n  ensures")
        task = rl_reward.local_signals(1, reply, ENTRY)["task"]
        result = spec_check.check_task(task, ENTRY, 50, random.Random(1))
        points = spec_check.check_points(task, ENTRY)
        self.assertTrue(points["over_constrained"])
        self.assertEqual(result["draws"], 0)
        self.assertIsNone(spec_scorecard.post_complete(result, points, None))

    def test_admission_across_consumers(self):
        sig = rl_reward.local_signals(1, ADD_ONE, ENTRY)
        points = spec_check.check_points(sig["task"], ENTRY)
        for draws, expected in ((9, False), (10, True)):
            result = {**sig["spec"], **points, "draws": draws, "outside_requires": 0}
            with self.subTest(draws=draws):
                self.assertEqual((spec_gate.passes(result), spec_first.reference_keeps(result),
                                  spec_scorecard.post_complete(result, points, None) is True,
                                  rl_reward.tier(dict(sig, spec=result), rl_reward.CLEAN) == "proved"),
                                 (expected,) * 4)

    def test_each_required_measurement_must_be_present(self):
        evidence = checked()
        for field in evidence:
            partial = dict(evidence)
            del partial[field]
            with self.subTest(field=field):
                self.assertFalse(spec_gate.passes(partial))
        for change in ({"points_held": 2, "points_excluded": 1}, {"points_total": 4},
                       {"outside_requires": -1}, {"draws": True}, {"completeness": 1.1},
                       {"larger": {"status": "disagrees", "args": [12]}}, {"ambiguous": {"args": [12]}}):
            with self.subTest(change=change):
                self.assertFalse(spec_gate.passes(dict(evidence, **change)))
        self.assertTrue(spec_gate.passes(checked(draws=10, outside_requires=10, completeness=0.6)))
        self.assertFalse(spec_gate.passes(checked(draws=10, outside_requires=11)))

    @unittest.skipUnless(py_sandbox.available(), "the gate runs the oracle in the Python sandbox")
    def test_partial_example_coverage(self):
        reply = ADD_ONE.replace("  ensures", "  requires x != 5\n  ensures")
        task = rl_reward.local_signals(1, reply, ENTRY)["task"]
        result = spec_gate.judge(task, ENTRY, ENTRY["rec"]["code"])
        self.assertEqual(result["agreement"]["points_excluded"], 1)
        self.assertGreater(result["agreement"]["draws"], spec_gate.MIN_DRAWS)
        self.assertFalse(result["passes"])

    def test_changed_score_inputs_reuse_only_the_matching_proof(self):
        pool = {1: ENTRY}
        with tempfile.TemporaryDirectory() as tmp, patch.object(rl_reward, "prove") as prove:
            path = Path(tmp) / "rows.jsonl"
            prove.side_effect = lambda tasks: {name: rl_reward.CLEAN for name in tasks}

            def score(reply):
                return rl_reward.score_many([(1, reply)], pool, rl_reward.RewardCache(path), prove_fn=prove)[0]["tier"]

            self.assertEqual(score(ADD_ONE), "proved")
            with patch.object(rl_reward, "REWARD_VERSION", rl_reward.REWARD_VERSION + 1):
                self.assertEqual(score(ADD_ONE), "proved")
                pool[1] = dict(ENTRY, rec={"code": "def inc(x): return x + 2"})
                self.assertEqual(score(ADD_ONE), "proved-weak")
                self.assertEqual(prove.call_count, 1)
                pool[1] = ENTRY
                self.assertEqual(score(ADD_ONE.replace("r := x + 1;", "r := 1 + x;")), "proved")
                self.assertEqual(prove.call_count, 2)

    def test_teacher_scoring_and_assembly_recheck_the_supplied_header(self):
        item = {"stem": "inc", "name": "inc", "i": 0, "reply": ADD_ONE}
        key = teacher.supplied_key(item)
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            root = Path(tmp)
            samples = root / "samples"
            samples.mkdir()
            (samples / "inc.jsonl").write_text(json.dumps(item) + "\n")
            task = rl_reward.local_signals(1, ADD_ONE, ENTRY)["task"]
            original = root / "task.json"
            original.write_text(json.dumps(task))
            args = SimpleNamespace(out=root, gated=root / "gated.jsonl", local=True, jobs=1,
                                   spec_out=root, training_out=root / "training", dest_root=root,
                                   dest_tag="training-graded", dest_specpool_dir=root / "supplied", report=root / "report")
            args.gated.write_text(json.dumps({"stem": "inc", "task_file": str(original)}) + "\n")
            path = root / "rewards.jsonl"
            path.write_text(json.dumps({"key": key, "version": 4, "signals": {"stem": "inc", "stage": "task"},
                                        "proof": rl_reward.CLEAN}) + "\n")
            with patch.object(teacher, "full_kernel_grade", return_value={}), patch.object(rl_reward, "prove") as prove:
                teacher.cmd_assemble(args)
                self.assertEqual(json.loads(args.report.read_text())["specpool"]["top_tier_answers"], 1)
                teacher.cmd_score_spec(args)
                new_task = rl_reward.local_signals(1, ADD_ONE.replace("r == x + 1", "r > x"), ENTRY)["task"]
                original.write_text(json.dumps(new_task))
                teacher.cmd_assemble(args)
                self.assertEqual(json.loads(args.report.read_text())["specpool"]["top_tier_answers"], 0)
                teacher.cmd_score_spec(args)
                self.assertEqual(rl_reward.RewardCache(path, supplied=True).get(key)["signals"]["stage"], "spec-changed")
                prove.assert_not_called()


    def test_cross_only_report_names_the_measured_rate(self):
        import prove
        shown = {"written by": [1], "tests": 2, "draws": 20, "completeness": None,
                 "cross_completeness": 0.7, "text": ADD_ONE}
        report = prove.render_specs({"fn": "inc", "specifications": [shown], "answers asked": 1, "refused": []})
        self.assertIn("70%", report)
        self.assertNotIn("every judged one", report)


    def test_larger_comparison_must_cover_the_drawn_domain(self):
        larger = {"status": "agrees", "draws": 10, "outside_requires": 50,
                  "unjudged_draws": 0, "completeness": 1.0}
        self.assertFalse(spec_gate.passes(checked(larger=larger)))

    def test_square_with_bounded_reference_and_no_larger_answers(self):
        source = "def square(x):\n if not 0 <= x <= 12: raise ValueError()\n return x*x"
        entry = {"fn": "square", "rec": {"code": source, "test_list": ["assert square(6) == 36"]},
                 "points": [{"args": [("int", 6)], "expected": ("int", 36)}]}
        task = spec_check.surface.parse("t 1\ntask square(x: int) returns (r: int)\n"
                                        " requires 0 <= x and x <= 12\n ensures r == x*x\n{ r := x*x; }\n")
        result = spec_check.comparison(task, entry, 50, random.Random(1))
        self.assertIsNone(spec_check.admission(result), result)
        result["larger"] = spec_check.larger_inputs(task, entry, 1, 60)
        self.assertEqual(result["larger"]["status"], "no valid draws")
        self.assertEqual(result["larger"]["outside_requires"], 0)
        self.assertIsNone(spec_check.admission(result), result["larger"])
        self.assertEqual(spec_check.admission(result, require_larger=True), "spec-larger-unmeasured")

    def test_optional_and_required_larger_measurements(self):
        sample = {"status": "agrees", "draws": 10, "outside_requires": 0,
                  "unjudged_draws": 0, "completeness": 1.0}
        for partial in (None, {}, {"status": "reference did not finish"},
                        dict(sample, draws=2), dict(sample, completeness=None),
                        *({k: v for k, v in sample.items() if k != field}
                          for field in ("draws", "outside_requires", "unjudged_draws"))):
            with self.subTest(partial=partial):
                self.assertIsNone(spec_check.admission(checked(larger=partial)))
                self.assertEqual(spec_check.admission(checked(larger=partial), require_larger=True),
                                 "spec-larger-unmeasured")
        for family in ("completeness", "cross_completeness"):
            measured = dict(sample, completeness=None)
            measured[family] = 0.7
            self.assertIsNone(spec_check.admission(checked(larger=measured), require_larger=True))
            measured[family] = 0.1
            measured.pop("outside_requires")
            self.assertIn("too little", spec_check.admission(checked(larger=measured)))
        for bad in ({"status": "disagrees"}, dict(sample, outside_requires=40, completeness=None),
                    {"status": "no valid draws", "draws": 0, "outside_requires": 30,
                     "unjudged_draws": 0, "requires_caps_size": True}):
            for required in (False, True):
                self.assertIsNotNone(spec_check.admission(checked(larger=bad), require_larger=required))

    def test_absent_core_measurements_keep_their_own_reasons(self):
        for absent, failed in (({"unjudged_draws": None}, {"outside_requires": 99}),
                               ({"points_excluded": None, "points_held": 2}, {"points_excluded": 1, "points_held": 2}),
                               ({"reference_tests": "no reference"}, {"reference_tests": "reference does not reproduce its tests"}),
                               ({"status": "cannot draw"}, {"status": "disagrees"}),
                               ({"draws": None}, {"draws": 2}),
                               ({"completeness": None}, {"completeness": 0.0})):
            with self.subTest(absent=absent):
                missing_reason = spec_check.admission(checked(**absent))
                failure_reason = spec_check.admission(checked(**failed))
                self.assertIsNotNone(missing_reason)
                self.assertIsNotNone(failure_reason)
                self.assertNotEqual(missing_reason, failure_reason)

    def test_unjudged_draws_do_not_prove_domain_exclusion(self):
        uncertain = checked(draws=10, unjudged_draws=40)
        excluded = checked(draws=10, outside_requires=40)
        self.assertIsNotNone(spec_check.admission(uncertain))
        self.assertNotEqual(spec_check.admission(uncertain), spec_check.admission(excluded))
        self.assertIsNone(spec_check.admission(checked(larger=uncertain)))
        self.assertIsNotNone(spec_check.admission(checked(larger=excluded)))

    def test_unjudged_capped_draws_do_not_establish_a_size_failure(self):
        for inside, status in ((0, "no valid draws"), (6, "agrees")):
            larger = {"status": status, "draws": inside, "outside_requires": 20,
                      "unjudged_draws": 100, "requires_caps_size": True, "completeness": 1}
            with self.subTest(status=status):
                self.assertIsNone(spec_check.admission(checked(larger=larger)))
                self.assertEqual(spec_check.admission(checked(larger=larger), require_larger=True),
                                 "spec-larger-unmeasured")

    def test_invalid_mutant_measurement_cannot_hide_a_measured_failure(self):
        for near, cross in ((2, 0.1), (0.1, "unknown")):
            with self.subTest(near=near, cross=cross):
                larger = checked(completeness=near, cross_completeness=cross)
                self.assertIs(spec_check.complete(larger), False)
                self.assertIsNotNone(spec_check.admission(checked(larger=larger)))

    @unittest.skipUnless(py_sandbox.available(), "the gate runs the oracle in the Python sandbox")
    def test_a_larger_probe_error_preserves_the_ordinary_gate_result(self):
        task = rl_reward.local_signals(1, ADD_ONE, ENTRY)["task"]
        with patch.object(spec_check, "draw_beyond", side_effect=ValueError("no draw")):
            verdict = spec_gate.judge(task, ENTRY, ENTRY["rec"]["code"])
        self.assertTrue(verdict["passes"], verdict["why"])
        self.assertEqual(verdict["larger"]["status"], "not measured (ValueError)")
        self.assertIsNotNone(spec_check.admission(verdict["agreement"], require_larger=True))
