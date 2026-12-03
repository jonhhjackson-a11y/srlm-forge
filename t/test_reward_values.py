"""Values crossing the reference, interpreter and evidence-file boundaries."""
import json
import random
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

import answer
import certificate
import interp
import pick_stopping_step
import py_sandbox
import rl_reward
import spec_check
import spec_experiment as se
import spec_gate
import spec_quality
import spec_panel
import surface
import typed_values as tv


class RewardValues(unittest.TestCase):
    def test_nested_draw_skips_scalar_and_checks_next_input(self):
        task = surface.parse("t 1\ntask f(x: int) returns (r: seq<seq>)\n{\n r := [[x]];\n}\n")
        entry = {"fn": "f", "rec": {"code": "def f(x): return [[x]] if x else -1"},
                 "points": [{"args": [("int", 1)], "expected": ("seq-of-seq", [[1]])}]}
        with patch.object(spec_check, "draw", side_effect=[0, 1]):
            got = rl_reward.drawn_tests(task, entry, 2, random.Random(1))
        self.assertEqual(got["passed"], 1)
        self.assertEqual(got["skipped"]["reference result has no t value"], 1)

    def test_tuple_key_counterexample_survives_reward_and_cache(self):
        task = surface.parse("t 1\ntask f(m: map<seq,int>) returns (r: int)\n{\n r := 1;\n}\n")
        kind = tv.kind_of({"map": ["seq", "int"]})
        entry = {"fn": "f", "rec": {"code": "def f(m): return len(m)"},
                 "points": [{"args": [(kind, {(1,): 7})], "expected": ("int", 1)}]}
        value = {(1,): 7, (2,): 8}
        with patch.object(spec_check, "draw", return_value=value):
            got = rl_reward.drawn_tests(task, entry, 1, random.Random(1))
        self.assertEqual(got["witness"]["args"], [value])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "cache"
            rl_reward.RewardCache(path).put("key", {"drawn": got}, None)
            self.assertEqual(rl_reward.RewardCache(path).get("key")["signals"]["drawn"], got)

    def test_identity_returns_one_character_string(self):
        task = surface.parse("t 1\ntask f(x: seq) returns (r: seq)\n ensures r == x\n{\n r := x;\n}\n")
        entry = answer.entry_of("Identity", ["assert f([97]) == 'a'", "assert f([98, 99, 100]) == 'bcd'"])
        entry["rec"]["code"] = "def f(x): return ''.join(chr(n) for n in x)"
        self.assertTrue(all(se.run_point(task, p)["verdict"] == "pass" for p in entry["points"]))
        record = spec_check.comparison(task, entry, 50, random.Random(1))
        self.assertEqual((record["completeness"], record["cross_completeness"]), (1, 1))
        self.assertIsNone(record["exploited_by"])
        self.assertIsNone(spec_check.admission(record))

    @unittest.skipUnless(py_sandbox.available(), "the gate runs the oracle in the Python sandbox")
    def test_set_domain_witness_survives_gate_cli(self):
        task = surface.parse("t 1\ntask f(s: set) returns (r: int)\n ensures r == card(s)\n{\n r := card(s);\n}\n")
        entry = answer.entry_of("Size", ["assert f({1,2}) == 2", "assert f({3}) == 1"], typed=True)
        code = "def f(s):\n if not s: raise ValueError()\n return len(s)"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tag = root / "one"
            (tag / "tasks").mkdir(parents=True)
            (tag / "tasks/f.json").write_text(json.dumps(task))
            (tag / "tests.json").write_text(json.dumps({"1": {"name": "f", "overall": "pass"}}))
            (root / "py").write_text(json.dumps({"task_id": 1, "code": code}))
            report = root / "out"
            with patch.object(se, "OUT_ROOT", root), patch.object(se, "pool", return_value={1: entry}):
                spec_gate.main(["one", "--python", str(root / "py"), "--json", str(report)])
            row = tv.loads(report.read_text())["results"]["one/f"]
            self.assertTrue(row["passes"], row["why"])
            self.assertEqual(row["agreement"]["domain_witness"]["args"], [set()])

    def test_full_shape_is_checked_before_scoring(self):
        for ty, bad in (({"seq": "seq"}, [1]), ({"map": ["seq", "bool"]}, {(1,): 1}),
                        ({"pair": ["int", "bool"]}, (True, False)), ({"set": "seq"}, {1}),
                        ({"tuple": ["real", "float", "seq"]}, (Fraction(1, 3), 0.0, 97)),
                        ("seq-of-seq", -1), ("unknown", 4)):
            with self.subTest(ty=ty):
                self.assertFalse(spec_check.fits_type(bad, ty))
        for ty, good in (("real", Fraction(1, 3)), ("float", 2.5), ("array", [1, 2]),
                         ({"seq": "seq"}, ["a", []]), ({"map": ["seq", "bool"]}, {(1,): True})):
            with self.subTest(ty=ty):
                self.assertTrue(tv.fits(good, ty))

    def test_constructor_fields_must_have_their_runtime_type(self):
        dts = {"Box": {"name": "Box", "ctors": [{"name": "Wrap", "fields": [{"name": "n", "type": "int"}]}]}}
        with self.assertRaises(tv.Unreadable):
            tv.runtime_value(interp.Ctor("Box", "Wrap", (1.0,)), {"datatype": "Box"}, dts)
        boxed = interp.Ctor("Box", "Wrap", (1,))
        self.assertEqual(tv.runtime_value(boxed, {"datatype": "Box"}, dts), boxed)

    def test_crossings_preserve_runtime_and_literal_types(self):
        values = [None, True, 7, 1 << 18000, "é", Fraction(-4, 7), -0.0, float("inf"),
                  {"$dawnr": ["tuple", [1]]}, {(1,): {3, 5}, "1": frozenset({2})},
                  interp.MapV.of([(interp.Pair(1, False), interp.Tup((1, (2,), True)))]),
                  interp.Ctor("Option", "Some", ((3,),))]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "cert.json"
            certificate.write(path, {"values": values, "unknown": object()})
            got = tv.loads(path.read_text())
            self.assertEqual(got["values"], values)
            self.assertIn("object", str(got["unknown"]))
            self.assertEqual(tv.loads(tv.dumps(got)), got)

    def test_certificate_round_trips_strings_with_surrogate_code_points(self):
        key = "\ud800\udc00"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "cert.json"
            certificate.write(path, {"source": {key: "\ud800"}})
            self.assertEqual(tv.loads(path.read_text())["source"], {key: "\ud800"})

    def test_malformed_mutant_cannot_supply_evidence(self):
        ty = {"seq": "seq"}
        self.assertTrue(all(tv.fits(v, ty) for v in spec_check.wrong_answers((), ty=ty)))
        task = surface.parse("t 1\ntask f(x: int) returns (r: seq<seq>)\n ensures r == []\n{\n r := [];\n}\n")
        entry = {"fn": "f", "rec": {"code": "def f(x): return [False]"},
                 "points": [{"args": [("int", 1)], "expected": ("seq-of-seq", [[]])}]}
        got = spec_check.check_task(task, entry, 1, random.Random(0))
        self.assertEqual(got["status"], "reference result has no t value")
        self.assertEqual(got["skipped"]["reference result has no t value"], 1)

    def test_feedback_reports_an_unreadable_example_and_formats_large_results(self):
        task = surface.parse("t 1\ntask f(x: int) returns (r: seq<seq>)\n{\n r := [];\n}\n")
        point = {"args": [("int", 1)], "expected": ("seq-of-seq", -1)}
        message, = spec_quality.witnesses(task, {"points": [point]})
        self.assertIn("does not fit", message)
        large = 1 << 18000
        self.assertEqual(int(spec_quality._literal(large), 0), large)

    def test_wrong_runtime_shape_names_the_refusal(self):
        task = surface.parse("t 1\ntask f(x: seq) returns (r: seq<bool>)\n{\n r := x;\n}\n")
        point = {"args": [("seq", [1])], "expected": (tv.kind_of({"seq": "bool"}), [True])}
        got = se.run_point(task, point)
        self.assertEqual(got["verdict"], "type")
        self.assertIn("bool", got["why"])

    def test_reference_and_reward_share_the_one_character_reading(self):
        task = surface.parse("t 1\ntask f(x: seq) returns (r: seq)\n ensures r == x\n{\n r := x;\n}\n")
        entry = answer.entry_of("Identity", ["assert f('a') == 'a'", "assert f('bc') == 'bc'"])
        entry["rec"]["code"] = "def f(x): return x"
        self.assertEqual(spec_check.reference_tests(lambda x: x, entry, task), "pass")
        drawn = rl_reward.drawn_tests(task, entry, 20, random.Random(1))
        self.assertEqual((drawn["status"], drawn["passed"]), ("pass", 20))

    def test_panel_reports_a_program_whose_outputs_do_not_fit(self):
        program = "t 1\ntask f(x: int) returns (r: seq<bool>)\n{\n r := [1];\n}\n"
        _, row = spec_panel._matching_rows(("reference", program))
        self.assertEqual(row["usable"], 0)
        self.assertGreater(row["skipped"]["reference result has no t value"], 0)

    def test_invalid_runtime_mutant_does_not_count(self):
        task = surface.parse("t 1\ntask f(x: int) returns (r: seq<bool>)\n ensures true\n{\n r := [true];\n}\n")
        entry = {"fn": "f", "rec": {"code": "def f(x): return [True]"},
                 "points": [{"args": [("int", 0)], "expected": (tv.kind_of({"seq": "bool"}), [True])}]}
        with patch.object(tv, "mutations", return_value=[(1,)]):
            got = spec_check.check_task(task, entry, 1, random.Random(1))
        self.assertNotIn("completeness", got)

    def test_dev_grades_keep_the_declared_value_in_tests_json(self):
        task = surface.parse("t 1\ntask f(s: set) returns (r: set)\n{\n r := s;\n}\n")
        entry = answer.entry_of("Keep a set", ["assert f({1, 2}) == {1, 2}"], typed=True)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "tasks").mkdir()
            (root / "tasks/f.json").write_text(json.dumps(task))
            (root / "extract.json").write_text(json.dumps({"1": {"stage": "task", "name": "f"}}))
            with patch.object(se, "extract_tag", return_value=0):
                pick_stopping_step.score_tag(root, [1], {1: entry})
            report = (root / "tests.json").read_text()
            self.assertNotIsInstance(json.loads(report)["1"]["points"][0]["got"], list)
            self.assertEqual(tv.loads(report)["1"]["points"][0]["got"], frozenset({1, 2}))

    def test_cyclic_result_keeps_the_rest_of_the_evidence(self):
        cyclic = []
        cyclic.append(cyclic)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "rows"
            rl_reward.RewardCache(path).put("a", {"witness": cyclic, "draws": 17}, None)
            signals = rl_reward.RewardCache(path).get("a")["signals"]
        self.assertIn("cyclic", str(signals["witness"]))
        self.assertEqual(signals["draws"], 17)

    @unittest.skipUnless(py_sandbox.available(), "the oracle runs in the Python sandbox")
    def test_sandbox_carries_the_same_nested_value_as_the_evidence_file(self):
        value = {(1,): {1 << 18000, 5}, ("tuple",): frozenset({"x"})}
        with py_sandbox.Session("def f(x): return x" + tv.wrapper("f"), tv.LITERAL_CALL) as session:
            got = tv.decode(session.call(tv.encode([value])))
        self.assertEqual(type(got), dict)
        self.assertIsInstance(got[("tuple",)], frozenset)
        self.assertEqual(got, value)

    def test_unreadable_example_is_counted_with_its_reason(self):
        task = surface.parse("t 1\ntask f(x: int) returns (r: seq<seq>)\n ensures true\n{\n r := [];\n}\n")
        point = {"args": [("int", 1)], "expected": ("seq-of-seq", -1)}
        record = spec_check.check_points(task, {"points": [point]})
        self.assertEqual(record["points_skipped"], {"reference result has no t value": 1})
        self.assertEqual(record["points_held"], 0)
