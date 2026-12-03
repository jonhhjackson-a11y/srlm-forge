"""The repair-trace row builder's witness phrasing and pairing rules (t/recipes/v10_repair_rows.py).
Source: arXiv:2507.02778 (error-correction traces as training data)."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "recipes"))
import v10_repair_rows as v10  # noqa: E402


class WitnessTest(unittest.TestCase):
    def test_a_disagreement_names_the_input_and_the_right_answer(self):
        w = v10.reference_witness({"status": "disagrees", "args": [3, 4], "reference_said": 7})
        self.assertEqual(len(w), 1)
        self.assertIn("[3, 4]", w[0]) and self.assertIn("answers 7", w[0])

    def test_an_unmeasured_comparison_supplies_no_repair_witness(self):
        for result in ({}, {"status": "no reference"}, {"status": "agrees", "draws": 3},
                       {"status": "agrees", "draws": 3, "completeness": 1.0}):
            with self.subTest(result=result):
                self.assertEqual(v10.reference_witness(result), [])

    def test_cross_completeness_can_supply_the_measured_repair_witness(self):
        result = {"status": "agrees", "completeness": 1.0, "cross_completeness": 0.5}
        self.assertEqual(v10.reference_witness(result),
                         ["the specification accepts 50% of wrong results drawn from other inputs"])

    def test_unmeasured_duplicate_leaves_the_measured_witness_available(self):
        from test_rl_reward import ADD_ONE, ENTRY

        task = v10.surface.parse(v10.se.find_block(ADD_ONE))
        loose = v10.surface.parse(v10.se.find_block(ADD_ONE.replace("ensures r == x + 1", "ensures r > x")))
        kept = [{"task_id": 1, "tasks": [task]}]
        dropped = [{"task_id": 1, "task": loose, "reference": reference}
                   for reference in ({"status": "no reference"}, {"status": "agrees", "completeness": 0.5})]
        entry = dict(ENTRY, rec=dict(ENTRY["rec"], test_list=["assert inc(1) == 2"]))
        rows, counts = v10.build([], kept, dropped, {1: entry})
        self.assertEqual(len(rows), 1)
        self.assertIn("accepts 50%", rows[0]["prompt"][-1]["content"])
        self.assertEqual(counts["no witness"], 1)

    def test_a_weak_spec_names_the_wrong_result_it_accepts(self):
        w = v10.reference_witness({"status": "agrees", "completeness": 0.5,
                                   "weak_witness": {"args": [1], "reference_said": 2, "also_accepts": 3}})
        self.assertIn("also accepts the wrong result 3", w[0])

    def test_a_weak_spec_without_a_stored_witness_states_the_share(self):
        w = v10.reference_witness({"status": "agrees", "completeness": 0.75})
        self.assertIn("25%", w[0])


if __name__ == "__main__":
    unittest.main()
