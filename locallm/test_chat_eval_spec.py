"""chat_eval.spec_agreement (2026-09-29): a dev answer's specification against the problem's
own solution on drawn inputs, the held-out scorer's step-8 check brought to the dev split.
A parity program agrees with an is-odd problem and disagrees with a problem whose solution
is not parity even when both shown examples happen to agree; no program and an unparseable
program are the check's own refusals, never counted. No torch, no kernel."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "t"))

import chat_eval  # noqa: E402

PARITY = "t 1\ntask f(n: int) returns (r: bool)\n  ensures r == (n % 2 == 1)\n{\n  r := n % 2 == 1;\n}"


def _entry(code: str) -> dict:
    return {"fn": "f", "rec": {"task_id": 1, "text": "x", "code": code, "test_list": ["assert f(5) == True", "assert f(10) == False"]},
            "points": [{"ok": True, "fn": "f", "args": [("int", 5)], "expected": ("bool", True)},
                       {"ok": True, "fn": "f", "args": [("int", 10)], "expected": ("bool", False)}]}


class SpecAgreement(unittest.TestCase):
    def test_rescored_dev_specification_buckets_sum_to_examples_passing(self):
        import loop_filter
        import rl_reward
        import spec_experiment as se

        correct = _entry("def f(n): return n % 2 == 1")
        differs = _entry("def f(n): return n % 4 != 2")
        pool = {1: correct, 2: differs, 3: correct, 4: correct}
        weak = PARITY.replace("ensures r == (n % 2 == 1)", "ensures true")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "split").write_text(json.dumps({"eval_ids": []}))
            (root / "old.json").write_text(json.dumps({"model": "fixture", "max_tokens": 64}))
            rows = [dict.fromkeys(chat_eval.GOT_KEYS, 0) | {"program": prog, "task_id": tid,
                    "set": "dev", "calls": [], "tool_verdicts": []}
                    for tid, prog in enumerate((PARITY, PARITY, weak, ""), 1)]
            (root / "old.rows.jsonl").write_text("".join(json.dumps(row) + "\n" for row in rows))
            modules = {"checkpoint": SimpleNamespace(load_checkpoint=None), "engine": SimpleNamespace(Engine=None),
                       "chat": SimpleNamespace()}
            with (patch.dict(sys.modules, modules), patch.object(loop_filter, "r12_dev_ids", return_value=list(pool)),
                  patch.object(se, "pool", return_value=pool), patch.object(rl_reward, "local_signals", return_value={})):
                chat_eval.main(["--dev", "4", "--model", "fixture", "--rescore", str(root / "old.rows.jsonl"),
                                "--split", str(root / "split"), "--out", str(root / "report.json")])
            report = json.loads((root / "report.json").read_text())["dev"]
            evidence = [json.loads(line)["spec"] for line in (root / "report.rows.jsonl").read_text().splitlines()]
        self.assertEqual((evidence[2]["status"], evidence[2]["admitted"]), ("agrees", False))
        buckets = [report[k] for k in ("spec_agrees", "examples_pass_spec_disagrees", "spec_unchecked")]
        self.assertEqual(sum(buckets), report["examples_all_pass"])
        self.assertEqual(buckets, [1, 1, 1])
        self.assertEqual(sum(report["tiers"].values()), report["asked"])

    def test_sampled_counts_match_the_recorded_draws(self):
        import loop_filter
        import rl_reward
        import spec_experiment as se

        weak = PARITY.replace("ensures r == (n % 2 == 1)", "ensures true")
        wrong = PARITY.replace("ensures r == (n % 2 == 1)", "ensures r == (n % 4 != 2)")
        draws = [dict.fromkeys(chat_eval.ROW_KEYS, 0) | {"program": program, "calls": [], "tool_verdicts": []}
                 for program in (PARITY, wrong, weak, "")]
        modules = {"checkpoint": SimpleNamespace(load_checkpoint=lambda *args: (None, None, None)),
                   "engine": SimpleNamespace(Engine=lambda *args, **kwargs: None),
                   "chat": SimpleNamespace(has_chat_tokens=lambda tok: True)}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "split").write_text(json.dumps({"eval_ids": []}))
            pool = {1: _entry("def f(n): return n % 2 == 1")}
            with (patch.dict(sys.modules, modules), patch.object(chat_eval, "ask_many", return_value=draws),
                  patch.object(loop_filter, "r12_dev_ids", return_value=list(pool)),
                  patch.object(se, "pool", return_value=pool), patch.object(rl_reward, "local_signals", return_value={})):
                chat_eval.main(["--dev", "1", "--model", "fixture", "--samples", "4",
                                "--split", str(root / "split"), "--out", str(root / "report.json")])
            report = json.loads((root / "report.json").read_text())["dev_sampled"]
            rows = [json.loads(line) for line in (root / "report.rows.jsonl").read_text().splitlines()]
        per_problem, = report["per_problem"]
        unchecked = sum(row["examples_all_pass"] and row["spec"].get("admitted") is not True
                        and row["spec"]["status"] != "disagrees" for row in rows)
        self.assertEqual(unchecked, 1)
        for totals in (per_problem, {k: report[k]["draws"] for k in chat_eval.SAMPLED}):
            self.assertEqual(totals["spec_agrees"] + totals["examples_pass_spec_disagrees"] + unchecked,
                             totals["examples_all_pass"])

    def test_boolean_prompt_example_round_trips_through_the_tool(self):
        import loop_locallm
        import t_tool

        entry = {"fn": "is_zero", "points": [{"args": [("int", 0)], "expected": ("bool", True)}]}
        prompt = loop_locallm.examples(entry)
        row, = t_tool.parse_examples(prompt)
        self.assertNotIn("error", row, prompt)
        self.assertEqual((row["fn"], row["args"]), ("is_zero", [0]))
        self.assertIs(row["expected"], True)

    def test_parity_agrees_with_is_odd(self):
        r = chat_eval.spec_agreement(PARITY, _entry("def f(n):\n    return n % 2 == 1"), n=100, seed=1)
        self.assertEqual(r["status"], "agrees", r)
        self.assertGreater(r["draws"], 0)

    def test_parity_disagrees_with_difference_of_squares_despite_the_shown_examples(self):
        # n is a difference of two squares iff n % 4 != 2: 5 and 10 agree with parity, 4 does not
        r = chat_eval.spec_agreement(PARITY, _entry("def f(n):\n    return n % 4 != 2"), n=200, seed=1)
        self.assertEqual(r["status"], "disagrees", r)
        self.assertIn("args", r)

    def test_refusals_are_named_not_counted(self):
        self.assertEqual(chat_eval.spec_agreement(None, _entry("def f(n):\n    return True"))["status"], "no program")
        self.assertEqual(chat_eval.spec_agreement("t 1\ntask f(", _entry("def f(n):\n    return True"))["status"], "parse")


if __name__ == "__main__":  # pragma: no cover
    unittest.main()
