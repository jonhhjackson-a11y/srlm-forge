"""The scorecard reports the evidence behind each population's post-completeness rate."""
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))

import spec_scorecard as card


class PostCompleteness(unittest.TestCase):
    def report(self, cases):
        """Run the CLI on a graded population with known reference and lazy-program results."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            directory = root / "out" / "spec-experiment" / "arm"
            tasks = directory / "tasks"
            tasks.mkdir(parents=True)
            base_task = card.harness.load(card.HERE / "tasks" / "abs.t")
            table = ["| task | " + " | ".join(card.spec_check.KERNELS) + " |"]
            tests = {}
            pool = {}
            for tid, (reference, exploit) in enumerate(cases, 1):
                name = f"mbpp_{tid}__abs"
                pool[tid] = {"reference": reference, "exploit": exploit}
                tests[str(tid)] = {"name": name, "overall": "pass"}
                (tasks / f"{name}.json").write_text(json.dumps(dict(base_task, name=name)))
                table.append(f"| {name} | " + " | ".join(["verified / refuted"] * 7) + " |")
            (directory / "kernels.md").write_text("\n".join(table))
            (directory / "tests.json").write_text(json.dumps(tests))
            (directory / "extract.json").write_text("{}")
            path = root / "report.json"
            stdout = io.StringIO()
            points = {"points_held": 1, "points_failed": 0, "points_excluded": 0}
            with (patch.object(card, "HERE", root), patch.object(card.se, "pool", return_value=pool),
                  patch.object(card.spec_check, "check_points", return_value=points),
                  patch.object(card.spec_check, "check_task", side_effect=lambda t, e, n, rnd: e["reference"]),
                  patch.object(card.spec_check, "exploit", side_effect=lambda t, e: {"exploited_by": e["exploit"]}),
                  patch.object(sys, "argv", ["spec_scorecard", "--tag", "arm", "--out", str(path)]),
                  redirect_stdout(stdout)):
                card.main()
            return json.loads(path.read_text())[0]["populations"]["clean"], stdout.getvalue()

    def test_unknown_comparisons_have_no_rate(self):
        q, printed = self.report([({"status": "no reference"}, None),
                                  ({"status": "cannot draw ['int']"}, None),
                                  ({"status": "agrees", "draws": 5}, None)])
        self.assertIsNone(q["post_completeness"])
        self.assertEqual(q["post_completeness_n"], 0)
        self.assertEqual(q["post_completeness_unknown"], 3)
        self.assertRegex(printed, r"n/a/0\s+3\b")

    def test_only_measured_answers_enter_the_rate(self):
        q, printed = self.report([
            ({"status": "agrees", "draws": 5, "weak": True, "completeness": 0.6}, None),
            ({"status": "agrees", "draws": 5, "completeness": 1.0, "cross_completeness": 0.59}, None),
            ({"status": "disagrees"}, None),
            ({"status": "no reference"}, "return zero"),
            ({}, None),
        ])
        self.assertEqual(q["post_completeness"], 0.25)
        self.assertEqual(q["post_completeness_n"], 4)
        self.assertEqual(q["post_completeness_unknown"], 1)
        self.assertRegex(printed, r"0\.250/4\s+1\b")
