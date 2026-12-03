#!/usr/bin/env python3
"""t/spec_gate.py -- the gate's specification stage when there is no reference solution (2026-10-01).

    python3 t/spec_gate.py --python PYTHON.jsonl [--pool v5] [--ids-file IDS] [--json OUT] TAG [TAG ...]

The provers say a program meets its specification. They do not say the specification is what the
question asked. In evaluation t/spec_check.py asks the problem's reference solution; a person
asking a question has none. Measured on the fine-tuned 4B's dev answers (2026-10-01): of 10
problems that pass their tests and a proof, 4 carry a specification that is right and complete,
4 a weak one, and 2 a different function that happens to fit the three tests.

Clover (arXiv:2310.17807) accepts generated code only when independently produced artifacts are
consistent, and compares code with code by their OUTPUTS ON A SET OF INPUTS (its doc2code and
anno-complete edges); it reports 87% of correct instances accepted and no adversarial incorrect
one. CodeT (arXiv:2207.10397) trusts a sample by its agreement with independent samples. The
second artifact here is a Python solution the model writes for the same question, kept only if
it passes the question's own tests in the sandbox (t/py_sandbox.py). Python is the language the
base model knows best, and it shares no text with the `t` answer.

The stage is the reference check itself with that Python in the reference's place
(spec_check.check_task(oracle=...)): on inputs drawn in the shapes of the question's own
examples, the specification must hold at the Python's output (at least MIN_DRAWS draws inside
the `requires`, which must admit at least MIN_DOMAIN of the drawn inputs the Python answers),
and it must reject at least MIN_COMPLETENESS of the mutated outputs (SAFE's floor for a usable
specification, arXiv:2410.15756 3.2). An answer with no test-passing Python
beside it is refused: nothing independent says its specification is the question's.

What differs from Clover: inputs are drawn, not shipped; no language model judges anything;
there is one second artifact, not five. Its stated limit holds here too: an edge case the
Python, the tests and the specification all miss is not detected.

The comparison replays the question's tests and requires every example to be admitted.
A lazy-program witness vetoes admission. SAFE's example scores are also reported.
"""
from __future__ import annotations

import argparse
import json
import random
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import harness                                                  # noqa: E402
import py_sandbox                                               # noqa: E402
import spec_check                                               # noqa: E402
import spec_experiment as se                                    # noqa: E402
import spec_quality                                             # noqa: E402
import typed_values                                             # noqa: E402

MIN_DRAWS = spec_check.MIN_DRAWS
MIN_COMPLETENESS = spec_check.MIN_COMPLETENESS
MIN_DOMAIN = spec_check.MIN_DOMAIN
domain = spec_check.domain
DRAWS = 100
# 2026-10-05: the same three demands on inputs larger than the question's examples (spec_check.draw_beyond). A
# specification that spells out the cases up to the size the ordinary draws reach and says nothing after them passed
# every one of those draws; found the first time a larger model wrote the specification. The larger draws count once
# at least spec_check.MIN_LARGER of them fall inside the `requires`; a Python that answers none of them leaves it unmeasured.
BEYOND_DRAWS = 60


def python_oracle(session: py_sandbox.Session):
    """Call the sandbox and mark results its JSON transport cannot represent."""
    def call(*args):
        try:
            return session.call(list(args))
        except py_sandbox.CallTimeout:
            raise spec_check.Timeout() from None
        except py_sandbox.Unrepresentable:
            return typed_values.NO_VALUE
    return call


def literal_oracle(session: py_sandbox.Session):
    """`python_oracle` for a question whose values the reader typed (t/typed_values.py): the session holds the
    function behind `typed_values.wrapper`, the arguments cross as one literal's text and the result comes back as
    its literal, so a tuple, a set, a dict with int keys and None arrive as themselves. A result with no literal is
    `typed_values.NO_VALUE`, which no type reads: the draw is skipped."""
    def call(*args):
        try:
            return typed_values.decode(session.call(typed_values.encode(list(args))))
        except py_sandbox.CallTimeout:
            raise spec_check.Timeout() from None
        except py_sandbox.Unrepresentable:
            return typed_values.NO_VALUE
    return call


def _session(code: str, entry: dict) -> tuple[py_sandbox.Session, object]:
    """The sandboxed function and the oracle that calls it: JSON for the kinds the plain reader reads, literal text
    for the kinds it typed."""
    if typed_values.entry_is_typed(entry):
        session = py_sandbox.Session(code + typed_values.wrapper(entry["fn"]), typed_values.LITERAL_CALL)
        return session, literal_oracle(session)
    session = py_sandbox.Session(code, entry["fn"])
    return session, python_oracle(session)


def beyond_reason(larger: dict, ordinary: dict | None = None) -> str | None:
    """Explain the larger-input result in terms of the independent Python."""
    why = spec_check.larger_reason(larger, MIN_COMPLETENESS, ordinary)
    return why.replace("the solution's answer", "the Python's answer") if why else None


def mutant_report(near: float | None, cross: float | None) -> str:
    """Describe only the mutant families that produced a measurement."""
    rates = [f"{100 * share:.0f}% of {family}" for share, family in
             ((near, "near-output mutants"), (cross, "wrong outputs from other inputs")) if share is not None]
    return "rejects " + " and ".join(rates) if rates else "has no measured mutant rejection rate"


def passes(result: dict) -> bool:
    """Does the independent comparison supply all the evidence for admission?"""
    return spec_check.admission(result) is None


def reason(result: dict) -> str:
    refusal = spec_check.admission(result)
    reasons = {
        None: "passes",
        "spec-not-agrees": ("the specification is false at the Python's answer"
                            if result.get("status") == "disagrees" else result.get("status") or "not checked"),
        "spec-no-valid-draws": "too few draws inside the requires",
        "spec-agrees-on-too-few-draws": "too few draws inside the requires",
        "spec-insufficient-domain": "the requires excludes most drawn inputs",
        "spec-no-wrong-answer-judged": "no wrong answer could be judged against the specification",
        "spec-too-weak": "weak specification",
        "spec-exploited": "weak specification",
        "spec-unchecked": result.get("status") or "not checked",
        "spec-reference-failed": "the reference does not reproduce its tests",
        "spec-domain-unmeasured": "too little evidence about the drawn domain",
        "spec-examples-unchecked": "some supplied examples could not be checked",
        "spec-examples-excluded": "the requires excludes a supplied example",
        "spec-contradicts-example": "the specification contradicts a supplied example",
        "spec-refuses-every-example": "the requires excludes every supplied example",
        "spec-larger-unmeasured": "too little comparison evidence on larger inputs",
    }
    return reasons.get(refusal, refusal).replace("the solution's answer", "the Python's answer")


def judge(task: dict, entry: dict, code: str | None, seed: int = 1, n: int = DRAWS, beyond: int = BEYOND_DRAWS, evidence=None) -> dict:
    """One answer: {"passes", "why", the check's result, the reported scores}. `code` is the
    model's own Python for the question, or None. The sandbox checks its supplied assertions.
    A specification that passes is then held to the same demands on `beyond` larger inputs (0: not asked)."""
    out = {"tests": spec_quality.scores(task, entry)}
    if code is None:
        return dict(out, passes=False, why="no test-passing Python beside it")
    try:
        asserts = entry.get("rec", {}).get("test_list")
        tested = py_sandbox.run_tests(code, asserts).get("all_pass") is True if asserts else None
        session, oracle = _session(code, entry)
        with session:
            result = spec_check.comparison(task, entry, n, random.Random(seed), oracle=oracle, tests_passed=tested,
                                           evidence=evidence)
            if beyond and passes(result):
                result["larger"] = spec_check.larger_inputs(task, entry, seed, beyond, oracle, evidence=evidence)
    except py_sandbox.LoadError as e:
        return dict(out, passes=False, why=f"the Python does not load: {e}"[:160])
    except Exception as e:
        return dict(out, passes=False, why=f"the check raised {type(e).__name__}: {e}"[:160])
    out.update(passes=passes(result), why=reason(result), agreement=result, exploit=result["exploited_by"])
    if "larger" in result:
        out["larger"] = result["larger"]
    return out


def judge_all(task: dict, entry: dict, code: str | None, others: list[str], seed: int = 1, n: int = DRAWS) -> dict:
    """`judge` against `code`, then the same check against each of `others` (further test-passing Python
    solutions, sampled): the answer passes only if no other solution finds its specification false.
    ClarifyGPT's code consistency check (arXiv:2310.10996): solutions that pass the same tests and answer
    an input differently read the question differently, so the question is ambiguous and the answer is
    refused with that input and both answers, the test that would settle it. An extra solution
    contributes an agreement only when its full check passes."""
    out = judge(task, entry, code, seed, n)
    if not out["passes"]:
        return out
    agreeing = 1
    for k, other in enumerate(o for o in others if o != code):
        r = judge(task, entry, other, seed, n)
        a = r.get("agreement") or {}
        larger = r.get("larger") or {}
        if larger.get("status") == "disagrees":
            a = larger
        if a.get("status") == "disagrees":
            return dict(out, passes=False, solutions_agreeing=agreeing, why="the Python solutions read the question differently",
                        ambiguous={"args": a.get("args"), "another_solution_said": a.get("reference_said"),
                                   "solution": k + 1})
        if r["passes"]:
            agreeing += 1
    return dict(out, solutions_agreeing=agreeing)


def load_python(path: Path) -> dict[str, str]:
    """problem id -> the Python kept for it (rows {"task_id", "code"}; the last row for an id wins)."""
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            if row.get("code"):
                out[str(row["task_id"])] = row["code"]
    return out


def promote_for_loop_dataset(v: dict, task_id: int, pool: str) -> dict:
    """Expose the checked inputs beside their task and pool identity for training consumers."""
    v["task_id"] = int(task_id)
    v["pool"] = pool
    v.update(v.get("agreement") or {})
    return v


def _plain_witness(value):
    """JSON object keys must be strings throughout a witness."""
    if isinstance(value, dict):
        return all(isinstance(k, str) and _plain_witness(v) for k, v in value.items())
    if isinstance(value, (list, tuple)):
        return all(_plain_witness(item) for item in value)
    return True


def export_result(record: dict) -> dict:
    """Keep gate measurements and identify witnesses the plain JSON report cannot carry."""
    out = dict(record)
    for key in ("agreement", "larger", "ambiguous"):
        if isinstance(out.get(key), dict):
            out[key] = export_result(out[key])
    for key in ("args", "reference_said", "another_solution_said", "domain_witness",
                "weak_witness", "cross_witness", "contradicts_example"):
        if key not in out:
            continue
        try:
            if _plain_witness(out[key]):
                json.dumps(out[key], allow_nan=False)
                continue
        except (TypeError, ValueError, OverflowError, RecursionError):
            pass
        del out[key]
        out[key + "_omitted"] = "witness cannot be represented in plain JSON"
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("tags", nargs="+")
    ap.add_argument("--python", type=Path, required=True, help="JSONL of {task_id, code}: the model's own tested Python")
    ap.add_argument("--pool", choices=se.POOL_VERSIONS, default="v5")
    ap.add_argument("--ids-file", type=Path)
    ap.add_argument("--only", choices=("tests-pass", "all"), default="tests-pass",
                    help="judge only answers that pass their problem's tests (default), or every task-stage answer")
    ap.add_argument("--json", type=Path)
    a = ap.parse_args(argv)
    pool = {str(k): v for k, v in se.pool(a.pool).items()}
    python = load_python(a.python)
    ids = {x for x in a.ids_file.read_text(encoding="utf-8").split()} if a.ids_file else None
    out, tally = {}, Counter()
    for tag in a.tags:
        d = se.OUT_ROOT / se.model_tag(tag)
        try:
            tests = json.loads((d / "tests.json").read_text(encoding="utf-8"))
        except OSError:
            continue
        for tid, t in sorted(tests.items(), key=lambda kv: int(kv[0])):
            if tid not in pool or (ids is not None and tid not in ids):
                continue
            if a.only == "tests-pass" and t.get("overall") != "pass":
                continue
            path = d / "tasks" / f"{t['name']}.json"
            if not path.exists():
                continue
            task = harness.load(path)
            v = judge(task, pool[tid], python.get(tid))
            v["task_sha256"] = spec_check.task_sha256(task)
            out[f"{tag}/{t['name']}"] = promote_for_loop_dataset(v, int(tid), a.pool)
            tally[v["why"] if not v["passes"] else "passes"] += 1
    print(f"spec_gate: {sum(tally.values())} answers judged: " + ", ".join(f"{v} {k}" for k, v in tally.most_common()))
    if a.json:
        a.json.write_text(json.dumps({"results": {key: export_result(v) for key, v in out.items()}}, indent=1) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":                                      # pragma: no cover
    raise SystemExit(main())
