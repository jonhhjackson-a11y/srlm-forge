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

Also reported, never deciding: SAFE's two scores on the question's own tests
(t/spec_quality.py) and the lazy-program exploit (AlphaVerus, arXiv:2412.06176;
spec_check.exploit).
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

MIN_DRAWS = 10
MIN_COMPLETENESS = 0.6
# INVENTED: no published number for this one. A task may state a real precondition (n >= 0, a
# non-empty list) that excludes some drawn inputs the Python happens to answer, so the floor
# cannot be 1; a `requires` that admits little more than the question's own examples must not
# pass on the few draws that land inside it. Half is the floor; what it costs in right answers
# is measured (t/PREDICT-2026-10-01-gate-without-reference.md).
MIN_DOMAIN = 0.5
DRAWS = 100
# 2026-10-05: the same three demands on inputs larger than the question's examples (spec_check.draw_beyond). A
# specification that spells out the cases up to the size the ordinary draws reach and says nothing after them passed
# every one of those draws; found the first time a larger model wrote the specification. The larger draws count once
# at least spec_check.MIN_LARGER of them fall inside the `requires`; a Python that answers none of them leaves it unmeasured.
BEYOND_DRAWS = 60


def python_oracle(session: py_sandbox.Session):
    """The sandboxed function as spec_check.check_task calls a reference: a value, an exception
    for an input it refuses, spec_check.Timeout when it does not finish, and a value `to_t`
    rejects (so the draw is skipped, as for a reference returning a set) when the result has no
    JSON form."""
    def call(*args):
        try:
            return session.call(list(args))
        except py_sandbox.CallTimeout:
            raise spec_check.Timeout() from None
        except py_sandbox.Unrepresentable:
            return {}                                           # to_t raises TypeError: "no t value"
    return call


def literal_oracle(session: py_sandbox.Session):
    """`python_oracle` for a question whose values the reader typed (t/typed_values.py): the session holds the
    function behind `typed_values.wrapper`, the arguments cross as one literal's text and the result comes back as
    its literal, so a tuple, a set, a dict with int keys and None arrive as themselves. A result with no literal is
    `typed_values.NO_VALUE`, which no type reads: the draw is skipped, as python_oracle's {} is."""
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


def domain(result: dict) -> float | None:
    """Of the drawn inputs the Python answered with a value t can hold, the share the task's
    `requires` admits."""
    inside, outside = result.get("draws", 0), result.get("outside_requires", 0)
    return inside / (inside + outside) if inside + outside else None


def passes(result: dict) -> bool:
    """The rule: agrees on at least MIN_DRAWS draws; the `requires` admits at least MIN_DOMAIN of
    the drawn inputs the Python answers; and of the mutants judged at least MIN_COMPLETENESS are
    rejected; a result where no mutant could be judged fails too, because nothing then shows that the
    specification pins the answer down."""
    if result.get("status") != "agrees" or result.get("draws", 0) < MIN_DRAWS:
        return False
    if domain(result) < MIN_DOMAIN:
        return False
    return spec_check.pins_down(result, MIN_COMPLETENESS)


def reason(result: dict) -> str:
    if passes(result):
        return "passes"
    if result.get("status") == "agrees":
        if result.get("draws", 0) < MIN_DRAWS:
            return "too few draws inside the requires"
        if domain(result) < MIN_DOMAIN:
            return "the requires excludes most drawn inputs"
        if spec_check.no_wrong_answer_judged(result):
            return "no wrong answer could be judged against the specification"
        return "weak specification"
    if result.get("status") == "disagrees":
        return "the specification is false at the Python's answer"
    return str(result.get("status") or "not checked")


_KEEP = ("status", "draws", "outside_requires", "completeness", "mutants_rejected", "mutants_accepted", "skipped", "args",
         "reference_said", "ensures", "weak_witness")


def beyond_reason(larger: dict, ordinary: dict | None = None) -> str | None:
    """spec_check.larger_reason in the gate's words: the answer beside the specification is a Python solution."""
    why = spec_check.larger_reason(larger, MIN_COMPLETENESS, ordinary)
    return why.replace("the solution's answer", "the Python's answer") if why else None


def judge(task: dict, entry: dict, code: str | None, seed: int = 1, n: int = DRAWS, beyond: int = BEYOND_DRAWS, evidence=None) -> dict:
    """One answer: {"passes", "why", the check's result, the reported scores}. `code` is the
    model's own Python for the question, already known to pass the question's tests, or None.
    A specification that passes is then held to the same demands on `beyond` larger inputs (0: not asked)."""
    out = {"tests": spec_quality.scores(task, entry), "exploit": spec_check.exploit(task, entry).get("exploited_by")}
    if code is None:
        return dict(out, passes=False, why="no test-passing Python beside it")
    larger = None
    try:
        session, oracle = _session(code, entry)
        with session:
            if evidence is not None:
                oracle = evidence.oracle(oracle)
            drawer = evidence.drawer(spec_check.draw) if evidence is not None else None
            result = spec_check.check_task(task, entry, n, random.Random(seed), oracle=oracle, drawer=drawer)
            if beyond and passes(result):
                drawer = evidence.drawer(spec_check.beyond_drawer(len(task["params"]))) if evidence is not None else None
                larger = spec_check.larger_inputs(task, entry, seed, beyond, oracle, drawer=drawer)
    except py_sandbox.LoadError as e:
        return dict(out, passes=False, why=f"the Python does not load: {e}"[:160])
    except Exception as e:                                      # noqa: BLE001
        return dict(out, passes=False, why=f"the check raised {type(e).__name__}: {e}"[:160])
    out = dict(out, passes=passes(result), why=reason(result), agreement={k: result[k] for k in _KEEP if k in result})
    if larger is not None:
        out["larger"] = {k: larger[k] for k in (*_KEEP, "requires_caps_size") if k in larger}
        why = beyond_reason(larger, result)
        if why:
            out.update(passes=False, why=why)
    return out


def judge_all(task: dict, entry: dict, code: str | None, others: list[str], seed: int = 1, n: int = DRAWS) -> dict:
    """`judge` against `code`, then the same check against each of `others` (further test-passing Python
    solutions, sampled): the answer passes only if no other solution finds its specification false.
    ClarifyGPT's code consistency check (arXiv:2310.10996): solutions that pass the same tests and answer
    an input differently read the question differently, so the question is ambiguous and the answer is
    refused with that input and both answers, the test that would settle it. Only disagreement counts
    against the answer; an extra solution's own domain or a weak check is the primary check's business."""
    out = judge(task, entry, code, seed, n)
    if not out["passes"]:
        return out
    for k, other in enumerate(o for o in others if o != code):
        r = judge(task, entry, other, seed, n)
        if (r.get("agreement") or {}).get("status") == "disagrees":
            a = r["agreement"]
            return dict(out, passes=False, why="the Python solutions read the question differently",
                        ambiguous={"args": a.get("args"), "another_solution_said": a.get("reference_said"),
                                   "solution": k + 1})
    return dict(out, solutions_agreeing=1 + len([o for o in others if o != code]))


def load_python(path: Path) -> dict[str, str]:
    """problem id -> the Python kept for it (rows {"task_id", "code"}; the last row for an id wins)."""
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            if row.get("code"):
                out[str(row["task_id"])] = row["code"]
    return out


# The fields loop_dataset.positive_rejection reads at the TOP level of a sample's
# spec-check result. judge() nests the check result under "agreement"; this promotes
# the ones the consumer reads.
_LOOP_DATASET_FIELDS = ("status", "draws", "points_held", "points_failed", "over_constrained")


def promote_for_loop_dataset(v: dict, task_id: int, pool: str) -> dict:
    """Make judge()'s record consumable by loop_dataset.positive_rejection.

    loop_dataset reads status/draws/points_*/over_constrained plus task_id and pool at the
    TOP level (and matches on task_sha256), while judge() nests the check result under
    "agreement". Promote those fields and add task_id/pool so spec_gate --json feeds
    loop_dataset's --from-samples spec gate with no separate flatten step; the nested
    "agreement" is left in place for the report's other readers. Mutates and returns v.
    """
    v["task_id"] = int(task_id)
    v["pool"] = pool
    agreement = v.get("agreement") or {}
    for f in _LOOP_DATASET_FIELDS:
        if f in agreement:
            v[f] = agreement[f]
    return v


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
        a.json.write_text(json.dumps({"results": out}, indent=1) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":                                      # pragma: no cover
    raise SystemExit(main())
