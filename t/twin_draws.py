#!/usr/bin/env python3
"""t/twin_draws.py -- is a lifted program a gated pool problem's twin? Asked on drawn inputs (2026-09-26).

The lift's twin gate (t/lift_corpora.py twin_of) refused a lifted program as the behavioural twin of a
gated pool problem (held-out, dev split, same-task exclusion) when the program passed every one of that
problem's test points. Those problems carry one to three points, so the gate refused coincidences as
well: on the lift of 2026-09-26, 179 programs were refused this way, and single gated problems (202415,
350, 202551, 565) each "twinned" 9 to 13 unrelated programs.

This file asks the question the points cannot answer. A candidate (the program passes every point of
problem P) is run against P's reference solution on DRAWS inputs drawn like P's first point, with
t/spec_check.py's draw() seeded per problem (behavioural_decontam.draws_for), the same inputs the
project's behavioural rule of 2026-09-25 uses. The program is P's twin unless the two answer at least
NEAR_TWIN_FRACTION (10%) of the drawn inputs both answer differently; fewer differences make it a near
twin, still refused (see NEAR_TWIN_FRACTION). That is differential testing against the
ground truth on generated inputs "structurally similar to the seeds", which EvalPlus (Liu et al.,
https://ar5iv.labs.arxiv.org/html/2305.01210) showed catches programs a benchmark's few tests pass
("a logically flawed solution can still pass all simple tests"); research receipt 8de65a1ec350.

What counts, stated rather than implied:
- An input either side does not answer is dropped, never a difference: the program's requires excludes
  it, the interpreter finds it undefined or runs out of budget, or the reference raises, times out,
  runs out of recursion or memory. EvalPlus filters inputs outside the ground truth's precondition for
  the same reason: "ill-formed inputs can incur undefined behaviors ... false-positives".
- Both answers are read at the task's declared return type. A one-character string represents its code
  point at int and a one-element sequence at seq. A whole-number float can represent an int. A bool
  has its own type. An answer with no reading at the declared type drops the draw.
- A drawn string whose code point render() would clamp is dropped: the reference would be asked another
  question than the program.
- The gate stays conservative the other way: a reference that does not load, a kind no draw can
  produce, or no draw both sides answer keeps the program P's twin.

What the rule cannot see: draws follow the example's shape (a non-negative example draws non-negative),
so a program that differs from P only outside that shape stays P's twin, which errs on the side of the
gate; and a reference wrong on some input outside its own tests (EvalPlus found over 10% of HumanEval's
ground truths wrong) can clear a program that answers that input correctly. Every verdict keeps its
counts and the first differing input, so a clearance on one input among many is there to be read.
"""
from __future__ import annotations

import sys
import copy
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import typed_values
import behavioural_decontam as bd                                # noqa: E402
import spec_experiment as se                                     # noqa: E402

DRAWS = 100                                   # inputs per candidate problem, all shaped like its first point
SEED = "lift-twin-2026-09-26"                 # draws seeded by problem alone: every program meets the same inputs
SOURCES = ("https://ar5iv.labs.arxiv.org/html/2305.01210",
           "https://raw.githubusercontent.com/evalplus/evalplus/master/evalplus/eval/__init__.py")
RULE = ("a lifted program that passes every test point of a gated pool problem is that problem's twin unless, "
        f"on {DRAWS} inputs drawn like the problem's first point (spec_check.draw, seeded per problem), the program "
        "and the problem's reference answer at least 10% of the inputs both answer differently (fewer is a near twin), "
        "the reference's answer read as a value "
        "of the program's own type; an input either side does not answer, or whose answer has no such reading, is "
        "dropped; a reference that does not load, a kind no draw can produce, or no input both answer keeps the "
        "program the twin; a program is admitted only when it is the twin of no gated problem")
VERDICTS = ("differs", "near twin", "agrees", "no draw answered by both", "no reference", "cannot draw")
# A clearance needs differences on at least this share of the draws both sides answer.
# Training on "semantic duplicates", equivalent or near-equivalent content, raises scores on
# the duplicated items and on other held-out items alike (Spiesberger et al., "Soft
# Contamination Means Benchmarks Test Shallow Generalization", arXiv:2602.12413, receipt
# 199fd916242f); a program that computes a held-out problem's function everywhere but at a
# few edge-case inputs is such a duplicate. The paper gives no line; 10% is ours: on the lift
# of 2026-09-26 it separates 8 thin clearances (1 to 9 differing draws, e.g. a binary search
# differing only on duplicate keys) from 71 that differ on 14% of their draws or more.
NEAR_TWIN_FRACTION = 0.10
MAX_CODE_POINT = 0x10FFFF


def answer_form(value):
    """Keep a snapshot of the Python literal for a later comparison at the task's type."""
    if isinstance(value, (tuple, list)):
        return tuple(answer_form(item) for item in value)
    return copy.deepcopy(value)


def read_answer(form, task):
    """Read an oracle answer at the declared return type, including empty collections."""
    try:
        return se.result_value(task, form)
    except typed_values.Unreadable:
        return None


def faithful(value, shape) -> bool:
    """Whether behavioural_decontam.render hands the reference this very t value. render clamps a code
    point outside 0..0x10FFFF into range, which would ask the reference another question than the
    program is asked; such a draw is dropped."""
    if shape == ("str",):
        points = value if isinstance(value, (list, tuple)) else [value]
        return all(isinstance(c, int) and not isinstance(c, bool) and 0 <= c <= MAX_CODE_POINT for c in points)
    if shape is None or shape == ("scalar",) or not isinstance(value, (list, tuple)):
        return True
    return all(faithful(x, shape[1]) for x in value)


def program_answer(task: dict, kinds: list, args: list, point: dict) -> tuple:
    """("ok", the program's answer) or (why it gave none,). The program runs through spec_experiment.run_point,
    the function its test points ran through: its requires excluding the input, a read outside a
    sequence, the interpreter's budget and a crash are its own verdicts; an arithmetic or memory error the
    interpreter does not name is a crash too. The example supplies the character marks for the drawn call."""
    try:
        result = se.evaluate_point(task, dict(point, args=list(zip(kinds, args))))
    except (ArithmeticError, MemoryError) as error:
        return (f"crash: {type(error).__name__}",)
    if result["verdict"] in ("pass", "fail"):
        return ("ok", result["got"])
    return (result["verdict"],)


def runner(pool: dict, hung_path: Path | None = None) -> bd.Runner:
    """A reference runner for the twin check: behavioural_decontam's (a CPU timeout per call, a budget per
    reference, answers cached per input), keeping each answer as given. A reference that swallowed its
    timeout makes the process exit (behavioural_decontam._wall_backstop, exit status 70) after naming it
    in hung_path; the next run refuses that reference by name, so its candidates stay twins."""
    refuse = bd.read_hung(hung_path) if hung_path else {}
    bd._TIMER["hung_path"] = str(hung_path) if hung_path else None
    return bd.Runner(pool, refuse=refuse, read=answer_form)


def draw_check(task: dict, tid: int, entry: dict, reference_runner: bd.Runner, n: int = DRAWS,
               seed: str = SEED) -> dict:
    """The program against pool problem tid's reference on n inputs drawn like that problem's first point.

    Returns the counts, the verdict (one of VERDICTS), `twin` (whether this problem still refuses the
    program), `why` when the check could not run, and `witness`, the first input both answered
    differently."""
    check = {"problem": int(tid), "draws": 0, "answered_by_both": 0, "agreed": 0, "differed": 0,
             "program_silent": 0, "reference_silent": 0, "no_t_reading": 0, "unfaithful": 0}
    if reference_runner.reference(tid) is None:
        return _decided(check, "no reference", reference_runner.why_not_run(tid))
    kinds = [k for k, _v in entry["points"][0]["args"]]
    draws = bd.draws_for(tid, entry, n=n, seed=seed)
    if draws is None:
        return _decided(check, "cannot draw", f"spec_check.draw has no draw for the kinds {kinds}")
    point = entry["points"][0]
    shapes = reference_runner.shapes[tid]
    for args in draws:
        check["draws"] += 1
        if not all(faithful(a, s) for a, s in zip(args, shapes)):
            check["unfaithful"] += 1
            continue
        mine = program_answer(task, kinds, args, point)
        if mine[0] != "ok":
            check["no_t_reading" if mine[0] == "type" else "program_silent"] += 1
            continue
        theirs = reference_runner.call(tid, args)
        if theirs[0] != "ok":
            check["reference_silent"] += 1
            continue
        reading = read_answer(theirs[1], task)
        if reading is None:
            check["no_t_reading"] += 1
            continue
        check["answered_by_both"] += 1
        if typed_values.same_value(reading, mine[1]):
            check["agreed"] += 1
            continue
        check["differed"] += 1
        if "witness" not in check:
            check["witness"] = {"input": bd._brief(list(args)), "program": bd._brief(mine[1]),
                                "reference": bd._brief(theirs[1])}
    if check["differed"]:
        fraction = check["differed"] / check["answered_by_both"]
        check["differ_fraction"] = round(fraction, 4)
        if fraction < NEAR_TWIN_FRACTION:
            return _decided(check, "near twin",
                            f"differs on {check['differed']} of {check['answered_by_both']} draws both answer, under "
                            f"{NEAR_TWIN_FRACTION:.0%}: the same function except at edge cases, a near-equivalent "
                            f"semantic duplicate (arXiv:2602.12413)")
        return _decided(check, "differs")
    if check["answered_by_both"]:
        return _decided(check, "agrees")
    return _decided(check, "no draw answered by both", reference_runner.why_not_run(tid))


def _decided(check: dict, verdict: str, why: str | None = None) -> dict:
    check["verdict"] = verdict
    check["twin"] = verdict != "differs"
    if why:
        check["why"] = why
    return check
