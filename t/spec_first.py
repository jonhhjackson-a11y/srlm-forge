#!/usr/bin/env python3
"""t/spec_first.py -- the specification first, the proof second (2026-10-01).

    ~/.venv-t/bin/python t/spec_first.py --model DIR --from-samples TAG [TAG ...] --tag OUT \\
        --ids-file ids.txt [--per-problem 3] [--samples 2]

SAFE synthesizes specifications and proofs in two stages (arXiv:2410.15756, 3.2 and 3.3): a
specification is kept when it holds on at least 80% of the problem's test cases and rejects at
least 60% of mutated ones, up to three a function, and proofs are then written for the kept
specifications. Registered here as an arm in t/PREDICT-2026-10-01-several-answers.md.

Stage 1 needs no model. Every well-formed task among a problem's one-shot answers (the answer
sets named by --from-samples, already extracted) gives up its body and its lemmas, and what is
left is scored on the problem's own tests by t/spec_quality.py. The kept ones are deduplicated
with the task's name erased and ordered most complete first.

Stage 2 asks the student each kept specification as a specification-given question, in the words
t/student_rows.py trained it on: once greedy, then --samples times at temperature 0.7. An answer
is taken when it parses, carries the given specification unchanged (t/spec_given.kept), is well
formed and passes the problem's tests. The first taken answer is the problem's, and the answer
set OUT holds one record per answered problem in t/spec_experiment.py's layout, so extract, tests,
the kernels, the reference check and the scorers read it as any other.

OUT/spec_first.json records, per problem, what was scored, kept, asked and taken.
"""
from __future__ import annotations

import argparse
import copy
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import re                                                       # noqa: E402

import fuzz_lower                                               # noqa: E402
import harness                                                  # noqa: E402
import loop_dataset                                             # noqa: E402
import py_sandbox                                               # noqa: E402
import typed_values
import spec_experiment as se                                    # noqa: E402
import spec_first_rows                                          # noqa: E402
import spec_given                                               # noqa: E402
import spec_quality                                             # noqa: E402
import student_rows                                             # noqa: E402
import surface                                                  # noqa: E402

TEMPERATURE, TOP_P = 0.7, 0.95
_PYTHON = re.compile(r"```(?:python|py)\s*\n(.*?)```", re.S)


def python_of(reply: str) -> str | None:
    """The first fenced python block of a reply, or None."""
    m = _PYTHON.search(reply or "")
    return m.group(1) if m and m.group(1).strip() else None


PYTHON_REPAIR_ASK = ("These tests fail:\n{witnesses}\n\nFix the function `{fn}` so that every test passes. Reply with "
                     "one fenced python block and nothing else.")


def python_witnesses(code: str | None, result: dict | None, asserts: list[str]) -> list[str]:
    """What the sandbox found in a failed Python reply, as sentences the student can act on: the first two failing
    asserts with their verdicts, or that the code does not load, times out, or has no fenced block (Self-Debugging
    arXiv:2304.05128 and Reflexion arXiv:2303.11366 feed exactly this back; t/PREDICT-2026-10-21-python-repair.md)."""
    if code is None:
        return ["the reply has no fenced python block"]
    status = (result or {}).get("status")
    if status == "load-error":
        return [f"the code does not load: {result.get('why')}"[:240]]
    if status == "timeout":
        return ["the tests time out"]
    if status == "ran":
        failing = [f"`{a}`: {v}"[:240] for a, v in zip(asserts, result.get("verdicts", [])) if v != "pass"]
        return failing[:2] or ["a test fails"]
    return [f"the tests could not run: {(result or {}).get('why', status)}"[:240]]


def repair_python_question(entry: dict, reply: str, witnesses: list[str]) -> list[dict]:
    """The Python question, the student's failed reply, and one more user turn with the sandbox's finding."""
    lines = "\n".join(f"- {w}" for w in witnesses)
    return spec_first_rows.python_question(entry) + [
        {"role": "assistant", "content": reply},
        {"role": "user", "content": PYTHON_REPAIR_ASK.format(witnesses=lines, fn=entry["fn"])}]


def written_python(decode, ids: list[str], P: dict, attempts: int, batch: int, max_new: int,
                   repair: bool = False) -> tuple[dict, dict]:
    """Step 0 of the --python route: (problem -> a Python solution the student wrote that passes the
    problem's tests in the sandbox, problem -> counts). One greedy attempt, then sampled ones. With `repair`
    the last attempt repairs the failed reply that passed the most tests instead of sampling afresh."""
    python, counts = {}, {t: {"python attempts": 0, "python": None} for t in ids}
    best: dict[str, tuple[int, str, dict | None, str | None]] = {}   # problem -> (passes, reply, result, code)
    if repair:
        for t in ids:
            counts[t].update({"python repair asks": 0, "python repaired": 0})
    for attempt in range(attempts):
        repairing = bool(repair and attempts >= 2 and attempt == attempts - 1)
        todo = [t for t in ids if t not in python]
        if repairing:
            todo = [t for t in todo if t in best]
        for start in range(0, len(todo), batch):
            chunk = todo[start:start + batch]
            if repairing:
                questions = [repair_python_question(P[t], best[t][1], python_witnesses(best[t][3], best[t][2],
                                                                                        P[t]["rec"]["test_list"]))
                             for t in chunk]
            else:
                questions = [spec_first_rows.python_question(P[t]) for t in chunk]
            replies = decode(questions, 0.0 if attempt == 0 else TEMPERATURE, attempt, chunk[0], max_new)
            for t, (text, _stopped, _ntok) in zip(chunk, replies):
                counts[t]["python attempts"] += 1
                if repairing:
                    counts[t]["python repair asks"] += 1
                code = python_of(text)
                if code is None:
                    if not repairing and t not in best:
                        best[t] = (-2, text, None, None)
                    continue
                out = py_sandbox.run_tests(code, P[t]["rec"]["test_list"])
                if out.get("all_pass"):
                    python[t] = code
                    counts[t]["python"] = attempt
                    if repairing:
                        counts[t]["python repaired"] = 1
                    continue
                passes = (sum(1 for v in out.get("verdicts", []) if v == "pass") if out.get("status") == "ran"
                          else -1)
                if not repairing and (t not in best or passes > best[t][0]):
                    best[t] = (passes, text, out, code)
    return python, counts


SAMPLE_TEMPERATURE = 0.8      # ClarifyGPT's sampling temperature for its code consistency check (arXiv:2310.10996)


def sampled_python(decode, ids: list[str], P: dict, samples: int, batch: int, max_new: int) -> dict:
    """problem -> every distinct sampled Python solution that passes the problem's tests in the sandbox:
    `samples` replies at SAMPLE_TEMPERATURE, the i-th with seed 1000 + i. ClarifyGPT (arXiv:2310.10996)
    samples several solutions and calls a requirement ambiguous when their outputs differ; t/spec_gate.py
    holds a specification to all of them (`judge_all`)."""
    out = {t: [] for t in ids}
    for i in range(samples):
        for start in range(0, len(ids), batch):
            chunk = ids[start:start + batch]
            replies = decode([spec_first_rows.python_question(P[t]) for t in chunk], SAMPLE_TEMPERATURE,
                             1000 + i, chunk[0], max_new)
            for t, (text, _stopped, _ntok) in zip(chunk, replies):
                code = python_of(text)
                if code is None or code in out[t]:
                    continue
                if py_sandbox.run_tests(code, P[t]["rec"]["test_list"]).get("all_pass"):
                    out[t].append(code)
    return out


def written_specifications(decode, python: dict, P: dict, samples: int, batch: int, max_new: int,
                           replies: dict | None = None) -> dict:
    """Step 1 of the --python route: problem -> [(label, task)] the student wrote from the problem,
    its tests and its own tested Python. They are scored with every other candidate afterwards.
    `replies`, when given, receives every reply as (label, text), parsed or not, for the repair turn."""
    out = {t: [] for t in python}
    ids = list(python)
    for attempt in range(samples + 1):
        for start in range(0, len(ids), batch):
            chunk = ids[start:start + batch]
            answers = decode([spec_first_rows.spec_question(P[t], python[t]) for t in chunk],
                             0.0 if attempt == 0 else TEMPERATURE, 100 + attempt, chunk[0], max_new)
            for t, (text, _stopped, _ntok) in zip(chunk, answers):
                if replies is not None:
                    replies.setdefault(t, []).append((f"written/{attempt}", text))
                block = se.find_block(text)
                if block is None:
                    continue
                try:
                    out[t].append((f"written/{attempt}", surface.parse(block)))
                except Exception:                               # noqa: BLE001
                    continue
    return out


REPAIR_ASK = ("This specification does not fit the tests:\n{witnesses}\n\nRewrite the specification of the t task "
              "named `{fn}` with {arity} parameter(s) of type(s) {kinds}, in the order the tests pass them, returning "
              "{ret}: every test must satisfy it, a wrong result must be rejected, and the body stays empty.")


def repair_question(entry: dict, code: str, reply: str, witnesses: list[str]) -> list[dict]:
    """The specification question, the student's candidate reply, and one more user turn carrying the
    interpreter's witnesses. ExVerus (arXiv:2603.25810) and AxDafny (arXiv:2606.32007) send the verifier's
    counterexample back for a repair; here the counterexample is the problem's own test, which the route
    already evaluated when it dropped the candidate (t/PREDICT-2026-10-21-repair-turn.md)."""
    arity, kinds, ret = se.signature_words(entry, surface=True)
    lines = "\n".join(f"- {w}" for w in witnesses)
    return spec_first_rows.spec_question(entry, code) + [
        {"role": "assistant", "content": reply},
        {"role": "user", "content": REPAIR_ASK.format(witnesses=lines, fn=entry["fn"], arity=arity, kinds=kinds,
                                                      ret=ret)}]


def best_candidate(written: list[tuple[str, dict]], scored: list[dict], replies: list[tuple[str, str]],
                   entry: dict) -> tuple[str, str, list[str]] | None:
    """(label, the student's reply, witnesses) of the candidate to repair: the scored candidate with the highest
    correctness, then completeness; else the last reply, with why it could not be scored or parsed. None when
    the student replied nothing."""
    if not replies:
        return None
    by_label = dict(replies)
    tasks = dict(written)
    ranked = [r for r in scored if "unscorable" not in r["scores"] and r["source"] in tasks and r["source"] in by_label]
    if ranked:
        best = max(ranked, key=lambda r: (r["scores"]["correctness"], r["scores"]["completeness"] or 0.0))
        spec = specification_of(tasks[best["source"]])
        return best["source"], by_label[best["source"]], spec_quality.witnesses(spec, entry)
    label, text = replies[-1]
    if label in tasks:
        return label, text, spec_quality.witnesses(specification_of(tasks[label]), entry)
    block = se.find_block(text)
    if block is None:
        return label, text, ["the reply has no fenced t task"]
    try:
        surface.parse(block)
    except Exception as e:                                      # noqa: BLE001
        return label, text, [f"the task does not parse: {e}"[:200]]
    return label, text, ["the task could not be scored"]


def repaired_specifications(decode, ids: list[str], python: dict, P: dict, written: dict, replies: dict, per: dict,
                            scored_by: dict, repairs: int, per_problem: int, batch: int, max_new: int,
                            record: list, stats: dict) -> int:
    """Up to `repairs` more specification calls for every problem with a tested Python solution and no kept
    specification: the best candidate and its witnesses go back to the student (repair_question); the first
    call is greedy, later ones sampled. A kept repair enters `per` and the proof stage like any other
    specification. A problem with a kept specification is never touched, so its conversations stay those of
    the route without repair. Returns the number of problems repaired."""
    repaired = 0
    for r in range(repairs):
        questions, shown = {}, {}
        for t in ids:
            if t not in python or per.get(t):
                continue
            best = best_candidate(written.get(t, []), scored_by.get(t, []), replies.get(t, []), P[t])
            if best is None:
                continue
            _label, reply, ws = best
            questions[t] = repair_question(P[t], python[t], reply, ws)
            shown[t] = ws
        todo = list(questions)
        for start in range(0, len(todo), batch):
            chunk = todo[start:start + batch]
            answers = decode([questions[t] for t in chunk], 0.0 if r == 0 else TEMPERATURE, 200 + r, chunk[0],
                             max_new)
            for t, (text, _stopped, _ntok) in zip(chunk, answers):
                label = f"repair/{r}"
                stats[t]["repair asks"] += 1
                stats[t]["repair witnesses"] = shown[t]
                replies.setdefault(t, []).append((label, text))
                block = se.find_block(text)
                if block is None:
                    continue
                try:
                    task = surface.parse(block)
                except Exception:                               # noqa: BLE001
                    continue
                written.setdefault(t, []).append((label, task))
                rec: list[dict] = []
                kept, counts = kept_specifications([(label, task)], P[t], per_problem, record=rec)
                for x in rec:
                    record.append({"task_id": int(t), **x})
                    scored_by.setdefault(t, []).append(x)
                for k in ("scored", "dropped", "unscorable", "duplicate"):
                    stats[t][k] += counts[k]
                if kept:
                    per[t] = kept
                    stats[t]["kept"] = len(kept)
                    stats[t]["repaired"] = 1
                    repaired += 1
        print(f"spec_first: repair {r} ({'greedy' if r == 0 else 'sampled'}): {len(todo)} asked, "
              f"{repaired} problems repaired so far", flush=True)
    return repaired


def oracle_gate(written: dict, python: dict, P: dict, ids: list[str], per: dict, per_problem: int, stats: dict,
                record: list, draws: int = 100) -> int:
    """The student's own tested Python as the specification gate's oracle in place of the three tests
    (t/spec_gate.judge: the reference check with that Python where the reference stands; Clover's doc2code
    edge, arXiv:2310.17807; CodeT arXiv:2207.10397). Every parsed candidate of a problem with Python is judged;
    the ones that pass are kept, most complete first, at most `per_problem`. The three-test scores stay in the
    kept records. Returns the number of problems whose kept set changed (t/PREDICT-2026-10-21-oracle-route.md)."""
    import spec_gate                                            # noqa: E402  (loads the sandbox)
    changed = 0
    for t in ids:
        if t not in python or not written.get(t):
            continue
        seen, kept = set(), []
        for order, (source, task) in enumerate(written[t]):
            spec = specification_of(task)
            try:
                text = _nameless(spec)
                surface.parse(surface.print_task(spec))
            except Exception:                                   # noqa: BLE001
                continue
            if text in seen:
                continue
            seen.add(text)
            v = spec_gate.judge(spec, P[t], python[t], seed=1, n=draws, beyond=0)
            agreement = v.get("agreement") or {}
            record.append({"task_id": int(t), "source": source,
                           "verdict": "oracle-kept" if v["passes"] else "oracle-dropped",
                           "oracle": {"passes": v["passes"], "why": v.get("why"), "agreement": agreement},
                           "scores": v.get("tests"), "spec": text})
            if v["passes"]:
                kept.append({"source": source, "task": spec, "scores": v.get("tests"), "order": order,
                             "oracle": agreement})
        kept.sort(key=lambda k: (-(k["oracle"].get("completeness") or 0.0), -(k["oracle"].get("draws") or 0), k["order"]))
        before = [k["source"] for k in per.get(t, [])]
        per[t] = kept[:per_problem]
        stats[t]["oracle judged"] = len(seen)
        stats[t]["oracle kept"] = len(kept)
        stats[t]["kept"] = len(per[t])
        if [k["source"] for k in per[t]] != before:
            changed += 1
    return changed


REFUSAL_RANK = {"fails a test": 4, "not well formed": 3, "specification changed": 2, "does not parse": 1,
                "no task block": 0}
PROOF_REPAIR_ASK = ("This task is refused:\n{witnesses}\n\nFix the task. Keep its header, parameters, requires, "
                    "ensures and spec funs exactly as given. Reply with the whole task in one fenced t block and "
                    "nothing else.")


def proof_witnesses(reply: str, spec: dict, entry: dict, why: str) -> list[str]:
    """What the cheap gates refused in a proof reply, as sentences the student can act on: the parser's message,
    the changed specification, the first well-formedness errors (fuzz_lower.check_wf, the same check accept()
    runs), or the first tests the task fails with what it returned. The witness is the gate's own finding, the
    way ExVerus (arXiv:2603.25810) and AxDafny (arXiv:2606.32007) return a verifier's finding for a repair."""
    kind = why.split(":")[0]
    if kind == "no task block":
        return ["the reply has no fenced t task"]
    block = se.find_block(reply) or ""
    if kind == "specification changed":
        detail = why.split(": ", 1)[1] if ": " in why else why
        return [f"the specification was changed: {detail}; keep the given requires and ensures exactly"]
    try:
        task = surface.parse(block)
    except Exception as e:                                      # noqa: BLE001
        return [f"the task does not parse: {e}"[:240]]
    if kind == "not well formed":
        try:
            errs = fuzz_lower.check_wf(task)
            if errs and task.get("t") == 0 and not fuzz_lower.check_wf(dict(task, t=1)):
                errs = []
        except Exception as e:                                  # noqa: BLE001
            errs = [f"{type(e).__name__}: {e}"]
        return [f"not well formed: {e}"[:240] for e in errs[:3]] or ["not well formed"]
    if kind == "fails a test":
        out = []
        for point in entry["points"]:
            r = se.run_point(task, point)
            if r.get("verdict") == "pass":
                continue
            call, _like = spec_quality.call_text(entry, point)
            if r.get("verdict") == "fail":
                out.append(f"the test `{call}` fails: the task returns {typed_values.dumps(r.get('got'))}"[:240])
            else:
                out.append(f"the test `{call}` is {r.get('verdict')}: {r.get('why', '')}".rstrip(": ")[:240])
            if len(out) == 2:
                break
        return out or ["a test fails"]
    return [why[:240]]


def repair_proof_question(spec: dict, code: str | None, reply: str, why: str, entry: dict) -> list[dict]:
    """The proof question, the student's refused reply, and one more user turn with the gate's witnesses
    (t/PREDICT-2026-10-21-proof-repair.md): the last proof attempt repairs instead of sampling afresh."""
    base = spec_first_rows.proof_question(spec, code) if code else question(spec)
    lines = "\n".join(f"- {w}" for w in proof_witnesses(reply, spec, entry, why))
    return base + [{"role": "assistant", "content": reply},
                   {"role": "user", "content": PROOF_REPAIR_ASK.format(witnesses=lines)}]


def specification_of(task: dict) -> dict:
    """The task with its body and lemmas removed: what a specification-given question shows."""
    spec = copy.deepcopy(task)
    spec["body"] = []
    if "lemmas" in spec:
        spec["lemmas"] = []
    return spec


def _nameless(spec: dict) -> str:
    return surface.print_task(se.rename_task(copy.deepcopy(spec), "f"))


def kept_specifications(tasks: list[tuple[str, dict]], entry: dict, per_problem: int,
                        record: list | None = None) -> tuple[list[dict], dict]:
    """([{"source", "task", "scores"}] most complete first, counts) from (source, extracted task) pairs.

    `record`, when given, receives every scored specification with its scores and verdict (kept, dropped,
    duplicate, unscorable), so what SAFE's two thresholds (arXiv:2410.15756 3.2) drop can be read afterwards."""
    seen, kept = set(), []
    counts = {"scored": 0, "kept": 0, "duplicate": 0, "dropped": 0, "unscorable": 0}
    for order, (source, task) in enumerate(tasks):
        spec = specification_of(task)
        try:
            text = _nameless(spec)
            surface.parse(surface.print_task(spec))             # it must survive its own printing
        except Exception:                                       # noqa: BLE001
            counts["unscorable"] += 1
            continue
        s = spec_quality.scores(spec, entry)
        counts["scored"] += 1
        if "unscorable" in s:
            counts["unscorable"] += 1
            verdict = "unscorable"
        elif not spec_quality.keeps(s):
            counts["dropped"] += 1
            verdict = "dropped"
        elif text in seen:
            counts["duplicate"] += 1
            verdict = "duplicate"
        else:
            seen.add(text)
            kept.append({"source": source, "task": spec, "scores": s, "order": order})
            verdict = "kept"
        if record is not None:
            record.append({"source": source, "verdict": verdict, "scores": s, "spec": text})
    kept.sort(key=lambda k: (-k["scores"]["completeness"], -k["scores"]["correctness"], k["order"]))
    counts["kept"] = min(len(kept), per_problem)
    return kept[:per_problem], counts


def question(spec: dict) -> list[dict]:
    return [{"role": "system", "content": se.STUDENT_SYSTEM},
            {"role": "user", "content": student_rows.ASK + loop_dataset.fence(surface.print_task(spec).strip())}]


def accept(reply: str, spec: dict, entry: dict) -> tuple[str | None, str]:
    """(the answer's printed task, "taken") or (None, the first gate that refused it)."""
    block = se.find_block(reply)
    if block is None:
        return None, "no task block"
    try:
        task = surface.parse(block)
    except Exception:                                           # noqa: BLE001
        return None, "does not parse"
    why = spec_given.kept(spec, task)
    if why is not None:
        return None, "specification changed: " + why
    try:
        errs = fuzz_lower.check_wf(task)
        if errs and task.get("t") == 0 and not fuzz_lower.check_wf(dict(task, t=1)):
            task, errs = dict(task, t=1), []                    # the derivable format line (extract --promote-header)
    except Exception as e:                                      # noqa: BLE001
        errs = [f"{type(e).__name__}: {e}"]
    if errs:
        return None, "not well formed"
    if not all(se.run_point(task, p)["verdict"] == "pass" for p in entry["points"]):
        return None, "fails a test"
    return surface.print_task(task), "taken"


def reference_keeps(r: dict) -> bool:
    """Keep a training specification when the independent comparison admits it."""
    import spec_check
    return spec_check.admission(r) is None


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--model", required=True)
    ap.add_argument("--from-samples", nargs="*", default=[], metavar="TAG")
    ap.add_argument("--given-specs", type=Path, metavar="JSONL",
                    help='specifications to prove, one problem a line: {"task_id", "tasks": [task JSON, ...], '
                         '"sources": [...]}; each is stripped of its body and scored like any other candidate')
    ap.add_argument("--python", type=int, default=0, metavar="K",
                    help="the student first writes Python (K attempts, each run on the problem's tests in "
                         "t/py_sandbox.py), then specifications from the problem and that Python, and the "
                         "proof question shows it too; rows of t/spec_first_rows.py")
    ap.add_argument("--spec-samples", type=int, default=4, help="--python: sampled specifications after the greedy one")
    ap.add_argument("--reference-python", action="store_true",
                    help="TRAINING PROBLEMS ONLY: the Python shown is the problem's own solution (no step 0), and a "
                         "specification is kept only if it also agrees with that solution on drawn inputs "
                         "(t/spec_check.py, at least 10 of 100). Refused for any id outside the training side.")
    ap.add_argument("--specs-only", action="store_true", help="write the kept specifications and ask for no proof")
    ap.add_argument("--tag", required=True)
    ap.add_argument("--ids-file", type=Path, required=True)
    ap.add_argument("--pool", choices=se.POOL_VERSIONS, default="v5")
    ap.add_argument("--per-problem", type=int, default=3)
    ap.add_argument("--samples", type=int, default=2, help="sampled attempts after the greedy one")
    ap.add_argument("--max-new", type=int, default=1024)
    ap.add_argument("--batch", type=int, default=16)
    ap.add_argument("--stage1-only", action="store_true", help="score and keep specifications; ask nothing")
    ap.add_argument("--repair", type=int, default=0, metavar="R",
                    help="--python: up to R more specification calls for a problem with no kept specification, "
                         "each carrying the interpreter's witnesses against the best candidate (ExVerus "
                         "arXiv:2603.25810, AxDafny arXiv:2606.32007); 0 keeps the route as it was")
    ap.add_argument("--oracle-gate", action="store_true",
                    help="--python: keep specifications by the student's own tested Python as the oracle "
                         "(t/spec_gate.judge, 100 draws) in place of the three-test gate; the three-test "
                         "scores stay recorded")
    ap.add_argument("--python-repair", action="store_true",
                    help="--python: the last Python attempt repairs the failed reply that passed the most tests, "
                         "with the sandbox's finding, instead of sampling afresh (the same budget)")
    ap.add_argument("--seed-offset", type=int, default=0, metavar="N",
                    help="add N to every sampling salt (the greedy calls are unchanged): a second decode of the same "
                         "model for the variance of the development count (t/PREDICT-2026-10-22-seed-variance.md)")
    ap.add_argument("--spec-primer", type=Path, default=None, metavar="FILE",
                    help="--python: append this grammar card with worked examples to the specification question's "
                         "system message (t/recipes/teacher_primer.py), for a teacher that has never seen t")
    ap.add_argument("--proof-repair", action="store_true",
                    help="the last proof attempt repairs the best refused reply of each kept specification, "
                         "with the gate's refusal as the witness, instead of sampling afresh (the same budget)")
    a = ap.parse_args(argv)
    if a.spec_primer is not None:
        spec_first_rows.SPEC_PRIMER = a.spec_primer.read_text(encoding="utf-8").strip()
    if a.python_repair and a.python < 2:
        ap.error("--python-repair needs at least two Python attempts (--python 2 or more)")
    if a.proof_repair and a.samples < 1:
        ap.error("--proof-repair needs at least one sampled attempt to replace (--samples 1 or more)")
    if a.oracle_gate and not a.python:
        ap.error("--oracle-gate needs the student's Python (--python)")
    if a.repair < 0:
        ap.error("--repair takes a count")
    if a.repair and not (a.python or a.reference_python):
        ap.error("--repair needs the student's Python (--python or --reference-python)")

    P = {str(k): v for k, v in se.pool(a.pool).items()}
    ids = [x for x in a.ids_file.read_text(encoding="utf-8").split() if x.strip()]
    if not a.from_samples and not a.python and not a.given_specs and not a.reference_python:
        ap.error("give --from-samples, --given-specs, --python, --reference-python, or a mix")
    if a.reference_python:
        if a.python:
            ap.error("--reference-python replaces step 0; do not give --python with it")
        import graded_pool                                      # noqa: E402
        allowed = graded_pool.training_ids(HERE / "out" / "loop" / "split-v5.json", se.pool(a.pool))
        outside = [t for t in ids if int(t) not in allowed]
        if outside:
            raise SystemExit(f"spec_first: --reference-python is for training problems; not on the training side: {outside[:5]}")
    given = {}
    if a.given_specs:
        for line in a.given_specs.read_text(encoding="utf-8").splitlines():
            if line.strip():
                g = json.loads(line)
                given[str(g["task_id"])] = list(zip(g["sources"], g["tasks"]))
    python, python_counts, written, model, tokenizer, student_generate = {}, {}, {}, None, None, None
    replies, decode, repaired_n = {}, None, 0
    if a.python or a.reference_python:
        if a.stage1_only:
            ap.error("--python and --reference-python need the model; they cannot run with --stage1-only")
        import student_generate                                 # noqa: E402  (loads torch)
        model, tokenizer = student_generate.load(a.model)

        def decode(conversations, temperature, salt, first, max_new):
            return student_generate.decode(model, tokenizer, conversations, max_new, temperature, TOP_P,
                                           student_generate.problem_seed(salt + a.seed_offset, first))
        if a.reference_python:
            python = {t: P[t]["rec"]["code"].strip("\n") for t in ids if (P[t]["rec"].get("code") or "").strip()}
        else:
            python, python_counts = written_python(decode, ids, P, a.python, a.batch, a.max_new,
                                                   repair=a.python_repair)
            print(f"spec_first: {len(python)} of {len(ids)} problems have a Python solution that passes "
                  "their tests", flush=True)
        written = written_specifications(decode, python, P, a.spec_samples, a.batch, a.max_new, replies=replies)
    per, stats, all_scored = {}, {}, []
    for tid in ids:
        tasks = list(written.get(tid, [])) + list(given.get(tid, []))
        for tag in a.from_samples:
            d = se.OUT_ROOT / se.model_tag(tag)
            try:
                e = json.loads((d / "extract.json").read_text(encoding="utf-8")).get(tid) or {}
            except (OSError, ValueError):
                e = {}
            if e.get("stage") == "task" and (d / "tasks" / f"{e['name']}.json").exists():
                tasks.append((f"{tag}/{e['name']}", harness.load(d / "tasks" / f"{e['name']}.json")))
        scored = []
        per[tid], counts = kept_specifications(tasks, P[tid], a.per_problem, record=scored)
        all_scored += [{"task_id": int(tid), **r} for r in scored]
        stats[tid] = {"one-shot tasks": len(tasks) - len(written.get(tid, [])),
                      "written specifications": len(written.get(tid, [])), **python_counts.get(tid, {}),
                      **counts, "asked": 0, "taken": None, "refusals": {}}
    if a.repair:
        scored_by: dict[str, list] = {}
        for r in all_scored:
            scored_by.setdefault(str(r["task_id"]), []).append(r)
        for tid in ids:
            stats[tid].update({"repair asks": 0, "repaired": 0, "repair witnesses": []})
        repaired_n = repaired_specifications(decode, ids, python, P, written, replies, per, scored_by, a.repair,
                                             a.per_problem, a.batch, a.max_new, all_scored, stats)
        print(f"spec_first: the repair turn kept a specification for {repaired_n} more problems", flush=True)
    if a.oracle_gate:
        for tid in ids:
            stats[tid].update({"oracle judged": 0, "oracle kept": 0})
        changed = oracle_gate(written, python, P, ids, per, a.per_problem, stats, all_scored)
        print(f"spec_first: the oracle gate changed the kept specifications of {changed} problems", flush=True)
    if a.reference_python:
        # training problems: the reference check as a second filter (never available for a real question)
        import random
        import spec_check                                       # noqa: E402
        rnd, dropped = random.Random(1), 0
        for tid in ids:
            keep = []
            for k in per[tid]:
                try:
                    r = spec_check.comparison(k["task"], P[tid], 100, rnd)
                except Exception:                               # noqa: BLE001
                    r = {"status": "check raised"}
                if reference_keeps(r):
                    keep.append(dict(k, reference={"draws": r["draws"], "skipped": r.get("skipped"),
                                                   "completeness": r.get("completeness")}))
                else:
                    dropped += 1
            per[tid] = keep
            stats[tid]["kept"] = len(keep)
        print(f"spec_first: the reference check drops {dropped} specifications the tests had kept", flush=True)
    with_spec = [t for t in ids if per[t]]
    print(f"spec_first: {len(with_spec)} of {len(ids)} problems have a kept specification "
          f"({sum(len(per[t]) for t in ids)} specifications)", flush=True)

    d = se.outdir(a.tag)
    if a.python and python:
        # the student's own tested Python is the gate's second artifact (t/spec_gate.py); keep it
        (d / "python.jsonl").write_text("".join(
            json.dumps({"task_id": int(t), "code": python[t], "attempt": python_counts.get(t, {}).get("python")}) + "\n"
            for t in ids if t in python), encoding="utf-8")
    (d / "scored-specs.jsonl").write_text("".join(typed_values.dumps(r) + "\n" for r in all_scored), encoding="utf-8")
    (d / "kept-specs.jsonl").write_text("".join(
        json.dumps({"task_id": int(t), "tasks": [k["task"] for k in per[t]], "sources": [k["source"] for k in per[t]],
                    "scores": [k["scores"] for k in per[t]]}) + "\n" for t in with_spec), encoding="utf-8")
    summary = {"problems": len(ids), "with a kept specification": len(with_spec), "per_problem": stats,
               "thresholds": {"correctness": spec_quality.MIN_CORRECTNESS, "completeness": spec_quality.MIN_COMPLETENESS}}
    if a.stage1_only or a.specs_only:
        (d / "spec_first.json").write_text(json.dumps(summary, indent=1) + "\n", encoding="utf-8")
        return 0

    lock = se.tag_lock(d)
    if lock is None:
        raise SystemExit(f"spec_first: another generator holds {a.tag}")
    if model is None:
        import student_generate                                 # noqa: E402  (loads torch)
        model, tokenizer = student_generate.load(a.model)
    taken: dict[str, dict] = {}
    refused: dict[tuple[str, int], tuple[int, str, str]] = {}  # (problem, spec) -> (rank, reply, why): the best refusal
    if a.proof_repair:
        for tid in with_spec:
            stats[tid].update({"proof repair asks": 0, "proof repaired": 0})
    started = time.monotonic()
    for attempt in range(a.samples + 1):
        temperature = 0.0 if attempt == 0 else TEMPERATURE
        repairing = bool(a.proof_repair and attempt == a.samples)
        todo = [(t, k) for t in with_spec if t not in taken for k in range(len(per[t]))]
        if repairing:
            todo = [(t, k) for t, k in todo if (t, k) in refused]
        for start in range(0, len(todo), a.batch):
            chunk = todo[start:start + a.batch]
            if repairing:
                conversations = [repair_proof_question(per[t][k]["task"], python.get(t), refused[(t, k)][1],
                                                       refused[(t, k)][2], P[t]) for t, k in chunk]
            else:
                conversations = [spec_first_rows.proof_question(per[t][k]["task"], python[t]) if t in python
                                 else question(per[t][k]["task"]) for t, k in chunk]
            replies = student_generate.decode(model, tokenizer, conversations, a.max_new, temperature, TOP_P,
                                              student_generate.problem_seed(attempt + a.seed_offset, chunk[0][0]))
            for (t, k), msgs, (text, stopped, ntok) in zip(chunk, conversations, replies):
                stats[t]["asked"] += 1
                if repairing:
                    stats[t]["proof repair asks"] += 1
                if t in taken:
                    continue                                    # an earlier specification of this problem was just proved
                answer, why = accept(text, per[t][k]["task"], P[t])
                if answer is None:
                    kind = why.split(":")[0]
                    stats[t]["refusals"][kind] = stats[t]["refusals"].get(kind, 0) + 1
                    rank = REFUSAL_RANK.get(kind, 0)
                    if not repairing and ((t, k) not in refused or rank > refused[(t, k)][0]):
                        refused[(t, k)] = (rank, text, why)
                    continue
                taken[t] = {"reply": loop_dataset.fence(answer.strip()), "messages": msgs, "tokens": ntok,
                            "stopped": stopped, "attempt": attempt, "specification": per[t][k]["source"],
                            "scores": per[t][k]["scores"], **({"repair": True} if repairing else {})}
                stats[t]["taken"] = {"attempt": attempt, "specification": per[t][k]["source"],
                                     **({"repair": True} if repairing else {})}
                if repairing:
                    stats[t]["proof repaired"] = 1
        print(f"spec_first: attempt {attempt} ({'greedy' if attempt == 0 else 'repair' if repairing else 'sampled'}): "
              f"{len(taken)} of {len(with_spec)} problems answered ({time.monotonic() - started:.0f} s)", flush=True)
    options = {"temperature": TEMPERATURE, "top_p": TOP_P, "num_predict": a.max_new, "decoder": "transformers-batched",
               "spec_first": {"from": a.from_samples, "per_problem": a.per_problem, "samples": a.samples,
                              "python": a.python, "spec_samples": a.spec_samples if a.python else None,
                              **({"repair": a.repair} if a.repair else {}),
                              **({"oracle_gate": True} if a.oracle_gate else {}),
                              **({"proof_repair": True} if a.proof_repair else {}),
                              **({"python_repair": True} if a.python_repair else {}),
                              **({"spec_primer": a.spec_primer.name} if a.spec_primer is not None else {}),
                              **({"seed_offset": a.seed_offset} if a.seed_offset else {})}}
    for t, r in taken.items():
        se.write_record(d / "raw" / f"{t}.json", {
            "task_id": t, "fn": P[t]["fn"], "model": str(a.model), "digest": "", "pool_version": a.pool,
            "prompt_version": "spec-first", "options": options, "messages": r["messages"], "reply": r["reply"],
            "reply_tokens": r["tokens"], "done_reason": "stop" if r["stopped"] else "length",
            "spec_first": {"attempt": r["attempt"], "specification": r["specification"], "scores": r["scores"]}})
    summary["answered"] = len(taken)
    if a.repair:
        summary["repaired"] = repaired_n
    if a.python:
        summary["with a tested Python solution"] = len(python)
    (d / "spec_first.json").write_text(json.dumps(summary, indent=1) + "\n", encoding="utf-8")
    lock.close()
    print(f"spec_first: {len(taken)} problems answered", flush=True)
    return 0


if __name__ == "__main__":                                      # pragma: no cover
    raise SystemExit(main())
