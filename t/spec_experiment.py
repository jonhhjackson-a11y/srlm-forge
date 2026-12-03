#!/usr/bin/env python3
"""spec_experiment.py -- ROADMAP 12.6, the spec experiment.

The training thesis in one sentence: a model can write a t task, specification
included, from a natural-language problem, and seven kernels grading it give
a signal worth training on. This measures that once, on MBPP, with a local
model. Two failures are different and both matter, so they are reported
apart and never added: a task can VERIFY with a REFUTED twin and still not
be the program the problem asked for (a spec the kernels accept about the
wrong function), and a task can pass the problem's own tests and not verify
(a program the kernels cannot prove, or a spec they cannot prove of it).

Stages, each idempotent, records under out/spec-experiment/<model-tag>/:

  pool      the MBPP problems whose every test assertion is in t's fragment
            (int, bool, seq of int arguments; mbpp_dfy.parse_assertion) and
            whose expected result is int or bool, t's only return types.
            368 of 974 on 2026-09-08; 67 of them are MBPP-DFY problems.
  generate  one reply per problem from a local model through ollama's chat
            API, temperature 0 and a fixed seed, so the table is
            reproducible from the recorded prompt. raw/<task_id>.json keeps
            the prompt, the reply, token counts, timings and the model
            digest. A problem with a record on disk is not re-asked.
  extract   the reply's fenced t block -> surface.parse -> a task named
            mbpp_<task_id>__<fn> -> fuzz_lower.check_wf -> tasks/<name>.json.
            Every refusal is named (no-block, parse:<message>, wf:<messages>)
            and counted; nothing is dropped silently.
  tests     interp runs each task on the problem's own assertion points,
            mapped positionally onto the task's parameters. Per point: pass,
            fail (with the values), requires-excluded (the model's
            precondition rejects a test input), undefined, budget, or a
            signature mismatch. A problem passes when every point passes.
  table     joins the above with the kernel table run_par.py wrote over
            tasks/ (--tasks --out --table) into one markdown report: counts
            per stage, per-kernel verified/refuted counts, the seven-column
            count, and the cross-tabulation of "verifies with a refuted
            twin" against "passes its tests", which is 12.6's DONE WHEN.

Usage, in order:

    python3 spec_experiment.py generate --model qwen2.5-coder:7b [--limit N]
    python3 spec_experiment.py extract  --model qwen2.5-coder:7b
    python3 spec_experiment.py tests    --model qwen2.5-coder:7b
    python3 run_par.py --tasks out/spec-experiment/qwen2.5-coder-7b/tasks \\
        --out out/spec-experiment/qwen2.5-coder-7b/kernels \\
        --table out/spec-experiment/qwen2.5-coder-7b/kernels.md
    python3 spec_experiment.py table    --model qwen2.5-coder:7b \\
        --out SPEC-EXPERIMENT-mbpp.md

The server is the caller's: `ollama serve` bound to one GPU, started for
the run and killed at its end (the standing rule on this box). This file
never starts one; generate refuses with the connection error when none
answers. Standard library only, plus t's own modules.

2026-09-11: `--pool v3` (SPEC-EXPERIMENT-pool-v2.md's sequel, unwritten as
a separate file; see this docstring and pool_report's own reasons for the
measurement). v3 = v2's pool, unioned with every problem v2 still refuses
whose test assertions parse once `mbpp_dfy.parse_assertion`'s new
`nested_strings` flag is on too (a `seq-of-seq` argument or expected value
built only from Python string literals, SPEC.md's "Nested sequences"
applied to a list of words) AND whose reference solution's own
string-library use, if any, is entirely SPEC.md's "The string library
(v1)" sixteen members in v1 forms (`mbpp_dfy.string_lib_v1_only`, a thin
wrap of `nl_census.solution_tags`). `--prompt v3` adds the string
library's notation (GRAMMAR_V3) and two more few-shot tasks,
`word_count` and `split_join` from `tasks/`, printed by `surface.py`
(unlike v2's two hand-written extras, these use no char/string sugar
`surface.print_task` cannot round-trip, so the committed tasks themselves
serve directly). v1 and v2's `pool()`/`pool_report()`/`fewshot_text()`/
`build_prompt()` outputs are unchanged (v3 is additive, reached only
through the new branch of `_pool_settings`/`pool`/`pool_report`, and the
new `PROMPT_VERSIONS` member).
"""
from __future__ import annotations

import argparse
import ast
try:
    import fcntl                       # Unix (docs.python.org/3/library/fcntl.html)
except ImportError:                    # Windows: msvcrt.locking is its byte-range lock
    fcntl = None                       # (docs.python.org/3/library/msvcrt.html)
    import msvcrt
import hashlib
import json
import os
import concurrent.futures
import threading
import re
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import fuzz_lower      # noqa: E402  (check_wf)
import harness         # noqa: E402
import interp          # noqa: E402
import mbpp_dfy        # noqa: E402
import surface         # noqa: E402
import tasks_io        # noqa: E402
import typed_values    # noqa: E402  (a test value read at the declared type)

OUT_ROOT = HERE / "out" / "spec-experiment"
FEWSHOT = ["abs", "max", "sum_upto", "linear_search", "gcd"]
BACKENDS = ["dafny", "verus", "spark", "framac", "lean", "rocq", "fstar"]


def model_tag(model: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "-", model)


def outdir(model: str) -> Path:
    d = OUT_ROOT / model_tag(model)
    for sub in ("raw", "tasks"):
        (d / sub).mkdir(parents=True, exist_ok=True)
    return d


# ------------------------------------------------------------------ pool --

POOL_VERSIONS = ("v1", "v2", "v3", "v4", "v5", "v6", "v7")
APPS_BASE = 200000      # pool v5: an APPS record is task id 200000 + its own id, clear of MBPP and HumanEval
HUMANEVAL_BASE = 100000     # pool v4: HumanEval/<n> is task id 100000 + n, clear of every MBPP id


def mark_characters(entry: dict) -> dict:
    """Record, on each parsed point, which integers are one-character STRINGS in the assertion.

    The assertion parser reads a one-character string as a character, an int (SPEC.md "Strings
    as sequences of code points"), and a longer one as a seq. That is a reading, and the point
    kept no trace of it, so a task that declared the parameter a string (`seq`) was refused with
    "is seq, test passes int", and a task that returned a string failed any test whose expected
    string happened to be one character long. Nine of the 100 dev problems had tests that
    disagreed with each other this way and no answer could pass them. run_point now reads such a
    value at the type the task declares, which is how MultiPL-E types a test's data for a typed
    target: "from the type of the function signature" (arXiv:2208.08227, III-C.2). The marks are
    extra keys on the point (`char_args`, `char_expected`); kinds and values are untouched, so
    everything that read a point before reads the same thing."""
    points, sources = entry.get("points", []), entry.get("rec", {}).get("test_list", []) or []
    if len(points) != len(sources):
        return entry
    for point, src in zip(points, sources):
        try:
            test = ast.parse(src.strip()).body[0].test
        except (SyntaxError, IndexError, AttributeError):
            continue
        if isinstance(test, ast.UnaryOp) and isinstance(test.op, ast.Not):
            test = test.operand
        call, rhs = (test.left, test.comparators[0]) if isinstance(test, ast.Compare) else (test, None)
        if not isinstance(call, ast.Call):
            continue

        def one_char(node) -> bool:
            return isinstance(node, ast.Constant) and isinstance(node.value, str) and len(node.value) == 1

        chars = [i for i, a in enumerate(call.args) if one_char(a)]
        if chars:
            point["char_args"] = chars
        if rhs is not None and one_char(rhs):
            point["char_expected"] = True
    return entry


def _pool_settings(version: str) -> tuple[bool, tuple[str, ...]]:
    """(strings, allowed-expected-kinds) for a pool version.

    v1 (default): `mbpp_dfy.parse_assertion`'s own default, `strings=False`;
    a test carrying a Python string anywhere is refused (`arg:str` /
    `expected:str`), and the only return types are int and bool, t's only
    return types when this pool was measured (2026-09-08). Byte-for-byte
    what `pool()` always did.

    v2: `strings=True` (SPEC.md "Strings as sequences of code points"), so a
    Python string literal parses into a t character or a t `seq` of code
    points instead of being refused; the expected value may now also be a
    `seq` (a string result), since `seq` has been a legal t return type
    since 2026-09-09 ("Sequences as values").

    v3: v2's settings, plus `seq-of-seq` as an allowed kind (a list of
    strings, `mbpp_dfy.parse_assertion`'s `nested_strings=True` reading,
    SPEC.md "Nested sequences" applied to strings). `pool()`'s v3 branch
    also runs `mbpp_dfy.string_lib_v1_only` against the reference
    solution, which this tuple alone cannot express, so `pool()`/
    `pool_report()` read `version == "v3"` directly for that half rather
    than folding it in here."""
    if version in ("v3", "v4", "v5", "v6", "v7"):
        return True, ("int", "bool", "seq", "seq-of-seq")
    if version == "v2":
        return True, ("int", "bool", "seq")
    if version == "v1":
        return False, ("int", "bool")
    raise ValueError("pool version must be v1, v2, v3 or v4, got %r" % version)


def pool(version: str = "v1") -> dict[int, dict]:
    """task_id -> {"rec": mbpp record, "points": parsed assertions, "fn": name}.

    v1 (default, unchanged since 2026-09-08): every assertion parses into
    t's int/bool/seq<int> argument fragment and every expected value is an
    int or a bool. v2: strings are admitted (arguments and results), typed
    as seq (mbpp_dfy.parse_assertion(strings=True)), and a seq expected
    value is admitted too. v3 (2026-09-11): v2's reading, plus a list of
    strings (`nested_strings=True`, kind `seq-of-seq`) as an argument or
    expected value, admitted only when the reference solution's own
    string-library use, if any, is entirely SPEC.md's v1 members in v1
    forms (`mbpp_dfy.string_lib_v1_only`); a problem already admitted
    under v2's own reading needs no solution check; only NEW v3 admissions
    (`seq-of-seq` used) go through it. Either way a problem with even one
    refused assertion is out, and the refusal reasons are counted in
    `pool_report`."""
    strings, allowed = _pool_settings(version)
    if version == "v7":
        # Pool v7 (2026-10-05, t/PREDICT-2026-10-05-wider-reader.md): v5 plus the MBPP problems only the wider
        # reader reads (a tuple as the list of its elements, a list of int lists as seq<seq>). v5's entries are
        # unchanged and keep their ids; the additions are in no split, so nothing ever trained on or measured moves.
        return {**pool("v5"), **wider_pool()}
    if version == "v6":
        # Pool v6 (2026-09-20): v5 plus the stdin-shaped problems t/nl_stdin.py
        # admitted and nothing ever asked for. v5's entries are unchanged and
        # keep their ids, so a result measured under v5 is still a result about
        # the same problem -- but it is still a DIFFERENT POOL, and
        # loop_dataset.positive_rejection is right to refuse a v5 result offered
        # as a v6 one. Regrade instead of widening that gate.
        import nl_stdin_pool
        return {**pool("v5"), **nl_stdin_pool.stdin_pool()}
    if version == "v5":
        return {**pool("v4"), **apps_pool()}
    if version == "v4":
        return {**pool("v3"), **humaneval_pool()}
    nested = version == "v3"
    recs = mbpp_dfy.mbpp_records()
    out = {}
    for tid, r in sorted(recs.items()):
        pts = [mbpp_dfy.parse_assertion(a, strings=strings, nested_strings=nested)
               for a in r["test_list"]]
        if not pts or not all(p["ok"] for p in pts):
            continue
        if not all(p["expected"][0] in allowed for p in pts):
            continue
        fns = {p["fn"] for p in pts}
        if len(fns) != 1:
            continue
        fn = fns.pop()
        if nested and any(p["expected"][0] == "seq-of-seq" or
                           any(a[0] == "seq-of-seq" for a in p["args"]) for p in pts):
            if not mbpp_dfy.string_lib_v1_only(r.get("code", ""), fn):
                continue
        out[tid] = mark_characters({"rec": r, "points": pts, "fn": fn})
    return out


def wider_pool() -> dict[int, dict]:
    """Pool v7's addition: the MBPP problems whose every assertion the wider reader reads
    (mbpp_dfy.parse_assertion(tuples=True, nested_ints=True)) and at least one of which pool v3's reader
    refuses, under v3's other gates unchanged (one function name, an expected kind t returns, and for a nested
    value the reference's string-library use within v1's members). MBPP's ids; none is in pool v5."""
    allowed = _pool_settings("v7")[1]
    out = {}
    for tid, r in sorted(mbpp_dfy.mbpp_records().items()):
        narrow = [mbpp_dfy.parse_assertion(a, strings=True, nested_strings=True) for a in r["test_list"]]
        if narrow and all(p["ok"] for p in narrow):
            continue                                            # pool v3 read it already; v3's gates decided it
        pts = [mbpp_dfy.parse_assertion(a, strings=True, nested_strings=True, tuples=True, nested_ints=True)
               for a in r["test_list"]]
        if not pts or not all(p["ok"] for p in pts) or not all(p["expected"][0] in allowed for p in pts):
            continue
        fns = {p["fn"] for p in pts}
        if len(fns) != 1:
            continue
        fn = fns.pop()
        if any(p["expected"][0] == "seq-of-seq" or any(a[0] == "seq-of-seq" for a in p["args"]) for p in pts):
            if not mbpp_dfy.string_lib_v1_only(r.get("code", ""), fn):
                continue
        out[tid] = mark_characters({"rec": r, "points": pts, "fn": fn})
    return out


def humaneval_pool() -> dict[int, dict]:
    """Pool v4's addition (2026-09-17): the HumanEval problems whose `check` is nothing but
    `assert candidate(...) == ...` lines that parse under pool v3's reading, keyed HUMANEVAL_BASE + n.
    A problem with any other kind of check line (abs(...) < 1e-6, a loop, a helper) is out, so no test is
    silently dropped. The record carries MBPP's field names (`text`, `test_list`, `code`) so build_prompt and
    the v3 string-library rule read it unchanged. Training on these problems means a model's HumanEval score
    is no longer a held-out measurement; the held-out set of this project stays split-v3's MBPP problems."""
    import gzip
    path = mbpp_dfy.NL_DATA / "humaneval.jsonl.gz"
    if not path.exists():
        return {}
    allowed = _pool_settings("v4")[1]
    out = {}
    with gzip.open(path, "rt", encoding="utf-8") as f:
        recs = [json.loads(line) for line in f if line.strip()]
    for r in recs:
        ep = r["entry_point"]
        body = r["test"].split("def check(candidate):", 1)
        if len(body) != 2:
            continue
        lines = [l.strip() for l in body[1].splitlines() if l.strip() and not l.strip().startswith("#")]
        if not lines or not all(l.startswith("assert candidate(") for l in lines):
            continue
        asserts = [re.sub(r",\s*(\"[^\"]*\"|'[^']*')\s*$", "", l).replace("candidate(", ep + "(", 1)
                   for l in lines]
        pts = [mbpp_dfy.parse_assertion(a, strings=True, nested_strings=True) for a in asserts]
        if not all(p["ok"] for p in pts) or not all(p["expected"][0] in allowed for p in pts):
            continue
        if {p["fn"] for p in pts} != {ep}:
            continue
        code = r["prompt"] + r["canonical_solution"]
        if any(p["expected"][0] == "seq-of-seq" or any(x[0] == "seq-of-seq" for x in p["args"]) for p in pts):
            if not mbpp_dfy.string_lib_v1_only(code, ep):
                continue
        n = int(r["task_id"].split("/")[1])
        rec = {"task_id": HUMANEVAL_BASE + n, "text": r["prompt"].strip(), "test_list": asserts, "code": code,
               "source": r["task_id"]}
        out[HUMANEVAL_BASE + n] = mark_characters({"rec": rec, "points": pts, "fn": ep})
    return out


def _apps_kind(v):
    """The t kind of a value from an APPS input_output record, or None when t has no reading for it."""
    if isinstance(v, bool):
        return "bool"
    if isinstance(v, int):
        return "int"
    if isinstance(v, str):
        return "seq"                                            # a string is a seq of code points (SPEC.md)
    if isinstance(v, list):
        if not v:
            return "seq"
        kinds = {_apps_kind(x) for x in v}
        if kinds == {"int"} or kinds == {"bool"}:
            return "seq"
        if kinds <= {"seq"} and all(isinstance(x, (str, list)) for x in v):
            return "seq-of-seq"
    return None


def _apps_value(v):
    """That value as t sees it: a string is its code points, a list is a tuple."""
    if isinstance(v, str):
        return [ord(c) for c in v]
    if isinstance(v, list):
        return [_apps_value(x) for x in v]
    return v


def apps_pool(limit: int = 0) -> dict[int, dict]:
    """Pool v5's addition (2026-09-18): the APPS problems that name the function to call (`fn_name`) and whose
    recorded inputs and outputs are all readable as t values. Keyed APPS_BASE + the record's own id, named
    apps_<id>__<fn>. The reference solution is the record's first solution, wrapped when it is the LeetCode
    `class Solution` shape so that calling the function by name works, which t/spec_check.py needs.

    APPS problems are competition problems: most will fall outside t's language, and that is the point of
    grading them. Nothing here admits a problem whose own examples t cannot express."""
    import gzip
    path = mbpp_dfy.NL_DATA / "apps_raw_train.jsonl.gz"
    if not path.exists():
        return {}
    allowed = _pool_settings("v5")[1]
    out: dict[int, dict] = {}
    with gzip.open(path, "rt", encoding="utf-8") as f:
        for line in f:
            if not line.strip():
                continue
            r = json.loads(line)
            try:
                io = json.loads(r.get("input_output") or "{}")
            except ValueError:
                continue
            fn = io.get("fn_name")
            ins, outs = io.get("inputs") or [], io.get("outputs") or []
            if not fn or not ins or not outs or not re.fullmatch(r"[A-Za-z_]\w*", fn):
                continue
            points, ok = [], True
            for args, expected in list(zip(ins, outs))[:8]:
                if not isinstance(args, list):
                    ok = False
                    break
                exp = expected[0] if isinstance(expected, list) and len(expected) == 1 else expected
                kinds = [_apps_kind(a) for a in args] + [_apps_kind(exp)]
                if any(k is None for k in kinds) or kinds[-1] not in allowed:
                    ok = False
                    break
                points.append({"ok": True, "fn": fn,
                               "args": [[_apps_kind(a), _apps_value(a)] for a in args],
                               "expected": [_apps_kind(exp), _apps_value(exp)]})
            if not ok or not points:
                continue
            if len({tuple(k for k, _v in p["args"]) for p in points}) != 1:
                continue                                        # the examples disagree about the signature
            try:
                sols = json.loads(r.get("solutions") or "[]")
            except ValueError:
                sols = []
            code = sols[0] if sols else ""
            if "class Solution" in code:
                code += f"\n\n\ndef {fn}(*a, **k):\n    return Solution().{fn}(*a, **k)\n"
            tid = APPS_BASE + int(r["id"]) if str(r.get("id", "")).isdigit() else None
            if tid is None or tid in out:
                continue
            tests = [f"assert {fn}({', '.join(json.dumps(a) for a in args)}) == {json.dumps(exp)}"
                     for args, exp in [(i, (o[0] if isinstance(o, list) and len(o) == 1 else o))
                                       for i, o in list(zip(ins, outs))[:3]]]
            out[tid] = {"rec": {"task_id": tid, "text": (r.get("question") or "").strip(),
                                "code": code, "test_list": tests, "source": f"APPS/{r['id']}"},
                        "points": points, "fn": fn}
            if limit and len(out) >= limit:
                break
    return out


def pool_report(version: str = "v1") -> dict:
    strings, allowed = _pool_settings(version)
    nested = version == "v3"
    recs = mbpp_dfy.mbpp_records()
    why: dict[str, int] = {}
    n_ok = 0
    for tid, r in recs.items():
        pts = [mbpp_dfy.parse_assertion(a, strings=strings, nested_strings=nested)
               for a in r["test_list"]]
        bad = [p["why"] for p in pts if not p["ok"]]
        ok = not bad and pts and all(p["expected"][0] in allowed for p in pts)
        if ok and nested:
            fns = {p["fn"] for p in pts}
            fn = fns.pop() if len(fns) == 1 else None
            needs_check = any(p["expected"][0] == "seq-of-seq" or
                               any(a[0] == "seq-of-seq" for a in p["args"]) for p in pts)
            if needs_check and (fn is None or not mbpp_dfy.string_lib_v1_only(r.get("code", ""), fn)):
                ok = False
                bad = ["solution:string-lib"]
        if ok:
            n_ok += 1
            continue
        for w in bad or ["expected:%s" % ",".join(sorted({p["expected"][0] for p in pts if p["ok"]}))]:
            key = w.split(":")[0] + ":" + w.split(":")[1].split("(")[0] if ":" in w else w
            why[key] = why.get(key, 0) + 1
    return {"problems": len(recs), "in_pool": n_ok, "refused": why}


# ---------------------------------------------------------------- prompt --

GRAMMAR = """\
t is a tiny verified language. A t task is written like this:

    t 0                            (t 1 when the task uses locals, loops,
                                    seq, quantifiers, spec funs or recursion)
    gate loops                     (t 1 only: loops | recursion | quantifiers)
    task NAME(p1: int, p2: seq) returns (r: int)
      requires EXPR                (zero or more; conjoined)
      ensures EXPR                 (one or more; conjoined; the contract)
      decreases EXPR               (only when the task calls itself)
    spec fun F(a: int): int         (optional helper for the spec, t 1 only)
      decreases a                   (only when F calls itself; leave it out otherwise)
    = EXPR
    {
      STATEMENTS
    }

Types: int (unbounded mathematical integer), bool, seq (a read-only sequence
of ints, parameters only). Exactly one return, int or bool. Every path
through the body must assign the return variable.

Statements:  r := EXPR;    var i: int := EXPR;    if EXPR { ... } else { ... }
             while EXPR invariant EXPR ... decreases EXPR { ... }
Every while needs invariants strong enough to prove the ensures at exit and
one decreases expression that is >= 0 and strictly decreases. `else { }` may
be empty but must be present.

Expressions: integer literals, true, false, names, ( ), + - * (no division,
no modulo, no shifts), unary -, == != < <= > >=, not, and, or, ==> (implies),
if C then A else B, len(s), s[i], forall i in [lo, hi) . BODY,
exists i in [lo, hi) . BODY, F(args) for a spec fun.

RULES THE PARSER ENFORCES. These operators and names DO NOT EXIST in t and
make the task unparseable: / % ** ^ & | << >> bin abs min max pow sum
range. There are no strings, floats, tuples, arrays, dictionaries, sets or
comments. Quantifier ranges are half-open: `forall i in [lo, hi) . P` means
lo <= i < hi. Every `if` has both branches: `if C { ... } else { ... }`,
with `else { }` when there is nothing to do. A task that calls itself
needs `gate recursion` and a `decreases EXPR` line after its ensures, and
its ensures may not mention the task's own name (use a spec fun). A
condition is a bool expression: write `r := (a == b);`, never `r := a == b
? ...`. Loop variables are declared with `var i: int := 0;`.

Division and modulo are not in the language. If the problem needs them,
compute the quantity with a loop of repeated subtraction, or define it with
a recursive spec fun; never write / or %.

The ensures must say what the result IS, not merely that it exists; a spec
the tests would disagree with is wrong, and `ensures true` is worthless.
requires must admit every input the tests use. Encode a list as a seq of
ints and a yes/no answer as bool.

Reply with exactly one t task inside a ```t fenced block and nothing else.
"""

PROMPT_VERSIONS = ("v1", "v2", "v3", "v4", "v5", "s1", "s2")

# "s1" (2026-10-01) is the prompt of a FINE-TUNED student: no grammar text and no few-shot tasks,
# because a model trained on t answers knows the language and the 10,000-character description
# then costs ten times the tokens of the answer on every row, in training and at every question.
# SAFE (arXiv:2410.15756) fine-tunes on the task alone and keeps long engineered prompts for the
# untrained frontier model. The user message is the same as every other version's, so the problem,
# its tests and the signature instruction are worded identically. A prompted (untrained) model
# should not be asked under s1: it has never seen t.
#
# "s2" (2026-10-01) is s1 with the parameter and result types spelled as the language spells
# them. Every earlier version prints the test points' internal kind, and for a nested sequence
# that is `seq-of-seq`, which is not t: the type is written `seq<seq>` (SPEC.md "Nested
# sequences"). A prompted model reads the right spelling in the grammar text; a fine-tuned
# student under s1 has only this sentence, and copies it: on the 18 dev problems whose prompt
# says `seq-of-seq` the first three students pass no test, and the 4B writes `seq of seq` in 9
# signatures (t/PREDICT-2026-10-01-base-model-selection.md). s1 stays byte for byte what the
# registered students were asked under.
SURFACE_KIND = {"seq-of-seq": "seq<seq>"}
STUDENT_SYSTEM = ("You write tasks in t, a small verified language. Reply with one fenced t task and "
                  "nothing else: the header line, the task with the requested name and parameters, "
                  "requires and ensures clauses that specify the result, and a body the provers can "
                  "verify (loop invariants and decreases where there is a loop).")

# GRAMMAR_V2 is GRAMMAR plus the sequence trio (literal, concatenation,
# slice) and the string sugar (SPEC.md "Sequences: literals, concatenation,
# slices" and "Strings as sequences of code points"), both stated 2026-09-09,
# after this file's v1 GRAMMAR was written. It is a separate constant, not a
# patch to GRAMMAR, so that --prompt v1 (the default) stays byte-for-byte
# what it always was.
GRAMMAR_V2 = """\
t is a tiny verified language. A t task is written like this:

    t 0                            (t 1 when the task uses locals, loops,
                                    seq, quantifiers, spec funs or recursion)
    gate loops                     (t 1 only: loops | recursion | quantifiers)
    task NAME(p1: int, p2: seq) returns (r: int)
      requires EXPR                (zero or more; conjoined)
      ensures EXPR                 (one or more; conjoined; the contract)
      decreases EXPR               (only when the task calls itself)
    spec fun F(a: int): int         (optional helper for the spec, t 1 only)
      decreases a
    = EXPR
    {
      STATEMENTS
    }

Types: int (unbounded mathematical integer), bool, seq (a sequence of ints;
usable as a parameter, a return, or a local, t 1 only). Exactly one return,
int, bool, or seq. Every path through the body must assign the return
variable.

Statements:  r := EXPR;    var i: int := EXPR;    var a: seq := EXPR;
             if EXPR { ... } else { ... }
             while EXPR invariant EXPR ... decreases EXPR { ... }
Every while needs invariants strong enough to prove the ensures at exit and
one decreases expression that is >= 0 and strictly decreases. `else { }` may
be empty but must be present.

Expressions: integer literals, true, false, names, ( ), + - * (no division,
no modulo, no shifts), unary -, == != < <= > >=, not, and, or, ==> (implies),
if C then A else B, len(s), s[i], forall i in [lo, hi) . BODY,
exists i in [lo, hi) . BODY, F(args) for a spec fun.

SEQUENCES: [e1, ..., en] is a sequence literal, any number of int elements,
[] the empty sequence. s + t concatenates two sequences (the same + used on
numbers; t picks the meaning from the types on either side, an int-and-seq
+ is ill-typed). s[a..b] is the slice from position a up to but not
including b, defined only when 0 <= a <= b <= len(s); s[a..] means
s[a..len(s)] and s[..b] means s[0..b]. s[i := v] is s with position i
replaced by v (same range rule); seq(n, v) is n copies of v. Two sequences
are == when they have the same length and the same element at every
position.

STRINGS: t has no string type and no string operator. A character is its
Unicode code point, a plain int; a string is a seq of those ints. 'a' is a
character literal, its code point (so 'a' is 97), and "abc" is a string
literal, the sequence [97, 98, 99]; "" is the empty string, the same value
as []. Escapes \\n \\t \\r \\0 \\' \\\\, and inside "..." also \\", spell the
usual control characters and the quote marks. Everything above (len, s[i],
+, a slice, ==) already works on a string because a string is a seq; there
is no split, upper, strip, or join in the language.

RULES THE PARSER ENFORCES. These operators and names DO NOT EXIST in t and
make the task unparseable: / % ** ^ & | << >> bin abs min max pow sum
range. There are no floats, tuples, arrays, dictionaries, sets, comments, or
string library (split, upper, strip, join): write what a string's method
would have done with the sequence operations above, a loop, or a spec fun.
Quantifier ranges are half-open: `forall i in [lo, hi) . P` means
lo <= i < hi. Every `if` has both branches: `if C { ... } else { ... }`,
with `else { }` when there is nothing to do. A task that calls itself
needs `gate recursion` and a `decreases EXPR` line after its ensures, and
its ensures may not mention the task's own name (use a spec fun). A
condition is a bool expression: write `r := (a == b);`, never `r := a == b
? ...`. Loop variables are declared with `var i: int := 0;` and sequence
locals with `var a: seq := EXPR;`.

Division and modulo are not in the language. If the problem needs them,
compute the quantity with a loop of repeated subtraction, or define it with
a recursive spec fun; never write / or %.

The ensures must say what the result IS, not merely that it exists; a spec
the tests would disagree with is wrong, and `ensures true` is worthless.
requires must admit every input the tests use. Encode a list or a string as
a seq of ints (the notation's "..." and 'x' are sugar for exactly that) and
a yes/no answer as bool.

Reply with exactly one t task inside a ```t fenced block and nothing else.
"""

# Two extra few-shot examples for --prompt v2, using the construct v1's
# five (FEWSHOT, above) never touch: a sequence literal, concatenation, a
# slice, and the char/string sugar. Kept as hand-written SURFACE TEXT, not
# round-tripped through a committed tasks/*.json and surface.print_task
# (fewshot_text's v1 path, below): the printer never emits 'a'/"abc" (SPEC.md
# "Strings as sequences of code points"; surface.py prints only the plain
# int/seq literals they expand to), so a canonical print of these two tasks
# would show the model [72, 101, ...] instead of "Hello, " and teach nothing
# about the sugar the pool's v2 strings need. Each is verified well-formed
# (surface.parse then fuzz_lower.check_wf) and its own tests run through
# interp in test_mbpp_dfy.py; neither is committed under tasks/.
FEWSHOT_V2_EXTRA = [
    ("greet", """\
t 1
gate quantifiers
task greet(name: seq) returns (r: seq)
  ensures len(r) == len(name) + 7
  ensures r[0..7] == "Hello, "
  ensures r[7..len(r)] == name
{
  r := "Hello, " + name;
}
"""),
    ("extract_digits", """\
t 1
gate loops
task extract_digits(s: seq) returns (r: seq)
  ensures len(r) <= len(s)
  ensures forall k in [0, len(r)) . r[k] >= '0' and r[k] <= '9'
{
  r := [];
  var i: int := 0;
  while i < len(s)
    invariant 0 <= i
    invariant i <= len(s)
    invariant len(r) <= i
    invariant forall k in [0, len(r)) . r[k] >= '0' and r[k] <= '9'
    decreases len(s) - i
  {
    if s[i] >= '0' and s[i] <= '9' {
      r := r + [s[i]];
    } else {
    }
    i := i + 1;
  }
}
"""),
]

# GRAMMAR_V3 is GRAMMAR_V2 plus SPEC.md "The string library (v1)" (stated
# 2026-09-11): the sixteen v1 members, written Python's own method
# syntax, and the RULES paragraph's blanket "no string library" line
# replaced by the precise not-in-v1 list (so the model is told what DOES
# exist, not only what does not). A separate constant, not a patch to
# GRAMMAR_V2, so --prompt v1 and v2 stay byte-for-byte what they always
# were.
GRAMMAR_V3 = """\
t is a tiny verified language. A t task is written like this:

    t 0                            (t 1 when the task uses locals, loops,
                                    seq, quantifiers, spec funs or recursion)
    gate loops                     (t 1 only: loops | recursion | quantifiers)
    task NAME(p1: int, p2: seq) returns (r: int)
      requires EXPR                (zero or more; conjoined)
      ensures EXPR                 (one or more; conjoined; the contract)
      decreases EXPR               (only when the task calls itself)
    spec fun F(a: int): int         (optional helper for the spec, t 1 only)
      decreases a
    = EXPR
    {
      STATEMENTS
    }

Types: int (unbounded mathematical integer), bool, seq (a sequence of ints;
usable as a parameter, a return, or a local, t 1 only). Exactly one return,
int, bool, or seq. Every path through the body must assign the return
variable.

Statements:  r := EXPR;    var i: int := EXPR;    var a: seq := EXPR;
             if EXPR { ... } else { ... }
             while EXPR invariant EXPR ... decreases EXPR { ... }
Every while needs invariants strong enough to prove the ensures at exit and
one decreases expression that is >= 0 and strictly decreases. `else { }` may
be empty but must be present.

Expressions: integer literals, true, false, names, ( ), + - * (no division,
no modulo, no shifts), unary -, == != < <= > >=, not, and, or, ==> (implies),
if C then A else B, len(s), s[i], forall i in [lo, hi) . BODY,
exists i in [lo, hi) . BODY, F(args) for a spec fun.

SEQUENCES: [e1, ..., en] is a sequence literal, any number of int elements,
[] the empty sequence. s + t concatenates two sequences (the same + used on
numbers; t picks the meaning from the types on either side, an int-and-seq
+ is ill-typed). s[a..b] is the slice from position a up to but not
including b, defined only when 0 <= a <= b <= len(s); s[a..] means
s[a..len(s)] and s[..b] means s[0..b]. s[i := v] is s with position i
replaced by v (same range rule); seq(n, v) is n copies of v. Two sequences
are == when they have the same length and the same element at every
position.

STRINGS: t has no string type; a string is a seq of Unicode code points.
'a' is a character literal, its code point (so 'a' is 97), and "abc" is a
string literal, the sequence [97, 98, 99]; "" is the empty string, the same
value as []. Escapes \\n \\t \\r \\0 \\' \\\\, and inside "..." also \\", spell
the usual control characters and the quote marks. len, s[i], +, a slice,
and == already work on a string because a string is a seq.

THE STRING LIBRARY (v1): written Python's own method syntax, every member
total (defined for every input):
    s.split()            seq -> seq<seq>: runs of whitespace separate,
                          leading/trailing whitespace dropped, no row
                          empty; split("") == [].
    s.split(c)            seq, int -> seq<seq>: split on one code point c,
                          every occurrence separates, empty rows kept.
    sep.join(rows)        seq<seq>, seq -> seq: sep between consecutive
                          rows of `rows`.
    tostr(n)              int -> seq: decimal digits, '-' for negative n.
    s.count(t)             seq, seq -> int: non-overlapping occurrences of
                          t in s, left to right.
    s.find(t)              seq, seq -> int: least index where t occurs in
                          s, -1 when it does not.
    s.strip() / s.lstrip() / s.rstrip()   seq -> seq: whitespace trimmed
                          at both ends / the left / the right.
    s.replace(t, u)         seq, seq, seq -> seq: every occurrence of t
                          replaced by u, left to right.
    s.lower() / s.upper()   seq -> seq: ASCII letters cased, every other
                          code point unchanged.
    s.isdigit() / s.isalpha() / s.isupper() / s.islower()   seq -> bool.
    s.startswith(t) / s.endswith(t)   seq, seq -> bool.
A library member in specification position (an ensures, a requires, a spec
fun body) is the same function: `ensures len(s.split(c)) == s.count([c]) +
1` is valid.

RULES THE PARSER ENFORCES. These operators and names DO NOT EXIST in t and
make the task unparseable: / % ** ^ & | << >> bin abs min max pow sum
range. There are no floats, tuples, arrays, dictionaries, sets, or
comments. Outside the sixteen string-library members above, in the forms
shown, nothing else from Python's string library exists in t: no format,
no f-strings, no int(x, base), no strip/lstrip/rstrip with a `chars`
argument, no split on a separator longer than one code point, no
splitlines, no zfill/center/ljust/rjust, no title/capitalize/swapcase, no
partition, no encode -- write what it would have done with the members
above, the sequence operations, a loop, or a spec fun.
Quantifier ranges are half-open: `forall i in [lo, hi) . P` means
lo <= i < hi. Every `if` has both branches: `if C { ... } else { ... }`,
with `else { }` when there is nothing to do. A task that calls itself
needs `gate recursion` and a `decreases EXPR` line after its ensures, and
its ensures may not mention the task's own name (use a spec fun). A
condition is a bool expression: write `r := (a == b);`, never `r := a == b
? ...`. Loop variables are declared with `var i: int := 0;` and sequence
locals with `var a: seq := EXPR;`.

Division and modulo are not in the language. If the problem needs them,
compute the quantity with a loop of repeated subtraction, or define it with
a recursive spec fun; never write / or %.

The ensures must say what the result IS, not merely that it exists; a spec
the tests would disagree with is wrong, and `ensures true` is worthless.
requires must admit every input the tests use. Encode a list or a string as
a seq of ints (the notation's "..." and 'x' are sugar for exactly that) and
a yes/no answer as bool.

Reply with exactly one t task inside a ```t fenced block and nothing else.
"""

# Two more few-shot tasks for --prompt v3, using the string library
# GRAMMAR_V3 adds. Unlike FEWSHOT_V2_EXTRA (hand-written text: v2's two
# examples use the char/string SUGAR surface.print_task never emits),
# these use only the library's Python-method notation, which
# surface.print_task prints exactly as written, so they are read straight
# from the committed, verified tasks (SPEC.md "The string library (v1)":
# measured via harness.twin_cached, both real/twin-witnessed), the same
# way FEWSHOT's five are.
FEWSHOT_V3_EXTRA = ["word_count", "split_join"]


# ---------------------------------------------------------------- prompt v4 --
# v4 is v3 with four corrections, applied to v3's own text so the two cannot drift apart. Three of them come
# from t/FUNNEL-2026-09-18.md, which counted what models reach for and the parser refuses; the first is a
# plain error that every answer set in this repository was generated under.
#
# 1. DIVISION AND MODULO. v1, v2 and v3 all say "no division, no modulo" and list `/` and `%` among the
#    operators that "DO NOT EXIST in t". They have existed since 2026-09-08 (SPEC.md "Division and modulo",
#    surface.py's _MUL_OPS, Euclidean, undefined at a zero divisor). So every model this project has ever run
#    was told to avoid two operators the language has, on a corpus where 163 of 785 census programs need them
#    (t/LIFTER-DECISIONS.md, decision 20). Nothing measured before 2026-09-19 saw a model that knew.
# 2. SPEC FUNCTIONS COME BEFORE THE BODY. 18.5 percent of refused replies write them after the closing brace.
# 3. COMPARISONS DO NOT CHAIN. `0 <= i < n` is refused; the conjunction is not.
# 4. NO COMMENTS, of any kind. 10 percent of refused replies carry one.
_V4_FIXES = (
    ("+ - * (no division,\nno modulo, no shifts)",
     "+ - * / % (/ and % are Euclidean division and\nmodulo, undefined only when the divisor is 0; no shifts)"),
    ("make the task unparseable: / % ** ^ & | << >> bin abs min max pow sum",
     "make the task unparseable: ** ^ & | << >> bin abs min max pow sum"),
)
GRAMMAR_V4 = GRAMMAR_V3
for _a, _b in _V4_FIXES:
    assert _a in GRAMMAR_V4, f"prompt v4 expected to find {_a[:40]!r} in v3"
    GRAMMAR_V4 = GRAMMAR_V4.replace(_a, _b)
GRAMMAR_V4 += """
WHERE THINGS GO, AND WHAT IS REFUSED (the four most common ways a reply is
thrown away, measured over 14,130 replies):
  * A `spec fun` goes BEFORE the `{` of the body, after the ensures lines,
    never after the closing `}`.
  * Comparisons do not chain: write `0 <= i and i < n`, not `0 <= i < n`.
  * There are no comments of any kind. Not `//`, not `#`.
  * Write the task and nothing else: no prose before it, no explanation
    after it.
"""


# Prompt v5: v4 plus a grammar-guidance block. WS-21 move 2 is "prompt fixes that
# need no grammar", and this is the one intervention with a published effect size on
# exactly this failure. PostcondBench (arXiv:2605.03356) attributes 54 percent of
# incorrect postconditions to specification-language misuse and measures a block of
# "grammar guidance ... summarized from the official documentation, including an
# explanation of the specification language / API in use, with brief examples"
# moving Claude-4.5 from Corr@1 0.629 to 0.814 and Comp@1 0.207 to 0.283.
# FormalBench (aclanthology.org/2025.acl-long.1068) measures invalid responses at 25
# percent zero-shot, 5 percent few-shot and 1 percent least-to-most.
#
# Scoped deliberately to FORMAL SYNTAX and not to prose about the problem, because
# the same literature has the negative result: Vericoding (arXiv:2509.22908) tested
# adding a natural-language description and found "no statistically significant
# performance improvement (indeed, the results seem to be slightly worse on
# average)", and nl2postcond (arXiv:2310.01831) found including the reference
# solution did not significantly change correctness. The gain is from showing the
# model what well-formed t looks like.
#
# It does NOT put the problem's own assertions in the prompt. That is the tempting
# next step and it is where CLEVER (arXiv:2505.13938) warns of leakage, models
# copying an executable specification into the implementation and proving it
# trivially; Vericoding lists implementation leakage from the spec as its third
# cheating pattern. If tried, it is a separate registered arm.
GRAMMAR_V5 = GRAMMAR_V4 + """
THE SHAPE OF A TASK, ONCE, IN FULL (this is the whole grammar you need):

  t <version>
  [gate loops]
  task <name>(<param>: <type>, ...) returns (<r>: <type>)
    [requires <BoolExpr>]        zero or more, each on its own line
    [ensures  <BoolExpr>]        one or more: this is the specification
  [spec fun <f>(<x>: <type>): <type>     a helper, BEFORE the body's `{`
     [decreases <IntExpr>]
   = <Expr>]
  {
    <statements>
  }

TYPES: int, bool, seq, seq<seq>, (int, int). No float, no map, no set, no class.
OPERATORS: + - * / % on int; == != < <= > >= ; and or not ==> ; forall/exists over
  a bounded range `forall i in [0, n) . P(i)`; len(s), s[i], s[a..b], s[i := v],
  seq(n, v), [a, b]; p.0 and p.1 on a pair.
STATEMENTS: `x := e;`  `var x: T := e;`  `if c { } else { }`  `return e;`
  `while c invariant I decreases D { }`

THREE SHAPES THAT ARE REFUSED AND ARE THE COMMONEST WAY A REPLY IS LOST:
  * `let x := e in ...` is not t. Write `var x: int := e;` as a statement.
  * A list comprehension is not t. Write the loop, with its invariant.
  * A method call with a dot, `s.foo()`, is not t except for the string members.
"""


def fewshot_text(version: str = "v1") -> str:
    if version not in PROMPT_VERSIONS:
        raise ValueError("prompt version must be one of %s, got %r" % (", ".join(PROMPT_VERSIONS), version))
    parts = []
    for name in FEWSHOT:
        task = harness.load(tasks_io.find(HERE / "tasks", name))
        parts.append("```t\n" + surface.print_task(task).rstrip() + "\n```")
    if version in ("v2", "v3", "v4", "v5"):
        for _, text in FEWSHOT_V2_EXTRA:
            parts.append("```t\n" + text.rstrip() + "\n```")
    if version in ("v3", "v4", "v5"):
        for name in FEWSHOT_V3_EXTRA:
            task = harness.load(tasks_io.find(HERE / "tasks", name))
            parts.append("```t\n" + surface.print_task(task).rstrip() + "\n```")
    return "\n\n".join(parts)


def signature_words(entry: dict, surface: bool = False) -> tuple[int, str, str]:
    """(number of parameters, their kinds, the result's kind) as the prompt states them, read
    from the problem's first test. `surface` spells a nested sequence as the language does
    (`seq<seq>`, prompt s2); without it the pool's own kind names are printed, as every prompt
    before s2 did. A value read at its own type (t/typed_values.py) is spelled as t spells the
    type, and a datatype the question needs is named, with its declaration after the result."""
    args = entry["points"][0]["args"]
    ret = entry["points"][0]["expected"][0]
    if any(typed_values.is_typed(k) for k in [a[0] for a in args] + [ret]):
        kinds = [a[0] for a in args] + [ret]
        names = typed_values.declarations([typed_values.type_of_kind(k) for k in kinds if typed_values.is_typed(k)])

        def word(k):
            if typed_values.is_typed(k):
                return typed_values.words(typed_values.type_of_kind(k), names)
            return SURFACE_KIND.get(k, k) if surface else k
        said = word(ret) + (" (declare before `t 1`: " + "; ".join(d for _n, d in names.values()) + ")" if names else "")
        return len(args), ", ".join(word(a[0]) for a in args), said
    if surface:
        return len(args), ", ".join(SURFACE_KIND.get(a[0], a[0]) for a in args), SURFACE_KIND.get(ret, ret)
    return len(args), ", ".join(a[0] for a in args), ret


def build_prompt(entry: dict, version: str = "v1") -> list[dict]:
    if version not in PROMPT_VERSIONS:
        raise ValueError("prompt version must be one of %s, got %r" % (", ".join(PROMPT_VERSIONS), version))
    r = entry["rec"]
    tests = "\n".join(r["test_list"])
    arity, kinds, ret = signature_words(entry, surface=version == "s2")
    user = (f"Problem: {r['text'].strip()}\n\nTests:\n{tests}\n\n"
            f"Write the t task named `{entry['fn']}` with {arity} parameter(s) "
            f"of type(s) {kinds}, in the order the tests pass them, returning "
            f"{ret}. The tests must pass and the ensures must specify the "
            f"result.")
    if version in ("s1", "s2"):
        return [{"role": "system", "content": STUDENT_SYSTEM}, {"role": "user", "content": user}]
    grammar = (GRAMMAR_V5 if version == "v5" else GRAMMAR_V4 if version == "v4"
               else GRAMMAR_V3 if version == "v3"
               else GRAMMAR_V2 if version == "v2" else GRAMMAR)
    return [{"role": "system", "content": grammar + "\nExamples of complete t tasks:\n\n" + fewshot_text(version)},
            {"role": "user", "content": user}]


def with_reference(messages: list[dict], version: str = "v5") -> list[dict]:
    """The same question for a writer that has never seen `t`: the language's reference and worked examples (prompt
    v5's system text, the one every prompted baseline is measured with) put before the question's own instruction."""
    reference = GRAMMAR_V5 + "\nExamples of complete t tasks:\n\n" + fewshot_text(version)
    own = [m["content"] for m in messages if m["role"] == "system"]
    return ([{"role": "system", "content": reference + ("\n\n" + own[0] if own else "")}]
            + [m for m in messages if m["role"] != "system"])


# -------------------------------------------------------------- generate --

def llama_gbnf(grammar: str) -> str:
    """t.gbnf as llama.cpp's grammar parser reads it. llama.cpp ends a rule at a newline unless the newline is
    inside parentheses or follows a `|` ("a newline after an alternate marker | will continue the current rule",
    github.com/ggml-org/llama.cpp grammars/README.md); t.gbnf starts its continuation lines with the `|`, which
    xgrammar reads and llama.cpp refuses ("expecting name"). Joining each such line to the one before changes
    only whitespace between symbols, so the language is the same."""
    return re.sub(r"\n[ \t]+\|", " |", grammar)


def chat(host: str, model: str, messages: list[dict], options: dict, timeout: float, api: str = "ollama",
         flavour: str = "vllm") -> dict:
    """One reply, from Ollama's own API or from an OpenAI-shaped one (vLLM, 2026-09-18). The reply is returned
    in Ollama's shape either way, so every caller and every raw record keeps the same fields."""
    if api == "openai":
        # host may be a bare host:port (a local vLLM) or a full base URL (a hosted API, 2026-09-18):
        #   --api openai --host https://api.openai.com/v1 --model <name>, with the key in T_API_KEY
        base = host if host.startswith(("http://", "https://")) else f"http://{host}/v1"
        body = {"model": model, "stream": False, "messages": messages,
                "temperature": options.get("temperature", 0),
                "max_tokens": options.get("num_predict", 1024)}
        if options.get("seed") is not None:
            body["seed"] = options["seed"]
        if options.get("grammar"):
            # WS-21: decode against t's own grammar, so the reply cannot be something the parser would refuse.
            # vLLM passes this to xgrammar; the reply is then the task alone, with no prose and no code fence,
            # which is why find_block() has to take a bare task as well (2026-09-18).
            if flavour == "llamacpp":
                body["grammar"] = options["grammar"]          # llama-server's own field (tools/server/README.md)
            else:
                body["structured_outputs"] = {"grammar": options["grammar"]}
        if flavour == "llamacpp":
            # 2026-10-01: llama-server reads these sampler fields beside the OpenAI ones (tools/server/README.md);
            # min_p 0 is Ollama's default, so a reference sampled through Ollama and through llama-server is
            # sampled alike (llama-server's own default is 0.05)
            for key in ("top_p", "top_k", "repeat_penalty"):
                if options.get(key) is not None:
                    body[key] = options[key]
            body["min_p"] = 0.0
        req = urllib.request.Request(base.rstrip("/") + "/chat/completions",
                                     data=json.dumps(body).encode("utf-8"),
                                     headers={"Content-Type": "application/json",
                                              "Authorization": "Bearer " + os.environ.get("T_API_KEY", "none")})
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            d = json.loads(resp.read().decode("utf-8"))
        ch = (d.get("choices") or [{}])[0]
        usage = d.get("usage") or {}
        # content is null when a reasoning model spends the whole budget thinking (Bedrock's OpenAI-compatible
        # endpoint returns {"content": null, "reasoning": ...}, 2026-10-03): no answer, recorded as an empty one
        return {"message": {"content": (ch.get("message") or {}).get("content") or ""},
                "prompt_eval_count": usage.get("prompt_tokens"),
                "eval_count": usage.get("completion_tokens"),
                "done_reason": ch.get("finish_reason")}
    body = {"model": model, "stream": False, "messages": messages, "options": options}
    if "think" in options:
        # Ollama's `think` is a field of the request, not a sampling option (docs/api.md: "for
        # thinking models, should the model think before responding?"). A thinking model left to
        # its default spends the whole reply budget in `message.thinking` and returns empty
        # content (measured 2026-10-01 on qwen3.5:2b: 200 tokens of thinking, content ''), which
        # is why an earlier thinking set read 0. The record keeps it under options so two answer
        # sets decoded differently are never mixed.
        body["options"] = {k: v for k, v in options.items() if k != "think"}
        body["think"] = options["think"]
    req = urllib.request.Request(f"http://{host}/api/chat", data=json.dumps(body).encode("utf-8"),
                                 headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def model_digest(host: str, model: str) -> str:
    try:
        req = urllib.request.Request(f"http://{host}/api/show", data=json.dumps({"model": model}).encode(),
                                     headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=60) as resp:
            d = json.loads(resp.read().decode("utf-8"))
        det = d.get("details", {})
        return json.dumps({k: det.get(k) for k in ("family", "parameter_size", "quantization_level")},
                          sort_keys=True) + " sha256:" + hashlib.sha256(json.dumps(d.get("modelfile", ""), sort_keys=True).encode()).hexdigest()[:16]
    except (urllib.error.URLError, OSError, ValueError):
        return "unknown"


# Two generators answered qwen235-v6new at the same time on 2026-09-20 and 15
# of its raw records came out torn: a whole shorter record with the tail of a
# longer one for the same problem after it (t/DATA-r12.md). Path.write_text
# opens with O_TRUNC and renames nothing, so when both had opened raw/<id>.json
# the second writer landed over the first. Two rules close that: a record is
# written to a temp file in the same directory and renamed into place, which is
# an atomic operation on POSIX when both paths share a filesystem
# (docs.python.org/3/library/os.html#os.replace); and one advisory lock per tag
# (docs.python.org/3/library/fcntl.html, flock LOCK_EX | LOCK_NB) makes a
# second generator on the same tag refuse to start instead of interleaving.
LOCK_NAME = ".generate.lock"


def write_record(path: Path, record: dict) -> None:
    """Write one raw record whole: a reader sees the old file or the new one, never a cut."""
    tmp = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    tmp.write_text(json.dumps(record, indent=1), encoding="utf-8")
    os.replace(tmp, path)


def tag_lock(d: Path):
    """The held lock file for one tag's raw/, or None when another generator holds it.

    The caller keeps the returned file open for as long as it writes; closing
    it releases the lock. flock is per open file description, so a second open
    of the same file in the same process is refused too, which is what the
    test relies on. Windows has no fcntl: there the first byte of the (empty)
    lock file is locked with msvcrt.locking(LK_NBLCK), which likewise raises
    OSError at once when another handle holds it, and is released on close."""
    fh = open(d / "raw" / LOCK_NAME, "a+")
    try:
        if fcntl is not None:
            fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        else:
            fh.seek(0)
            msvcrt.locking(fh.fileno(), msvcrt.LK_NBLCK, 1)
    except OSError:
        fh.close()
        return None
    return fh


# 2026-09-15: --jobs N asks N problems at once (a vLLM server batches them;
# ollama would serialize them). Records are per problem, written whole, and
# identical in shape to a sequential run; temperature 0 with a fixed seed.
def cmd_generate(args) -> int:
    d = outdir(args.tag or args.model)
    lock_fh = tag_lock(d)
    if lock_fh is None:
        print(f"generate: another generator holds {d / 'raw' / LOCK_NAME}; refusing to write "
              f"the same answer set twice at once (2026-09-20 tore 15 records that way)", file=sys.stderr)
        return 2
    try:
        return _generate(args, d)
    finally:
        lock_fh.close()


def _generate(args, d: Path) -> int:
    P = pool(args.pool)
    ids = [i for i in sorted(P) if i >= getattr(args, "min_id", 0)]
    # 2026-09-18: two machines answer the same pool, each taking its own half, so the work is split rather than
    # duplicated (t/lab_gpu.sh gives the lab workstation the upper half)
    if getattr(args, "ids_file", ""):
        want = {int(x) for x in Path(args.ids_file).read_text().split()}
        ids = [i for i in ids if i in want]
    if args.limit:
        ids = ids[:args.limit]
    options = {"temperature": args.temperature, "seed": args.seed, "num_ctx": args.num_ctx,
               "num_predict": args.num_predict}
    # 2026-10-01: a reference model has to be sampled the way the student is (t/student_generate.py:
    # nucleus 0.95, no top-k, no repetition penalty). Ollama's own defaults are top_p 0.9, top_k 40,
    # repeat_penalty 1.1; these are sent only when asked for, so every earlier answer set's
    # recorded options stay what they were.
    for key in ("top_p", "top_k", "repeat_penalty"):
        if getattr(args, key, None) is not None:
            if getattr(args, "api", "ollama") != "ollama" and getattr(args, "flavour", "vllm") != "llamacpp":
                raise SystemExit(f"generate: --{key.replace('_', '-')} is sent in Ollama's options and llama-server's; "
                                 "not wired for vLLM")
            options[key] = getattr(args, key)
    if getattr(args, "think", None) is not None:
        if getattr(args, "api", "ollama") != "ollama":
            raise SystemExit("generate: --think is Ollama's request field; an OpenAI-shaped server takes its "
                             "own switch (not wired here)")
        options["think"] = args.think == "on"
    if getattr(args, "grammar", ""):
        gpath = Path(args.grammar)
        # the comments are ours, not xgrammar's
        options["grammar"] = "\n".join(line for line in gpath.read_text(encoding="utf-8").splitlines()
                                       if not line.lstrip().startswith("#"))
        if getattr(args, "flavour", "vllm") == "llamacpp":
            options["grammar"] = llama_gbnf(options["grammar"])
        options["grammar_sha256"] = hashlib.sha256(options["grammar"].encode("utf-8")).hexdigest()[:16]
        if getattr(args, "api", "ollama") != "openai":
            print("generate: --grammar needs --api openai (vLLM); ignoring it", file=sys.stderr)
            options.pop("grammar")
    digest = model_digest(args.host, args.model)
    todo = [tid for tid in ids if not (d / "raw" / f"{tid}.json").exists()]
    state = {"asked": 0, "done": len(ids) - len(todo), "failed": []}
    t_start = time.monotonic()
    lock = threading.Lock()

    def one(tid: str) -> None:
        messages = build_prompt(P[tid], args.prompt)
        t0 = time.monotonic()
        try:
            resp = chat(args.host, args.model, messages, options, args.timeout, getattr(args, "api", "ollama"),
                        getattr(args, "flavour", "vllm"))
        except (urllib.error.URLError, OSError) as e:
            print(f"generate: task {tid}: no answer from {args.host}: {e}", file=sys.stderr)
            with lock:
                state["failed"].append(tid)
            return
        wall = time.monotonic() - t0
        record = {"task_id": tid, "fn": P[tid]["fn"], "model": args.model, "digest": digest,
                  "pool_version": args.pool, "prompt_version": args.prompt,
                  "options": options, "messages": messages,
                  "reply": resp.get("message", {}).get("content", ""),
                  "prompt_tokens": resp.get("prompt_eval_count"),
                  "reply_tokens": resp.get("eval_count"),
                  "eval_s": round((resp.get("eval_duration") or 0) / 1e9, 3),
                  "wall_s": round(wall, 3), "done_reason": resp.get("done_reason")}
        write_record(d / "raw" / f"{tid}.json", record)
        with lock:
            state["asked"] += 1
            state["done"] += 1
            asked = state["asked"]
            if asked % 10 == 0 or asked == 1:
                el = time.monotonic() - t_start
                print(f"generate: {state['done']}/{len(ids)} ({asked} asked this run, {el:.0f} s, "
                      f"{el / asked:.1f} s each)", flush=True)

    jobs = max(1, getattr(args, "jobs", 1) or 1)
    if jobs == 1:
        for tid in todo:
            one(tid)
            if state["failed"]:
                return 2
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
            list(ex.map(one, todo))
    print(f"generate: {state['done']} of {len(ids)} problems have a reply on disk")
    return 2 if state["failed"] else 0


# --------------------------------------------------------------- extract --

FENCE = re.compile(r"```(?:t|text)?\s*\n(.*?)```", re.S)
HEAD = re.compile(r"(?m)^t [01]\b")


def find_block(reply: str) -> str | None:
    m = FENCE.search(reply)
    if m:
        return m.group(1)
    m = HEAD.search(reply)
    if m:
        return reply[m.start():]
    return None


def rename_task(task: dict, new: str) -> dict:
    """Rename the task and every self-call in its body and spec."""
    old = task["name"]
    # an explicit stack, not recursion: one answer under the grammar nests deeper than Python's recursion limit
    # and stopped a whole set's extraction (phi4-mini-ref-v5-g-k10-s4, 2026-10-03)
    stack = [task["body"], task.get("ensures", []), task.get("requires", []), task.get("spec_funs", [])]
    while stack:
        node = stack.pop()
        if isinstance(node, dict):
            if "call" in node and isinstance(node["call"], dict) and node["call"].get("fun") == old:
                node["call"]["fun"] = new
            stack.extend(node.values())
        elif isinstance(node, list):
            stack.extend(node)
    task["name"] = new
    return task


def cmd_extract(args) -> int:
    return extract_tag(outdir(args.model), getattr(args, "promote_header", False))


def extract_tag(d: Path, promote_header: bool = False) -> int:
    """Extract every raw record of one answer set into tasks/ and extract.json.

    Every record is parsed before any task is written. On 2026-09-20 the walk
    below crashed at the first torn record of qwen235-v6new, leaving 121 tasks
    on disk and no extract.json; the grade that followed took those 121 as the
    whole set. A raw file that does not parse (json.JSONDecodeError, "Extra
    data", docs.python.org/3/library/json.html) now refuses the extraction by
    name, and a task file left by an earlier extraction that this one did not
    produce is removed, so tasks/ is exactly what extract.json describes."""
    raw_paths = sorted((d / "raw").glob("*.json"), key=lambda p: int(p.stem))
    records, torn = [], []
    for rec_path in raw_paths:
        try:
            records.append(json.loads(rec_path.read_text(encoding="utf-8")))
        except ValueError as e:
            torn.append(f"{rec_path.name}: {str(e)[:120]}")
    if torn:
        print(f"extract: {len(torn)} of {len(raw_paths)} raw records do not parse; nothing written. "
              f"Repair or move them aside first (t/DATA-r12.md has the procedure):", file=sys.stderr)
        for line in torn:
            print("  " + line, file=sys.stderr)
        return 2
    results, written = {}, set()
    for rec in records:
        tid = rec["task_id"]
        entry = {"task_id": tid, "fn": rec["fn"], "reply_tokens": rec.get("reply_tokens"),
                 "done_reason": rec.get("done_reason")}
        block = find_block(rec["reply"])
        if block is None:
            entry["stage"] = "no-block"
            results[tid] = entry
            continue
        entry["block_sha256"] = hashlib.sha256(block.encode("utf-8")).hexdigest()[:16]
        try:
            task = surface.parse(block)
        except surface.SurfaceError as e:
            entry["stage"] = "parse"
            entry["why"] = str(e)[:200]
            results[tid] = entry
            continue
        except Exception as e:                                  # noqa: BLE001
            entry["stage"] = "parse"
            entry["why"] = f"{type(e).__name__}: {e}"[:200]
            results[tid] = entry
            continue
        entry["model_name"] = task.get("name")
        prefix = (f"apps_{int(tid) - APPS_BASE}" if int(tid) >= APPS_BASE else
                  f"he_{int(tid) - HUMANEVAL_BASE}" if int(tid) >= HUMANEVAL_BASE else f"mbpp_{tid}")
        name = f"{prefix}__{rec['fn']}"
        if not fuzz_lower.NAME_RE.match(name):
            name = prefix
        task = rename_task(task, name)
        try:
            errs = fuzz_lower.check_wf(task)
        except Exception as e:                                  # noqa: BLE001
            errs = [f"check_wf raised {type(e).__name__}: {e}"[:200]]
        if errs and promote_header and task.get("t") == 0:
            # The format line is bookkeeping the body determines: v1 is a strict superset of v0
            # (SPEC.md, "v1: the three gates"), so a task that states `t 0` and uses a v1 form is
            # the same program under `t 1`. Scoring that line as the model's failure measures
            # the instrument, not the answer: the operator's own study found half of a benchmark
            # gain was an adapter learning the import line its verifier demanded ("Automated
            # Oracles Are Not Enough", the typing-import decomposition), and EvalPlus normalises
            # model output before grading for the same reason (evalplus/sanitize.py). Opt-in and
            # recorded on the answer; everything after this line checks the promoted program in
            # full, so nothing is admitted that was not proved as written.
            promoted = dict(task, t=1)
            try:
                errs1 = fuzz_lower.check_wf(promoted)
            except Exception as e:                              # noqa: BLE001
                errs1 = [f"check_wf raised {type(e).__name__}: {e}"[:200]]
            if not errs1:
                task, errs = promoted, []
                entry["header_promoted"] = True
        if errs:
            entry["stage"] = "wf"
            entry["why"] = "; ".join(errs)[:300]
            results[tid] = entry
            continue
        entry["stage"] = "task"
        entry["name"] = name
        entry["t"] = task["t"]
        entry["gate"] = task.get("gate")
        entry["params"] = [p["type"] for p in task["params"]]
        entry["returns"] = task["returns"][0]["type"]
        entry["loops"] = _count(task["body"], "while")
        entry["selfcall"] = fuzz_lower._self_calls(task["body"], name)
        (d / "tasks" / f"{name}.json").write_text(json.dumps(task, indent=1), encoding="utf-8")
        written.add(f"{name}.json")
        results[tid] = entry
    stale = sorted(p for p in (d / "tasks").glob("*.json") if p.name not in written)
    for p in stale:
        p.unlink()
    (d / "extract.json").write_text(json.dumps(results, indent=1), encoding="utf-8")
    stages = {}
    for e in results.values():
        stages[e["stage"]] = stages.get(e["stage"], 0) + 1
    print(f"extract: {len(results)} replies; " + ", ".join(f"{k} {v}" for k, v in sorted(stages.items()))
          + (f"; removed {len(stale)} stale task file(s) from an earlier extraction" if stale else ""))
    return 0


def _count(body, key) -> int:
    n = 0
    for s in body:
        if key in s:
            n += 1
        if "while" in s:
            n += _count(s["while"]["body"], key)
        elif "if" in s:
            n += _count(s["if"]["then"], key) + _count(s["if"]["else"], key)
    return n


# ----------------------------------------------------------------- tests --

NESTED_SEQ = {"seq": "seq"}                     # surface.py's `seq<seq>` (SPEC.md "Nested sequences")


def kind_fits(kind: str, val, ptype) -> bool:
    """Whether a pool argument can be read at the parameter type."""
    try:
        argument_value(kind, val, ptype, {}, False)
    except typed_values.Unreadable:
        return False
    return True


def argument_value(kind, value, ty, datatypes, character):
    if character and kind == "int" and ty == "seq" and isinstance(value, int):
        value = [value]
    if kind == "seq-of-seq" and ty == "seq":
        # A plain sequence parameter can carry opaque rows for length and indexing.
        ty = NESTED_SEQ
    return typed_values.read_at(value, ty, datatypes)


def bind_point(task: dict, point: dict) -> tuple[dict | None, dict | None]:
    """Bind each argument and check the expected result against the task signature."""
    params = task["params"]
    args = point["args"]
    if len(args) != len(params):
        return None, {"verdict": "arity", "why": f"{len(args)} args for {len(params)} params"}
    env = {}
    dts = typed_values.datatypes_of(task)
    for i, (p, (kind, val)) in enumerate(zip(params, args)):
        ty = p["type"]
        try:
            env[p["name"]] = argument_value(kind, val, ty, dts, i in point.get("char_args", ()))
        except typed_values.Unreadable as why:
            detail = f"{p['name']} is {ty}, test passes {kind}"
            if typed_values.is_typed(kind):
                label = typed_values.words(typed_values.type_of_kind(kind))
                detail = f"{p['name']} is {_type_words(ty)}, test passes {label} ({why})"
            return None, {"verdict": "type", "reason": "input has no t value", "why": detail}
    try:
        expected_value(task, point)
    except typed_values.Unreadable as why:
        ty = _type_words(task["returns"][0]["type"])
        kind = point["expected"][0]
        detail = f"the result is {ty}: {why}"
        if typed_values.is_typed(kind):
            label = typed_values.words(typed_values.type_of_kind(kind))
            detail = f"the result is {ty}, the test expects {label} ({why})"
        return None, {"verdict": "type", "reason": "reference result has no t value", "why": detail}
    return env, None


def _type_words(ty) -> str:
    try:
        return surface._print_type(ty)
    except Exception:                                           # noqa: BLE001 -- words for a refusal, never a verdict
        return str(ty)


def expected_value(task: dict, point: dict):
    """Read the test's expected result with the task's declared return type."""
    kind, value = point["expected"]
    ty = task["returns"][0]["type"]
    if kind == "int" and point.get("char_expected") and ty == "seq" and isinstance(value, int):
        value = [value]
    return result_value(task, value)


def result_value(task, value, *, runtime=False):
    """Read a reference literal or an interpreter result at the same declared return type."""
    read = typed_values.runtime_value if runtime else typed_values.read_at
    return read(value, task["returns"][0]["type"], typed_values.datatypes_of(task))


def evaluate_point(task: dict, point: dict, *, env=None) -> dict:
    """Check an example at its bound t input, reading the source arguments when no binding is supplied."""
    if env is None:
        env, refusal = bind_point(task, point)
        if refusal is not None:
            return refusal
    ret = task["returns"][0]["name"]
    funs = interp.funs_of(task, task["body"])
    st = interp.St()
    try:
        if not all(interp.ev(c, env, funs, st) for c in task.get("requires", [])):
            return {"verdict": "requires-excluded"}
        env2 = dict(env)
        env2[ret] = None
        interp.exec_body(task["body"], env2, funs, st)
        got = env2[ret]
    except interp.Undef as u:
        return {"verdict": "undefined", "why": str(u)[:120]}
    except (interp.Budget, RecursionError) as b:
        return {"verdict": "budget", "why": str(b)[:120]}
    except (TypeError, ValueError, KeyError, IndexError, AttributeError) as c:
        # 2026-09-16: a locallm answer that check_wf admitted multiplied a seq by
        # a pair and crashed the whole stage; a crash on one candidate is that
        # candidate failing, recorded with the interpreter's message
        return {"verdict": "crash", "why": f"{type(c).__name__}: {c}"[:120]}
    expected = expected_value(task, point)
    if got is None:
        return {"verdict": "undefined", "why": "no path assigned the return"}
    try:
        result = result_value(task, got, runtime=True)
    except typed_values.Unreadable as why:
        return {"verdict": "type", "reason": "candidate result has no t value", "why": str(why)}
    ok = typed_values.same_value(result, expected)
    return {"verdict": "pass" if ok else "fail", "got": got, "expected": expected}


def run_point(task: dict, point: dict) -> dict:
    """Report the typed comparison using the grading file's JSON representation."""
    result = evaluate_point(task, point)
    result.pop("reason", None)
    if "got" in result:
        result["got"] = interp._j(result["got"])
        kind, expected = point["expected"]
        if typed_values.is_typed(kind) or point.get("char_expected"):
            expected = interp._j(result["expected"])
        result["expected"] = expected
    return result


def cmd_tests(args) -> int:
    d = outdir(args.model)
    P = pool(args.pool)
    ext = json.loads((d / "extract.json").read_text(encoding="utf-8"))
    results = {}
    for tid_s, e in ext.items():
        if e["stage"] != "task":
            continue
        tid = int(tid_s)
        task = harness.load(d / "tasks" / f"{e['name']}.json")
        pts = [run_point(task, p) for p in P[tid]["points"]]
        verdicts = [p["verdict"] for p in pts]
        if all(v == "pass" for v in verdicts):
            overall = "pass"
        elif any(v in ("arity", "type") for v in verdicts):
            overall = "signature"
        elif any(v in ("fail", "crash") for v in verdicts):
            overall = "fail"
        elif any(v == "requires-excluded" for v in verdicts):
            overall = "requires-excluded"
        else:
            overall = "undefined"
        results[tid] = {"name": e["name"], "overall": overall, "points": pts}
    (d / "tests.json").write_text(json.dumps(results, indent=1), encoding="utf-8")
    tally = {}
    for r in results.values():
        tally[r["overall"]] = tally.get(r["overall"], 0) + 1
    print(f"tests: {len(results)} tasks; " + ", ".join(f"{k} {v}" for k, v in sorted(tally.items())))
    return 0


# ----------------------------------------------------------------- table --

def parse_kernel_table(path: Path) -> tuple[list[str], dict[str, dict[str, str]]]:
    cols, rows = [], {}
    if not path.exists():
        return cols, rows
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if cells[0] == "task":
            cols = cells[1:]
            continue
        if not cols or len(cells) != len(cols) + 1 or set(cells[0]) <= {"-"}:
            continue
        rows[cells[0]] = dict(zip(cols, cells[1:]))
    return cols, rows


def cmd_table(args) -> int:
    d = outdir(args.model)
    P = pool(args.pool)
    ext = json.loads((d / "extract.json").read_text(encoding="utf-8"))
    tests = json.loads((d / "tests.json").read_text(encoding="utf-8")) if (d / "tests.json").exists() else {}
    cols, cells = parse_kernel_table(d / "kernels.md")
    raw_n = len(list((d / "raw").glob("*.json")))
    dfy_ids = set()
    try:
        import corpora
        if corpora.available(corpora.CORPUS_DIR):
            dfy_ids = set(mbpp_dfy.dfy_task_ids(corpora.CORPUS_DIR))
    except Exception:                                           # noqa: BLE001
        pass

    def counts_in(row: dict) -> int:
        return sum(1 for c in cols if row.get(c) == "verified / refuted")

    lines = []
    L = lines.append
    L(f"# The spec experiment on MBPP: {args.model}")
    L("")
    L("ROADMAP 12.6. One reply per problem, temperature 0, fixed seed; the")
    L("prompt is `spec_experiment.build_prompt` (grammar, five committed tasks")
    L("as examples, the problem text and its three assertions). Every stage")
    L("is a count, every refusal is named, and the two failures 12.6 keeps")
    L("apart are kept apart here: a task that VERIFIES with a REFUTED twin,")
    L("and a task that passes the problem's own tests.")
    L("")
    # stage counts
    stages = {}
    for e in ext.values():
        stages[e["stage"]] = stages.get(e["stage"], 0) + 1
    n_tasks = stages.get("task", 0)
    L("## Stages")
    L("")
    L("| stage | count |")
    L("|---|---:|")
    L(f"| MBPP problems whose tests are in t's fragment (the pool) | {len(P)} |")
    L(f"| replies recorded | {raw_n} |")
    L(f"| replies with a t block | {raw_n - stages.get('no-block', 0)} |")
    L(f"| blocks that parse | {n_tasks + stages.get('wf', 0)} |")
    L(f"| tasks that are well-formed (graded below) | {n_tasks} |")
    L("")
    if stages.get("parse") or stages.get("wf"):
        L("Refusals, by named reason:")
        L("")
        why = {}
        for e in ext.values():
            if e["stage"] in ("parse", "wf"):
                key = e["stage"] + ": " + re.sub(r"\d+", "N", e.get("why", "")).split(";")[0][:70]
                why[key] = why.get(key, 0) + 1
        for k, v in sorted(why.items(), key=lambda kv: -kv[1])[:25]:
            L(f"- {v} x `{k}`")
        L("")
    # tests
    tally = {}
    for r in tests.values():
        tally[r["overall"]] = tally.get(r["overall"], 0) + 1
    L("## The problem's own tests (interp on the MBPP assertions)")
    L("")
    L("| outcome | tasks |")
    L("|---|---:|")
    for k in ("pass", "fail", "requires-excluded", "undefined", "signature"):
        if tally.get(k):
            L(f"| {k} | {tally[k]} |")
    L("")
    # kernels
    L("## The seven kernels (real / twin), over the well-formed tasks")
    L("")
    if cells:
        per = {c: sum(1 for r in cells.values() if r.get(c) == "verified / refuted") for c in cols}
        L("| kernel | verified / refuted | of tasks |")
        L("|---|---:|---:|")
        for c in cols:
            L(f"| {c} | {per[c]} | {len(cells)} |")
        L("")
        hist = {}
        for r in cells.values():
            k = counts_in(r)
            hist[k] = hist.get(k, 0) + 1
        L("| columns counting | " + " | ".join(str(k) for k in range(len(cols), -1, -1)) + " |")
        L("|---|" + "---|" * (len(cols) + 1))
        L("| tasks | " + " | ".join(str(hist.get(k, 0)) for k in range(len(cols), -1, -1)) + " |")
        L("")
        twin_refused = sum(1 for r in cells.values() if all(v == "no-twin / no-twin" for v in r.values()))
        L(f"Tasks with no twin at all (every mutation on the ladder computes what the real body computes, or no input satisfies requires): {twin_refused}.")
        L("")
    else:
        L("(no kernel table yet: run run_par.py over tasks/ and re-run table)")
        L("")
    # cross-tab
    L("## 12.6's table: verifies with a refuted twin, against passes its tests")
    L("")
    name_to_tid = {e["name"]: int(t) for t, e in ext.items() if e["stage"] == "task"}
    if cells and tests:
        buckets = {}
        rows_out = []
        for name, row in cells.items():
            tid = name_to_tid.get(name)
            tr = tests.get(str(tid), {}).get("overall", "?")
            k = counts_in(row)
            seven = k == len(cols)
            any_ = k >= 1
            key = ("all seven" if seven else ("some column" if any_ else "none"), "tests pass" if tr == "pass" else f"tests {tr}")
            buckets[key] = buckets.get(key, 0) + 1
            rows_out.append((tid, name, k, tr, row))
        L("| verifies with refuted twin in | tests pass | tests fail | requires-excluded | undefined | signature |")
        L("|---|---:|---:|---:|---:|---:|")
        for band in ("all seven", "some column", "none"):
            vals = [buckets.get((band, f"tests {t}"), 0) for t in ("pass", "fail", "requires-excluded", "undefined", "signature")]
            L(f"| {band} | " + " | ".join(str(v) for v in vals) + " |")
        L("")
        both7 = buckets.get(("all seven", "tests pass"), 0)
        both1 = both7 + buckets.get(("some column", "tests pass"), 0)
        L(f"**{both7} of {len(P)} problems** got a task that verifies with a refuted twin in all seven columns and passes its tests; "
          f"{both1} in at least one column. Verified-with-twin but failing its tests, the class 12.6 warns about: "
          f"{buckets.get(('all seven', 'tests fail'), 0)} in all seven, {buckets.get(('some column', 'tests fail'), 0)} in some column.")
        L("")
        if dfy_ids:
            sub = [r for r in rows_out if r[0] in dfy_ids]
            s7 = sum(1 for r in sub if r[2] == len(cols) and r[3] == "pass")
            n_dfy_pool = len(set(P) & dfy_ids)
            L(f"MBPP-DFY subset: {n_dfy_pool} pool problems are MBPP-DFY problems (ROADMAP 16.2's family); "
              f"{len(sub)} of them reached the kernels and {s7} verify in all seven and pass their tests.")
            L("")
        L("## Every task")
        L("")
        L("| task_id | task | columns counting | tests | " + " | ".join(cols) + " |")
        L("|---:|---|---:|---|" + "---|" * len(cols))
        for tid, name, k, tr, row in sorted(rows_out):
            L(f"| {tid} | {name} | {k} | {tr} | " + " | ".join(row.get(c, "") for c in cols) + " |")
        L("")
    else:
        L("(needs both tests.json and kernels.md)")
        L("")
    # refusals detail
    L("## Problems that produced no graded task")
    L("")
    L("| task_id | fn | stage | why |")
    L("|---:|---|---|---|")
    for tid_s, e in sorted(ext.items(), key=lambda kv: int(kv[0])):
        if e["stage"] != "task":
            L(f"| {tid_s} | {e['fn']} | {e['stage']} | {e.get('why', '')[:120].replace('|', '/')} |")
    L("")
    Path(args.out).write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"table: wrote {args.out}")
    return 0


# ------------------------------------------------------------------ main --

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("pool", "generate", "extract", "tests", "table"):
        p = sub.add_parser(name)
        p.add_argument("--model", default="qwen2.5-coder:7b")
        p.add_argument("--pool", choices=POOL_VERSIONS, default="v1",
                        help="v1 (default, frozen 2026-09-08: int/bool "
                             "arguments and results only), v2 (admits "
                             "MBPP tests whose arguments or results are "
                             "Python strings, typed as seq), or v3 "
                             "(v2 plus a list-of-strings argument or "
                             "result, seq-of-seq, when the reference "
                             "solution's string-library use is all v1 "
                             "members in v1 forms)")
        if name == "generate":
            p.add_argument("--prompt", choices=PROMPT_VERSIONS, default="v1",
                            help="v1 (default, frozen), v2 (grammar and "
                                 "few-shots add the sequence literal/"
                                 "concat/slice trio and the char/string "
                                 "sugar), or v3 (v2 plus the string "
                                 "library's notation and two more "
                                 "few-shot tasks)")
            p.add_argument("--host", default="127.0.0.1:11434")
            p.add_argument("--api", choices=("ollama", "openai"), default="ollama",
                           help="openai: an OpenAI-shaped server such as vLLM, at --host/v1/chat/completions")
            p.add_argument("--limit", type=int, default=0)
            p.add_argument("--ids-file", default="", help="answer only the task ids in this file, one per line")
            p.add_argument("--flavour", choices=("vllm", "llamacpp"), default="vllm",
                           help="--api openai: which server; llamacpp sends the grammar and the sampler fields "
                                "the way llama-server reads them")
            p.add_argument("--grammar", default="",
                           help="decode against this grammar (t/t.gbnf), so the reply cannot be something the "
                                "parser would refuse; needs --api openai (WS-21)")
            p.add_argument("--min-id", type=int, default=0,
                           help="only problems with this task id or above (pool v4's HumanEval problems: 100000)")
            p.add_argument("--seed", type=int, default=1)
            p.add_argument("--num-ctx", type=int, default=8192)
            p.add_argument("--num-predict", type=int, default=1024)
            p.add_argument("--timeout", type=float, default=600.0)
            p.add_argument("--jobs", type=int, default=1)
            p.add_argument("--top-p", dest="top_p", type=float, default=None, help="Ollama option; sent only when given")
            p.add_argument("--top-k", dest="top_k", type=int, default=None, help="Ollama option (0 turns top-k off)")
            p.add_argument("--repeat-penalty", dest="repeat_penalty", type=float, default=None,
                           help="Ollama option (1.0 turns the penalty off)")
            p.add_argument("--temperature", type=float, default=0.0,
                            help="0 (default, the frozen experiments) or a sampling "
                                 "temperature for several answers per problem, one "
                                 "--seed and --tag per answer set")
            p.add_argument("--think", choices=("on", "off"), default=None,
                            help="for a thinking model served by Ollama: send think=true/false with the "
                                 "request (default: not sent, the model's own default). Recorded in the "
                                 "answer's options")
            p.add_argument("--tag", default="",
                            help="record directory under out/spec-experiment "
                                 "when it differs from the served model name "
                                 "(a second pool for the same model); later "
                                 "stages take it as --model")
        if name == "extract":
            p.add_argument("--promote-header", action="store_true",
                           help="a task that states `t 0` and is well formed only as `t 1` is read as "
                                "`t 1` (the format line is derivable; recorded as header_promoted). "
                                "Off by default: the frozen experiments keep their numbers")
        if name == "table":
            p.add_argument("--out", default=str(HERE / "SPEC-EXPERIMENT-mbpp.md"))
    args = ap.parse_args(argv)
    if args.cmd == "pool":
        rep = pool_report(args.pool)
        print(json.dumps(rep, indent=1))
        return 0
    return {"generate": cmd_generate, "extract": cmd_extract,
            "tests": cmd_tests, "table": cmd_table}[args.cmd](args)


if __name__ == "__main__":
    raise SystemExit(main())
