#!/usr/bin/env python3
"""t/verify_py.py -- test a Python function against a t program proved against its specification.

    python3 t/verify_py.py --student HOST:PORT --file F.py [--fn NAME] [--test "assert f(1) == 2" ...]
        [--whole 5] [--specs 3] [--answers 3] [--save-t OUT.t] [--save-python OUT.py] [--certificate OUT.json]

`dawnr verify F.py` is this.

Why. Most people who want a function checked already wrote it. The function is then the best oracle there is for
what it does: it can be run. VERT (Yang et al., arXiv:2404.18852) checks a model-written translation against an
oracle built from the source program by property-based testing and regenerates one that fails; CrossHair
(github.com/pschanely/CrossHair) searches a typed, contracted Python function for counterexamples with an SMT
solver. Here the model writes by two routes, and three things that did not write decide. Research receipt
6f200fb63ee1.

  whole answers first   as `dawnr ask` does: a program with its specification from the docstring and the examples,
                        the function not shown, five tries (`by_answers`)
  then SAFE's stages    when none of those is shown: a specification written from the function and its examples,
                        then a `t` body for it (arXiv:2410.15756 3.2 and 3.3, the `spec` and `proof-py` rows the
                        student was trained on, t/spec_first_rows.py; `by_specification`)

The second route was the whole command when it was first measured (V1 of t/PREDICT-2026-10-05-verify-python.md):
on 111 held-out functions it found a proved twin for 9, where `ask`, given the same words and examples and no
function, showed an answer for 12; the two sets shared 7. The registered consequence was to ask the whole-answer
question with the person's function standing where `ask`'s independently written Python stands, and that is the
first route; the specification route stays behind it because it reached two functions the other did not.

  the function itself   run in the sandbox (t/py_sandbox.py): a specification is kept only if it holds at the
                        function's own answers on drawn inputs and rejects most wrong ones (t/spec_gate.py), and a
                        body only if it answers every drawn input inside its `requires` as the function does
  the provers           the body must be proved against that specification, its sabotaged twin refuted
  the person            the specification is printed to be read: the person judges whether it describes the intended function

What is established and what is not. The provers check the `t` program. The sandbox compares the Python function with it
on examples and bounded draws, including integers from the Python source and their neighbours.
The examples, when none is given with --test, are taken from the function itself on small inputs of its annotated
types, so they record what it does; a bug in it is recorded too, and shows in the specification.

Read: one plain top-level function with positional parameters. Without --test, each parameter needs an annotation
built from int, bool and str with list[...], tuple[...], dict[...] and set[...]: list[int], tuple[int, ...],
list[tuple[str, int]], dict[str, list[int]], set[tuple[int, int]] and the like, in any of the spellings in use
(List[int], typing.Tuple[int, int], Sequence[int], Mapping[str, int], a type variable).

The examples, given or taken from the function, are read at the types the model's task declares
(t/typed_values.py): a tuple mixing kinds is a pair or a tuple, a dict a map, a set a set, None beside a value an
option the task declares, a list mixing kinds a seq of a datatype. The comparison of the proved program with the
function (t/to_python.py) writes each as the Python value the test wrote; where it has no faithful writing (a dict
inside a set, a sequence written as a list in one test and a tuple in another, where the result is compared) verify
says so and shows nothing.
"""
from __future__ import annotations

import argparse
import ast
import copy
import json
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import answer as gate                                           # noqa: E402
import interp                                                   # noqa: E402
import proof_kind                                               # noqa: E402
import py_sandbox                                               # noqa: E402
import python_beside                                            # noqa: E402
import score_levels                                             # noqa: E402
import spec_experiment as se                                    # noqa: E402
import spec_first                                               # noqa: E402
import spec_first_rows                                          # noqa: E402
import spec_gate                                                # noqa: E402
import surface                                                  # noqa: E402
import to_python                                                # noqa: E402
import typed_values                                             # noqa: E402
import verify_probes                                            # noqa: E402

TEMPERATURE = 0.7
EXAMPLES = 6                   # examples taken from the function when the person gives none
# small values of each annotated type, a plain one first: the first example fixes the kinds the model is told
_DRAWS = {
    "int": [2, 0, 1, 5, -1, 10, 3, -4, 7, 12],
    "bool": [True, False],
    "str": ["ab", "", "a", "hello", "Hello World", "a1b2", "racecar"],
    "list[int]": [[1, 2, 3], [], [1], [3, 1, 2], [2, 2], [-1, 5, 0, 4], [10, -3, 7, 7, 0]],
    "list[str]": [["b", "a"], [], ["a"], ["hello", "world", "hi"]],
    "list[list[int]]": [[[1, 2], [3, 4]], [], [[1]], [[3], [], [1, 2]]],
    "tuple[int, int]": [(1, 2), (3, 4), (0, 0), (2, 5), (7, 7), (-1, 3)],
}
# Every other kind is built from these, as Hypothesis builds a strategy from an annotation (its
# strategies/_internal/types.py: a list of the element's values, a variadic tuple as such a list made a tuple, a
# fixed tuple as one value of each part, a type variable as one concrete type used throughout; receipt
# ca5ca66b9df4). What differs: the annotation is read as text, because the code it stands in only ever runs in the
# sandbox, and the values are few and plain, because a person reads them as examples.
_LISTS = {"list", "List", "Sequence", "Iterable", "Collection", "MutableSequence"}
_TUPLES = {"tuple", "Tuple"}
# A dict and a set: their values cross into the sandbox as literal text (t/typed_values.py), not JSON.
_DICTS = {"dict", "Dict", "Mapping", "MutableMapping"}
_SETS = {"set", "Set", "frozenset", "FrozenSet", "AbstractSet", "MutableSet"}
_ANY = {"Any", "object", "T", "S", "U", "K", "V"}              # a value of any type: numbers are drawn for it


def _kind(annotation, variables: frozenset = frozenset()) -> str | None:
    """An annotation as a kind, written one way: int, bool, str, list[KIND], tuple[KIND, ...], tuple[KIND, KIND];
    None when it is anything else (a float, a dict, a set, a class). `variables` are the file's type variables."""
    node = annotation
    if isinstance(node, ast.Constant) and isinstance(node.value, str):          # a quoted annotation
        try:
            node = ast.parse(node.value, mode="eval").body
        except SyntaxError:
            return None
    name = node.attr if isinstance(node, ast.Attribute) else node.id if isinstance(node, ast.Name) else None
    if name is not None:
        return (name if name in ("int", "bool", "str") else "int" if name in _ANY or name in variables
                else "list[int]" if name in _LISTS else "tuple[int, ...]" if name in _TUPLES
                else "dict[int, int]" if name in _DICTS else "set[int]" if name in _SETS else None)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):          # X | None
        sides = [x for x in (node.left, node.right) if not (isinstance(x, ast.Constant) and x.value is None)]
        return _kind(sides[0], variables) if len(sides) == 1 else None
    if not isinstance(node, ast.Subscript):
        return None
    base = node.value.attr if isinstance(node.value, ast.Attribute) else getattr(node.value, "id", None)
    items = list(node.slice.elts) if isinstance(node.slice, ast.Tuple) else [node.slice]
    variadic = len(items) == 2 and isinstance(items[1], ast.Constant) and items[1].value is Ellipsis
    inner = [_kind(i, variables) for i in (items[:1] if variadic else items)]
    if not inner or any(k is None for k in inner):
        return None
    if base == "Optional" and len(inner) == 1:
        return inner[0]
    if base in _LISTS and len(inner) == 1:
        return f"list[{inner[0]}]"
    if base in _TUPLES:                                         # `tuple[int]` is written for a tuple of numbers
        return f"tuple[{inner[0]}, ...]" if variadic or len(inner) == 1 else f"tuple[{', '.join(inner)}]"
    # a key or a set's element must be hashable: no list inside it
    if base in _DICTS and len(inner) == 2 and "list[" not in inner[0]:
        return f"dict[{inner[0]}, {inner[1]}]"
    if base in _SETS and len(inner) == 1 and "list[" not in inner[0]:
        return f"set[{inner[0]}]"
    return None


def _parts(kind: str) -> tuple[str, list[str], bool]:
    """(the head, the kinds inside, whether it is a tuple of any length) of a kind as _kind writes it."""
    node = ast.parse(kind, mode="eval").body
    if isinstance(node, ast.Name):
        return node.id, [], False
    items = list(node.slice.elts) if isinstance(node.slice, ast.Tuple) else [node.slice]
    variadic = len(items) == 2 and isinstance(items[1], ast.Constant) and items[1].value is Ellipsis
    return node.value.id, [ast.unparse(i) for i in (items[:1] if variadic else items)], variadic


def _pool(kind: str, inside: bool = False) -> list:
    """Small values of a kind, a plain one first. Inside a list or a tuple, a tuple of any length is drawn as a
    pair: a list of tuples is a list of pairs before it is anything else."""
    head, inner, variadic = _parts(kind)
    if head == "tuple" and variadic and inside:
        return _pool(f"tuple[{inner[0]}, {inner[0]}]", True)
    if kind in _DRAWS:
        return _DRAWS[kind]
    if head in ("dict", "set"):
        e = _pool(inner[0], True)
        v = _pool(inner[-1], True)
        # the walk a list's pool takes (two, none, one, three, a repeat, four), as keys and values or as elements
        shapes = [(0, 1), (), (0,), (2, 0, 1), (1, 1), (3, 4, 0, 2)]
        made = ([{e[i % len(e)]: v[i % len(v)] for i in idx} for idx in shapes] if head == "dict"
                else [{e[i % len(e)] for i in idx} for idx in shapes])
    elif head == "tuple" and not variadic:
        pools = [_pool(k, True) for k in inner]
        made = [tuple(pool[(i + j) % len(pool)] for j, pool in enumerate(pools)) for i in range(6)]
    else:
        e = _pool(inner[0], True)
        at = lambda *idx: [e[i % len(e)] for i in idx]          # noqa: E731
        made = [at(0, 1), [], at(0), at(2, 0, 1), at(1, 1), at(3, 4, 0, 2)]
        if head == "tuple":
            made = [tuple(v) for v in _pool(f"list[{inner[0]}]")] if f"list[{inner[0]}]" in _DRAWS else [tuple(v) for v in made]
    return _distinct(made)


def _distinct(values):
    seen, out = set(), []
    for value in values:
        key = verify_probes.value_key(value)
        if key not in seen:
            seen.add(key)
            out.append(value)
    return out


def _rebuilt(kind: str, a: str, depth: int = 0) -> str:
    """The expression that makes `a`, a value as the sandbox was handed it, the kind again: values cross into the
    sandbox as JSON, where every tuple is a list."""
    head, inner, variadic = _parts(kind)
    x = f"_x{depth}"
    if head == "list":
        e = _rebuilt(inner[0], x, depth + 1)
        return a if e == x else f"[{e} for {x} in {a}]"
    if head == "tuple" and variadic:
        e = _rebuilt(inner[0], x, depth + 1)
        return f"tuple({a})" if e == x else f"tuple({e} for {x} in {a})"
    if head == "tuple":                                         # of another length than annotated, it is still made a tuple
        parts = ", ".join(_rebuilt(k, f"{a}[{j}]", depth + 1) for j, k in enumerate(inner))
        return f"(({parts},) if len({a}) == {len(inner)} else tuple({a}))"
    return a


def fit(value, kind: str):
    """A value someone wrote with lists or with tuples, written as the kind writes it: what _rebuilt does inside
    the sandbox, done to the value that is shown."""
    head, inner, variadic = _parts(kind)
    if head == "dict" and isinstance(value, dict):
        return {fit(k, inner[0]): fit(x, inner[1]) for k, x in value.items()}
    if head == "set" and isinstance(value, (set, frozenset)):
        return {fit(x, inner[0]) for x in value}
    if head not in ("list", "tuple") or not isinstance(value, (list, tuple)):
        return value
    if head == "list" or variadic:
        return (list if head == "list" else tuple)(fit(v, inner[0]) for v in value)
    return tuple(fit(v, k) for v, k in zip(value, inner)) if len(value) == len(inner) else tuple(value)


def _literal_kinds(kinds: list) -> bool:
    """Whether some kind holds a dict or a set, which JSON cannot carry into the sandbox."""
    return any("dict[" in k or "set[" in k for k in kinds)


def _wrapper(fn: str, kinds: list) -> str:
    """The function called with one list of arguments, its result as text: appended to the code the sandbox loads.
    Where a kind holds a dict or a set the arguments arrive as one literal's text instead, every tuple, set and dict
    already itself (t/typed_values.py)."""
    if _literal_kinds(kinds):
        return (f"\n\ndef _t_repr_call(_t_text):\n    import ast as _t_ast\n"
                f"    return repr({fn}(*_t_ast.literal_eval(_t_text)))\n")
    args = ", ".join(_rebuilt(k, f"args[{i}]") for i, k in enumerate(kinds))
    return f"\n\ndef _t_repr_call(args):\n    return repr({fn}({args}))\n"


def _shown_literal(v) -> str:
    """A value as a test writes it: repr, with a set's elements in a fixed order (a set of strings prints in an order
    that changes from one run of Python to the next)."""
    if isinstance(v, (set, frozenset)):
        return "{" + ", ".join(sorted((_shown_literal(x) for x in v))) + "}" if v else "set()"
    if isinstance(v, dict):
        return "{" + ", ".join(f"{_shown_literal(k)}: {_shown_literal(x)}" for k, x in v.items()) + "}"
    if isinstance(v, tuple):
        inner = ", ".join(_shown_literal(x) for x in v)
        return f"({inner},)" if len(v) == 1 else f"({inner})"
    if isinstance(v, list):
        return "[" + ", ".join(_shown_literal(x) for x in v) + "]"
    return repr(v)


READ = "int, bool, str, list[...], tuple[...], dict[...] and set[...] of them"   # what a refusal tells the person to annotate with


class Refused(Exception):
    """The file cannot be taken as it is; the message says what to change."""


def read_function(source: str, fn: str | None = None, entry: bool = False) -> dict:
    """{"fn", "kinds": [kind | None per parameter], "doc", "shown": the function and the file's functions it calls,
    "code": the file}. Refused with what to change when the file holds no function this reads. With `entry`, a
    file of several functions is read as the one of them that none of the others calls, when there is one such."""
    try:
        tree = ast.parse(source)
    except SyntaxError as error:
        raise Refused(f"the file is not Python: {error.msg} (line {error.lineno})") from None
    except Exception as error:
        raise Refused(f"the Python reader raised {type(error).__name__}") from None
    defs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    if fn is None:
        public = [n for n in defs if not n.startswith("_")]
        if entry and len(public) > 1:
            called = {n.id for name, d in defs.items() for n in ast.walk(d) if isinstance(n, ast.Name) and n.id != name}
            public = [n for n in public if n not in called] if len([n for n in public if n not in called]) == 1 else public
        if len(public) != 1:
            raise Refused("the file has no top-level function" if not defs else
                          f"the file has more than one function; say which with --fn ({', '.join(sorted(defs))})")
        fn = public[0]
    if fn not in defs:
        raise Refused(f"the file has no top-level function `{fn}`")
    node = defs[fn]
    a = node.args
    if a.vararg or a.kwarg or a.kwonlyargs:
        raise Refused(f"`{fn}` takes *args, **kwargs or keyword-only parameters; only positional parameters are read")
    if any(isinstance(n, (ast.Yield, ast.YieldFrom, ast.Await)) for n in ast.walk(node)):
        raise Refused(f"`{fn}` is a generator or awaits; only a function that returns a value is read")
    params = a.posonlyargs + a.args
    if not params:
        raise Refused(f"`{fn}` takes no parameter; there is nothing to specify")
    used, order = {fn}, [fn]
    for name in order:                                          # the file's own functions it calls, in call order
        for n in ast.walk(defs[name]):
            if isinstance(n, ast.Name) and n.id in defs and n.id not in used:
                used.add(n.id)
                order.append(n.id)
    shown = "\n\n".join(ast.get_source_segment(source, defs[name]) or "" for name in order)
    # the file's type variables: `T = TypeVar("T")`, and the function's own (`def f[T](...)`, Python 3.12)
    variables = frozenset([t.id for n in tree.body if isinstance(n, ast.Assign) and isinstance(n.value, ast.Call)
                           and getattr(n.value.func, "attr", getattr(n.value.func, "id", None)) == "TypeVar"
                           for t in n.targets if isinstance(t, ast.Name)]
                          + [t.name for t in getattr(node, "type_params", [])])
    return {"fn": fn, "kinds": [None if p.annotation is None else _kind(p.annotation, variables) for p in params],
            "params": [p.arg for p in params], "written": [None if p.annotation is None else ast.unparse(p.annotation) for p in params],
            "definition": ast.get_source_segment(source, node), "doc": ast.get_docstring(node) or "", "shown": shown, "code": source}


def unread(function: dict) -> str | None:
    """What to say of the first parameter whose annotation is missing or not read, or None when all are read."""
    for name, kind, written in zip(function["params"], function["kinds"], function["written"]):
        if kind is None:
            return f"`{name}` has no annotation" if written is None else f"`{name}: {written}` is not an annotation this reads"
    return None


def drawn_inputs(kinds: list[str], want: int = EXAMPLES, seed: int = 0) -> list[tuple]:
    """Small inputs for parameters of these kinds, each once: first the pools walked in step (the plainest values
    come first), then 4 * `want` drawn at random."""
    pools = [_pool(k) for k in kinds]
    rng = random.Random(seed)
    tried = [tuple(pool[i % len(pool)] for pool in pools) for i in range(max(len(pool) for pool in pools))]
    tried += [tuple(rng.choice(pool) for pool in pools) for _ in range(4 * want)]
    return _distinct(tried)


def drawn_tests(function: dict, want: int = EXAMPLES, seed: int = 0) -> list[str]:
    """`assert f(arguments) == value` lines taken from the function itself in the sandbox, on small inputs of its
    annotated types; an input it raises on is passed over. Refused when a parameter has no annotation this reads."""
    if unread(function):
        raise Refused(f"no --test was given and {unread(function)}; annotate each parameter ({READ}) or give an "
                      f"example with --test \"assert {function['fn']}(...) == ...\"")
    out = []
    literal = _literal_kinds(function["kinds"])
    with py_sandbox.Session(function["code"] + _wrapper(function["fn"], function["kinds"]), "_t_repr_call") as session:
        for args in drawn_inputs(function["kinds"], want, seed):
            try:
                value = session.call(typed_values.encode(list(args)) if literal else [list(args)])
            except (py_sandbox.CallError, py_sandbox.CallTimeout, py_sandbox.Unrepresentable):
                continue
            if isinstance(value, str):
                shown = _shown_literal if literal else repr
                out.append(f"assert {function['fn']}({', '.join(shown(a) for a in args)}) == {value}")
            if len(out) >= want:
                break
    return out


def entry_for(function: dict, tests: list[str]) -> tuple[dict, bool]:
    """(the entry the gate reads, whether the examples were taken from the function). Refused when the function
    fails an example the person gave, or its examples are not values `t` holds."""
    drawn = not tests
    if drawn:
        tests = drawn_tests(function)
        if len(tests) < 2:
            raise Refused(f"`{function['fn']}` answered fewer than two of the small inputs tried; give examples with --test")
    else:
        r = py_sandbox.run_tests(function["code"], [t.strip() for t in tests])
        if r.get("status") != "ran":
            raise Refused(f"the file could not be run in the sandbox ({r.get('why') or r.get('status')})")
        failed = [t for t, v in zip(tests, r["verdicts"]) if v != "pass"]
        if failed:
            raise Refused(f"your function fails your own example `{failed[0].strip()}`; nothing was asked of the model")
    text = function["doc"].strip() or f"Write `{function['fn']}`, the function the Python solution below computes."
    try:
        entry = gate.entry_of(text, tests, typed=True)
    except ValueError as error:
        raise Refused(("the examples taken from the function are not values t holds: " if drawn else "") + str(error)) from None
    if entry["fn"] != function["fn"]:
        raise Refused(f"the examples call `{entry['fn']}`, and the function is `{function['fn']}`")
    return entry, drawn


def _not_compared(task: dict, entry: dict) -> str | None:
    """The first position, in t's words, that the reader typed (t/typed_values.py) and whose values the comparison with
    the person's function cannot carry, with why (`to_python.uncarried`); None when it carries them all, as it does
    every value read before. Read from what t/to_python.py's boundary writes, a map as a dict, a tuple of any arity
    as a tuple, a datatype value as the Python value it was read from, a string inside any of them as a str."""
    if not typed_values.entry_is_typed(entry):
        return None
    dts = typed_values.datatypes_of(task)
    sides = [(p["type"], i) for i, p in enumerate(task["params"])] + [(task["returns"][0]["type"], None)]
    for ty, i in sides:
        cells = [pt["expected"] if i is None else pt["args"][i] for pt in entry["points"]]
        if any(typed_values.is_typed(k) for k, _v in cells):
            try:
                why = to_python.uncarried(ty, [v for _k, v in cells], dts, result=i is None)
            except RecursionError:
                why = "the Python boundary recurses too deeply"
            if why:
                return f"{se._type_words(ty)}: {why}"
    return None


def _compared(task: dict, code: str, fn: str, tests: list[str], entry: dict) -> dict:
    """Compare the recorded calls with the person's function and name any type the boundary cannot carry."""
    cannot = _not_compared(task, entry)
    if cannot:
        return {"agrees": False, "abstained": True,
                "why": f"the comparison with your function cannot carry {cannot} (t/to_python.py writes no Python "
                       "value of it as the tests do); the program was not compared with your function"}
    return verify_probes.check(task, code, fn, tests, outside=0)


# The stages a function can stop at, in the order it goes through them. A refusal line names its attempt (`answer 2`,
# `specification 1, body 3`) and why. Each refusal is also kept as a record of its route, its stage and what it was
# tried on, so that a panel run can say afterwards which function stopped where (t/verify_panel.py).
STAGES = ("entry", "reply", "parse", "well formed", "examples", "other", "specification check", "same as the function",
          "prover", "error")
_GATE_STAGE = (("no reply from the model", "reply"), ("no task block", "reply"), ("does not parse", "parse"),
               ("not well formed", "well formed"), ("specification changed", "well formed"), ("fails a test", "examples"))


def _gate_stage(reason: str) -> str:
    """The stage a cheap gate's refusal reason names (t/answer.py `candidates`, t/spec_first.py `accept`). A reason that
    is not listed is "other", never a guess."""
    return next((stage for start, stage in _GATE_STAGE if reason.startswith(start)), "other")


def _refuse(out: dict, route: str, source: str, stage: str, reason: str, **detail) -> None:
    """Keep one refusal twice: as its line in `refused`, and as a record with its details in `stages`."""
    out["refused"].append(f"{source}: {reason}")
    out["stages"].append({"route": route, "source": source, "stage": stage, "reason": reason, **detail})


def _held(v: dict) -> dict:
    """What spec_gate.judge found when it held a specification against the function, for the record."""
    return spec_gate.export_result({"passes": v.get("passes"), "why": v.get("why"), "agreement": v.get("agreement"),
                                    **({"larger": v["larger"]} if "larger" in v else {})})


def _ensures(spec: dict) -> str:
    """A specification's `ensures` clauses on one line, for a refusal a person can read."""
    return "`" + "; ".join(surface.pexpr(e) for e in spec.get("ensures", [])) + "`"


def _false_at(spec: dict, entry: dict) -> str | None:
    """The first example at which the specification does not hold of the recorded answer, or None."""
    try:
        funs = interp.funs_of(spec, [])
        ret = spec["returns"][0]["name"]
        for source, point in zip(entry["rec"]["test_list"], entry["points"]):
            env, refusal = se.bind_point(spec, point)
            if refusal is not None:
                return None
            env[ret] = se.expected_value(spec, point)
            st = interp.St()
            try:
                if not all(interp.ev(c, env, funs, st) for c in spec.get("requires", [])):
                    continue
                if not all(interp.ev(e, env, funs, st) is True for e in spec.get("ensures", [])):
                    return source.strip()[7:]
            except (interp.Undef, interp.Budget, RecursionError, ZeroDivisionError):
                return source.strip()[7:]
    except Exception:                                           # noqa: BLE001 -- the example is advice for the refusal line
        return None
    return None


def _match_verdict(fn: str, proved: int, inputs: int) -> str:
    return f"t program proved by {proved} of 7 provers. Python `{fn}` matched it on {inputs} compared inputs."


def _shown(text: str, task: dict, row: dict, proved: int, stage: dict, same: dict, entry: dict) -> dict:
    a = stage.get("agreement", {})
    return {"program": text, "proved by": proved, "verdict": _match_verdict(entry["fn"], proved, same["inputs"]),
            "provers": sorted(k for k, cell in row.items() if cell == score_levels.VERIFIED),
            "undecided": sorted(k for k, cell in row.items() if cell != score_levels.VERIFIED), "cells": dict(row),
            "specification": [l.strip() for l in text.splitlines() if l.strip().startswith(("requires ", "ensures "))],
            "behind the specification": {"tests passed": len(entry["points"]), "agrees with the Python on": a.get("draws"),
                                         "drawn inputs outside its requires": a.get("outside_requires", 0),
                                         "mutated outputs rejected": a.get("completeness"),
                                         "cross outputs rejected": a.get("cross_completeness")},
            "specification calls": stage.get("specification calls", []),
            "same as yours on": same["inputs"], "probes": same["probes"], "seeding": same.get("seeding", {}), "python": gate.python_of(task, entry, compare=verify_probes.ordinary)}


def _reached(error: Exception, out: dict, before: dict | None = None) -> None:
    """Keep on `error`, as `reached`, the refusals and stages a route had gone through when `error` stopped it.

    `before` holds the same for the route that ran first, when this is the second; those come first. Whoever catches
    the error can then still say how far the function got (see t/verify_panel.py)."""
    first = before or {}
    error.reached = {"refused": list(first.get("refused", [])) + list(out["refused"]),
                     "stages": list(first.get("stages", [])) + list(out["stages"])}


def by_answers(entry: dict, function: dict, student, answers: int = 5, max_new: int = 1024, prover=gate.prove, jobs: int = 2) -> dict:
    """Run the whole-answers route (`_by_answers`). An error it raises carries the refusals and stages reached so far
    (`_reached`)."""
    out = {"fn": entry["fn"], "tests": entry["rec"]["test_list"], "refused": [], "stages": [], "candidates": [], "shown": None,
           "answers asked": 0}
    try:
        return _by_answers(out, entry, function, student, answers, max_new, prover, jobs)
    except Exception as error:
        _reached(error, out)
        raise


def _by_answers(out: dict, entry: dict, function: dict, student, answers: int, max_new: int, prover, jobs: int) -> dict:
    """`dawnr ask`'s route with the person's function standing where the independently written Python stands: the
    model is asked for whole answers (a program with its specification) from the docstring and the examples,
    without being shown the function; an answer's specification must hold at the function's answers and pin them
    down, the program must answer as the function does, and it must be proved. Taken up after V1
    (t/PREDICT-2026-10-05-verify-python.md): three specifications written first found fewer twins than five whole
    answers did."""
    fn, code, tests = entry["fn"], function["code"], entry["rec"]["test_list"]
    question = se.build_prompt(entry, "s2")
    replies = [student([question], 0.0, 0, "q", max_new)[0][0]]
    for seed in range(1, answers):
        replies.append(student([question], TEMPERATURE, seed, "q", max_new)[0][0])
    out["answers asked"] = len(replies)
    kept, lines = gate.candidates(replies, entry)
    for line in lines:
        source, reason = line.split(": ", 1)
        _refuse(out, "answers", source, _gate_stage(reason), reason)
    for c in kept:
        label = f"answer {c['n']}"
        v = verify_probes.measure(c["task"], entry, code)
        out["candidates"].append({"source": label, "function": _held(v)})
        if not v["passes"]:
            a = v.get("agreement") or {}
            if a.get("status") == "disagrees" and a.get("args") is not None:
                call = f"{fn}({', '.join(map(_shown_literal, a['args']))}) == {_shown_literal(a.get('reference_said'))}"
                _refuse(out, "answers", label, "specification check",
                        f"{_ensures(c['task'])} is false at your function's own answer `{call}`", at=call, **_held(v))
            else:
                _refuse(out, "answers", label, "specification check", f"{_ensures(c['task'])}: {v['why']}", **_held(v))
            continue
        same = _compared(c["task"], code, fn, tests, entry)
        if not same.get("agrees"):
            where = f" (`{same['first'][7:]}` is the program's answer, not yours)" if same.get("first") else ""
            _refuse(out, "answers", label, "same as the function",
                    same["why"] if same.get("abstained") else f"it does not answer as your function does{where}",
                    inputs=same.get("inputs"), first=same.get("first"), seeding=same.get("seeding", {}))
            continue
        named = se.rename_task(copy.deepcopy(c["task"]), f"answer_{c['n']}__{fn}")
        row = prover([named], jobs).get(named["name"])
        _level, proved = score_levels.answer_level("pass", row, None)
        if not proved:
            refuting = [k for k, cell in (row or {}).items() if str(cell).split(" / ")[0] == "refuted"]
            _refuse(out, "answers", label, "prover", f"refuted by {', '.join(refuting)}" if refuting else "no prover proved it",
                    cells=dict(row or {}))
            continue
        out["shown"] = _shown(c["text"], c["task"], row, proved, v, same, entry)
        return out
    return dict(out, why="no whole answer the model wrote held at your function's answers, answered as it does and was proved")


def verify(entry: dict, function: dict, student, specs: int = 3, answers: int = 3, max_new: int = 1024,
           prover=gate.prove, jobs: int = 2, whole: int = 5) -> dict:
    """The whole of `verify` for one function: `by_answers` first, and `by_specification` when that shows nothing.
    `student` is a `decode` (python_beside.api_decode's shape). {"shown": {...} | None, "refused": [...], "why"?,
    "route": which of the two showed the twin}."""
    first = by_answers(entry, function, student, whole, max_new, prover, jobs) if whole else None
    if first and first["shown"]:
        return dict(first, route="answers")
    try:
        second = by_specification(entry, function, student, specs, answers, max_new, prover, jobs)
    except Exception as error:
        if first:                                               # the first route's refusals come first
            error.reached = {"refused": first["refused"] + error.reached["refused"],
                             "stages": first["stages"] + error.reached["stages"]}
        raise
    if first:
        second["refused"] = first["refused"] + second["refused"]
        second["stages"] = first["stages"] + second["stages"]
        second["candidates"] = first["candidates"]
        second["answers asked"] = first["answers asked"]
    return dict(second, **({"route": "specification"} if second["shown"] else {}))


def by_specification(entry: dict, function: dict, student, specs: int = 3, answers: int = 3, max_new: int = 1024,
                     prover=gate.prove, jobs: int = 2) -> dict:
    """Run the specification-first route (`_by_specification`). An error it raises carries the refusals and stages
    reached so far (`_reached`)."""
    out = {"fn": entry["fn"], "tests": entry["rec"]["test_list"], "refused": [], "stages": [], "specifications": [], "shown": None,
           "specifications asked": specs, "bodies asked": 0}
    try:
        return _by_specification(out, entry, function, student, specs, answers, max_new, prover, jobs)
    except Exception as error:
        _reached(error, out)
        raise


def _by_specification(out: dict, entry: dict, function: dict, student, specs: int, answers: int, max_new: int, prover, jobs: int) -> dict:
    """SAFE's two stages with the function shown (arXiv:2410.15756): specifications written from the function and
    its docstring, each held against the function, then bodies for a supported one, each proved.
    {"shown": {...} | None, "refused": [...], "why"?}."""
    fn, code, shown_code = entry["fn"], function["code"], function["shown"]
    tests = entry["rec"]["test_list"]
    written = []
    for attempt in range(specs):
        reply = student([spec_first_rows.spec_question(entry, shown_code)], 0.0 if attempt == 0 else TEMPERATURE,
                        100 + attempt, "q", max_new)[0][0]
        block = se.find_block(reply or "")
        if block is None:
            _refuse(out, "specification", f"specification {attempt + 1}", "reply", "no t task in the reply")
            continue
        try:
            written.append((f"specification {attempt + 1}", surface.parse(block)))
        except Exception as error:                              # noqa: BLE001 -- the parser's message is the reason
            _refuse(out, "specification", f"specification {attempt + 1}", "parse",
                    f"it does not parse ({str(error).split(': ', 1)[-1][:90]})")
    record: list = []
    kept, _counts = spec_first.kept_specifications(written, entry, specs, record)
    tasks, false_at = dict(written), []
    scored = {r["source"] for r in record}
    # every specification written, with its verdict; one that does not survive its own printing is "not scored"
    out["specifications"] = ([{"source": r["source"], "verdict": r["verdict"], "scores": r["scores"], "spec": r["spec"]}
                              for r in record] + [{"source": s, "verdict": "not scored"} for s, _t in written if s not in scored])
    for r in record:
        if r["verdict"] in ("dropped", "unscorable"):
            said, example = _ensures(tasks[r["source"]]), _false_at(tasks[r["source"]], entry)
            if "unscorable" in r["scores"]:
                _refuse(out, "specification", r["source"], "examples",
                        f"{said} cannot be judged on your examples ({r['scores']['unscorable']})", scores=r["scores"])
            elif example:
                false_at.append(example)
                _refuse(out, "specification", r["source"], "examples", f"{said} is false at your function's own answer `{example}`",
                        at=example, scores=r["scores"])
            else:
                c = r["scores"].get("completeness")
                _refuse(out, "specification", r["source"], "examples", f"{said} says too little"
                        + (f": it accepts {100 * (1 - c):.0f}% of the wrong results tried on your examples" if c is not None else ""),
                        scores=r["scores"])
    supported = []
    for k in kept:                                              # the function itself decides what a specification is worth
        v = verify_probes.measure(k["task"], entry, code)
        for judged in out["specifications"]:
            if judged["source"] == k["source"] and judged["verdict"] == "kept":
                judged["function"] = _held(v)
        if v["passes"]:
            supported.append({"label": k["source"], "spec": k["task"], "stage": v})
            continue
        a = v.get("agreement") or {}
        if a.get("status") == "disagrees" and a.get("args") is not None:
            call = f"{fn}({', '.join(map(_shown_literal, a['args']))}) == {_shown_literal(a.get('reference_said'))}"
            false_at.append(call)
            _refuse(out, "specification", k["source"], "specification check",
                    f"{_ensures(k['task'])} is false at your function's own answer `{call}`", at=call, **_held(v))
        else:
            _refuse(out, "specification", k["source"], "specification check", f"{_ensures(k['task'])}: {v['why']}", **_held(v))
    if not supported:
        why = "no specification the model wrote holds at your function's answers and pins them down"
        if false_at and function.get("doc") and len(false_at) == len([x for x in out["refused"] if "is false at your function's own answer" in x]) == len(written):
            # written from the docstring and the code, and false of what the code does: one of the two is not what was meant
            why += (f". Every one it wrote from your docstring is false at an answer your function gives (`{false_at[0]}`): "
                    "either the model misread the docstring, or the function does not do what it says")
        return dict(out, why=why)
    seen: set[str] = set()
    for s in supported:
        for attempt in range(answers):
            reply = student([spec_first_rows.proof_question(s["spec"], shown_code)], 0.0 if attempt == 0 else TEMPERATURE,
                            attempt, "q", max_new)[0][0]
            out["bodies asked"] += 1
            label = f"{s['label']}, body {attempt + 1}"
            text, why = spec_first.accept(reply or "", s["spec"], entry)
            if text is None:
                _refuse(out, "specification", label, _gate_stage(why), why)
                continue
            if text in seen:
                continue
            seen.add(text)
            task = surface.parse(text)
            same = _compared(task, code, fn, tests, entry)
            if not same.get("agrees"):
                where = f" (`{same['first'][7:]}` is the t program's answer, not yours)" if same.get("first") else ""
                _refuse(out, "specification", label, "same as the function",
                        same["why"] if same.get("abstained") else f"it does not answer as your function does{where}",
                        inputs=same.get("inputs"), first=same.get("first"), seeding=same.get("seeding", {}))
                continue
            named = se.rename_task(copy.deepcopy(task), f"answer_{out['bodies asked']}__{fn}")
            row = prover([named], jobs).get(named["name"])
            _level, proved = score_levels.answer_level("pass", row, None)
            if not proved:
                refuting = [k for k, cell in (row or {}).items() if str(cell).split(" / ")[0] == "refuted"]
                _refuse(out, "specification", label, "prover", f"refuted by {', '.join(refuting)}" if refuting else "no prover proved it",
                        cells=dict(row or {}))
                continue
            out["shown"] = _shown(text, task, row, proved, s["stage"], same, entry)
            return out
    return dict(out, why="no body the model wrote answered as your function does and was proved")


def render(r: dict, drawn: bool = False) -> str:
    lines = []
    if drawn:
        lines += ["No example was given, so these were taken from your function itself:"] + ["  " + t for t in r["tests"]] + [""]
    s = r["shown"]
    if s is None:
        lines.append("NO MATCH SHOWN: " + r["why"] + ".")
    else:
        b = s["behind the specification"]
        mutants = spec_gate.mutant_report(b.get("mutated outputs rejected"), b.get("cross outputs rejected"))
        outside = b.get("drawn inputs outside its requires") or 0
        lines += ["MATCH: " + _match_verdict(r["fn"], s["proved by"], s["same as yours on"]),
                  f"Provers that proved the t program: {', '.join(s['provers'])}."
                  + (f" Undecided: {', '.join(s['undecided'])}." if s["undecided"] else ""),
                  f"The sandbox comparison includes {b['tests passed']} example(s).",
                  f"Its specification holds at your function's answers on {b['agrees with the Python on']} drawn inputs and "
                  f"{mutants}."
                  + (f" Its `requires` leaves out {outside} of the inputs drawn that your function answers." if outside else "")]
        lines += [x for x in [proof_kind.said(s["program"], "verify")] if x]
        lines += ["", s["program"].rstrip(), "",
                  "Read the specification to decide whether it describes the function you intended. "
                  "The Python function can differ on other inputs."]
    for record in ([s] if s else []) + r.get("stages", []):
        seeding = record.get("seeding") or {}
        if seeding.get("mining error"):
            lines.append(f"Python seed mining failed ({seeding['mining error']}).")
        if seeding.get("no preferred function"):
            lines.append(f"Python seed placement: {seeding['no preferred function']}.")
        for key in ("skipped literals", "skipped boundaries", "skipped inputs"):
            for reason, count in seeding.get(key, {}).items():
                lines.append(f"Python comparison {key}: {count} ({reason}).")
    if r["refused"]:
        lines += ["", "Not used:"] + ["  " + x for x in r["refused"]]
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--student", required=True, help="host:port of the server holding the model")
    ap.add_argument("--student-name", default="student")
    ap.add_argument("--file", type=Path, required=True, help="a Python file with the function")
    ap.add_argument("--fn", help="the function's name, when the file has more than one")
    ap.add_argument("--test", action="append", default=[], help="your own example, an `assert f(arguments) == value` line; repeat")
    ap.add_argument("--whole", type=int, default=5, help="whole answers asked for first (0: write the specification first, as V1 measured)")
    ap.add_argument("--specs", type=int, default=3, help="specifications asked for")
    ap.add_argument("--answers", type=int, default=3, help="bodies asked for a specification")
    ap.add_argument("--jobs", type=int, default=2, help="provers at once")
    ap.add_argument("--reference", action="store_true",
                    help="the writer has never seen t: put the language's reference before each question")
    ap.add_argument("--max-new", type=int, default=1024, help="tokens an answer may take")
    ap.add_argument("--save-t", type=Path, metavar="FILE", help="write the proved t program here")
    ap.add_argument("--save-python", type=Path, metavar="FILE", help="write the tested Python translation of the proved t program here")
    ap.add_argument("--certificate", type=Path, metavar="FILE", help="write the certificate here, for `dawnr check`")
    ap.add_argument("--json", type=Path)
    a = ap.parse_args(argv)
    try:
        function = read_function(a.file.read_text(encoding="utf-8"), a.fn)
        entry, drawn = entry_for(function, a.test)
    except OSError as error:
        raise SystemExit(f"verify: cannot read {a.file}: {error.strerror}")
    except Refused as refused:
        raise SystemExit(f"verify: {refused}")
    student = python_beside.api_decode("openai", [a.student], a.student_name)
    r = verify(entry, function, python_beside.referenced(student) if a.reference else student, a.specs, a.answers, max_new=a.max_new, jobs=a.jobs,
               whole=a.whole)
    print(render(r, drawn))
    if a.json:
        a.json.write_text(json.dumps(r, indent=1, default=str) + "\n", encoding="utf-8")
    shown = r["shown"] or {}
    if a.save_t and shown:
        a.save_t.write_text(shown["program"].rstrip() + "\n", encoding="utf-8")
        print(f"\nt program written to {a.save_t}")
    if a.save_python:
        source = (shown.get("python") or {}).get("source")
        if source:
            a.save_python.write_text(source if source.endswith("\n") else source + "\n", encoding="utf-8")
            print(f"\nTested Python translation of the proved t program written to {a.save_python}")
        else:
            print(f"\nNothing written to {a.save_python}: no tested Python translation is available.", file=sys.stderr)
    if a.certificate:
        import certificate
        made = certificate.from_verify(r, function)
        if made:
            certificate.write(a.certificate, made)
            print(f"\nCertificate written to {a.certificate}; `dawnr check` replays it on any machine, without the model.")
        else:
            print(f"\nNothing written to {a.certificate}: no proved t program with a matching Python comparison.", file=sys.stderr)
    return 0 if r["shown"] else 1


if __name__ == "__main__":                                      # pragma: no cover
    raise SystemExit(main())
