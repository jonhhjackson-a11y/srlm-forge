"""The comparison archive keeps the interpreter input and the Python call made from it."""
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import interp
import py_sandbox
import surface
import typed_values
import verify_probes as probes


INNER = "datatype Inner = Missing | Value(v: int)\n"
OUTER = INNER + "datatype Outer = Absent | Present(v: Inner)\n"
missing = interp.Ctor("Inner", "Missing", ())
absent = interp.Ctor("Outer", "Absent", ())
present_missing = interp.Ctor("Outer", "Present", (missing,))
zero = "def pick(x): return 0"
sandbox = pytest.mark.skipif(not py_sandbox.available(), reason="requires Python sandbox")


def task(ty, decl="", clauses="", out="int", body="r := 0;"):
    return surface.parse(f"{decl}t 1\ntask pick(x: {ty}) returns (r: {out})\n{clauses}"
                         f"  ensures true\n{{\n {body}\n}}\n")


def archive(report):
    assert report["agrees"], report
    return json.loads(json.dumps(report["probes"]))


@pytest.mark.parametrize("ty,value,decl,example", [
    ("bool", True, "", None), ("int", -1, "", None), ("int", -(1 << 16000), "", None),
    ("real", Fraction(1, 3), "", None), ("float", -0.0, "", None), ("float", 5e-324, "", None),
    ("int", 0xd800, "", "'x'"), ("seq", (0xd800, 0xdc00), "", "'ab'"),
    ("seq<seq>", ((97,), (98, 99)), "", "['ab']"), ("seq<seq>", ((97,), (98,)), "", "('ab',)"),
    ("seq", (1, 2), "", None), ("seq<seq>", ((1,), (2,)), "", None),
    ("seq<bool>", (True, False), "", None), ("array", (1, 2), "", None),
    ("set", frozenset([-1, -2]), "", None),
    ("map<set, int>", interp.MapV.of([(frozenset([-1, -2]), 4)]), "", None),
    ("set<bool>", frozenset(), "", "{}"),
    ("set<Outer>", frozenset([absent, present_missing]), OUTER, None),
    ("(int, bool)", interp.Pair(1, True), "", None),
    ("(int, bool, seq)", interp.Tup((3, False, (97,))), "", None),
    ("map<int, int>", interp.MapV.of([(3, 5)]), "", None),
    ("seq<map<int, int>>", (interp.MapV.of([(3, 5)]),), "", None),
    ("map<Outer, int>", interp.MapV.of([(absent, 1), (present_missing, 2)]), OUTER, None),
    ("Inner", missing, INNER, None),
    ("Record", interp.Ctor("Record", "Fields", (1, True)),
     "datatype Record = Fields(i: int, b: bool)\n", None),
    ("Kind", interp.Ctor("Kind", "Flag", (True,)), "datatype Kind = Flag(b: bool) | Number(i: int)\n", None),
    ("Inner", interp.Ctor("Inner", "Value", (4,)), INNER, None), ("Outer", present_missing, OUTER, None),
], ids="bool int large-int real float-negative-zero float-subnormal char string strings strings-tuple seq nested-seq bool-seq array set frozen-key empty-set-as-dict option-set pair product map nested-map option-map nullary record sum option nested-option".split())
def test_original_input(monkeypatch, ty, value, decl, example):
    program = task(ty, decl)
    tests = [f"assert pick({example}) == 0"] if example else []
    monkeypatch.setattr(interp, "domain", lambda *a: iter([{"x": value}]))
    calls = []
    def run(src, assertions, **kw):
        calls.append(assertions)
        return {"status": "ran", "all_pass": True}
    monkeypatch.setattr(py_sandbox, "run_tests", run)
    rows = archive(probes.check(program, zero, "pick", tests, n=1, seed=False))
    original, = probes.unpack(rows[0]["t args"])
    assert typed_values.same_value(original, value) and type(original) is type(value)
    if type(value) is float:
        assert original.hex() == value.hex()
    assert probes.replay(program, zero, "pick", tests, rows)["agrees"]
    assert calls[0] == calls[1]


@sandbox
def test_real_argument_and_result():
    program, source = task("real", out="real", body="r := x;"), "def pick(x): return x"
    rows = archive(probes.check(program, source, "pick", n=20, seed=False))
    assert any(probes.unpack(r["answer"]).denominator != 1 for r in rows)
    assert probes.replay(program, source, "pick", [], rows) == {"agrees": True, "inputs": len(rows)}


@sandbox
def test_nested_option_requires():
    program = task("Outer", OUTER, "  requires x != Outer.Absent\n")
    rows = archive(probes.check(program, zero, "pick", n=20, seed=False))
    assert any(probes.unpack(r["args"]) == [None] for r in rows)
    assert probes.replay(program, zero, "pick", [], rows)["agrees"]


@sandbox
def test_refusal_keeps_original_constructor(monkeypatch):
    program = task("Outer", OUTER, "  requires x != Outer.Present(Inner.Missing)\n")
    ok = interp.Ctor("Outer", "Present", (interp.Ctor("Inner", "Value", (2,)),))
    monkeypatch.setattr(interp, "domain", lambda *a: iter([{"x": present_missing}, {"x": ok}]))
    code = "def pick(x):\n if x is None: raise ValueError()\n return 0"
    rows = archive(probes.check(program, code, "pick", n=2, outside=1, seed=False))
    assert probes.unpack(rows[-1]["t args"]) == [present_missing]
    assert probes.replay(program, code, "pick", [], rows)["agrees"]


@sandbox
def test_explicit_examples_keep_both_inputs():
    program = task("seq", out="seq", body="r := x;")
    tests = ["assert pick([0]) == [0]", "assert pick((0,)) == (0,)"]
    source = "def pick(x): return x"
    rows = archive(probes.check(program, source, "pick", tests, n=0, seed=False))
    assert [probes.unpack(r["t args"]) for r in rows] == [[(0,)], [(0,)]]
    assert [probes.unpack(r["args"]) for r in rows] == [[[0]], [(0,)]]
    assert probes.replay(program, source, "pick", tests, rows)["agrees"]


@sandbox
def test_array_writes_keep_initial_input():
    program = task("array", clauses="  requires len(x) > 0\n  modifies x\n", body="x[0] := 7;\n r := 0;")
    source = "def pick(x):\n x[0] = 7\n return 0"
    rows = archive(probes.check(program, source, "pick", n=3, seed=False))
    assert all(probes.unpack(r["t args"]) == [tuple(probes.unpack(r["args"])[0])] for r in rows)
    assert any(probes.unpack(r["args"]) != probes.unpack(r["heap"]) for r in rows)
    assert probes.replay(program, source, "pick", [], rows)["agrees"]


@pytest.mark.parametrize("where", ["ordinary", "supplemental"])
@pytest.mark.parametrize("value", [object(), type("Numbers", (list,), {})([1]), float("inf")],
                         ids=["object", "subclass", "nonfinite"])
def test_unrecordable_candidate(monkeypatch, where, value):
    program = task("int")
    if where == "ordinary":
        monkeypatch.setattr(interp, "domain", lambda *a: iter([{"x": value}]))
    else:
        monkeypatch.setattr(probes.python_seeds, "_comparison_inputs", lambda *a: iter([{"x": value}]))
    result = probes.check(program, zero, "pick", n=1)
    assert result.get("abstained") and type(value).__name__ in result["why"], result


def test_recursive_boundary_declines():
    program = task("Chain", "datatype Chain = End | Link(next: Chain)\n")
    report = probes.check(program, zero, "pick")
    assert report.get("abstained") and "recurs" in report["why"].lower()


@sandbox
def test_supplemental_inputs_satisfy_typed_domain_gate():
    program = task("int", clauses="  requires x >= 3 * 2000000000\n", out="map<int, int>", body="r := map[];")
    code = "def pick(x):\n boundary = 6000000000\n return {}"
    correct = probes.check(program, code, "pick", n=10)
    assert correct["agrees"] and correct["inputs"] == correct["seeding"]["added"] == 2, correct
    assert probes.replay(program, code, "pick", [], archive(correct))["agrees"]
    wrong = code.replace("return {}", "return {1: 0} if x == boundary else {}")
    assert probes.check(program, wrong, "pick", n=10)["first"] == "assert pick(*[6000000000]) == {}"
    assert probes.check(program, code, "pick", seed=False)["abstained"]


def test_both_draw_limits_count_every_literal(monkeypatch):
    monkeypatch.setattr(py_sandbox, "run_tests", lambda *a, **kw: {"status": "ran", "all_pass": True})
    source = "def pick(x):\n markers = (" + ", ".join(map(str, range(10000, 19000, 3))) + ")\n return x"
    tally = probes.check(task("int", body="r := x;"), source, "pick", n=10)["seeding"]
    assert tally["mined literals"] == 3000
    assert tally["probed literals"] + tally["skipped literals"]["draw budget"] == 3000, tally


@sandbox
def test_rejected_specification_draw_is_recorded(monkeypatch):
    import answer
    import spec_check
    program = surface.parse("t 1\ntask pick(x: int) returns (r: int)\n  ensures r == x\n{\n r := x;\n}\n")
    code = "def pick(x): return x"
    entry = answer.entry_of("", ["assert pick(2) == 2"], typed=True)
    monkeypatch.setattr(spec_check, "draw_beyond", lambda *a, **kw: typed_values.NO_VALUE)
    issued = probes.measure(program, entry, code)
    calls = json.loads(json.dumps(issued["specification calls"]))
    assert list(calls[-1]) == ["draw"]
    assert probes.unpack(calls[-1]["draw"])[0] is typed_values.NO_VALUE
    monkeypatch.setattr(spec_check, "draw_beyond", lambda *a, **kw: pytest.fail("replay sampled"))
    replayed = probes.measure(program, entry, code, calls)
    assert replayed["larger"] == issued["larger"] and replayed["passes"] == issued["passes"]


def test_archive_validates_declared_result(monkeypatch):
    program = task("int", body="if x == 0 { r := true; } else { r := x; }")
    monkeypatch.setattr(interp, "domain", lambda *a: iter([{"x": 0}, {"x": 2}]))
    monkeypatch.setattr(py_sandbox, "run_tests", lambda *a, **kw: {"status": "ran", "all_pass": True})
    rows = archive(probes.check(program, "def pick(x): return x", "pick", seed=False))
    assert [r["args"] for r in rows] == [[2]]


@sandbox
def test_fraction_argument_reaches_python():
    program = task("real")
    rows = archive(probes.check(program, zero, "pick", n=12, seed=False))
    assert any(probes.unpack(r["args"])[0].denominator != 1 for r in rows)
    assert probes.replay(program, zero, "pick", [], rows)["agrees"]


def test_cyclic_input_declines(monkeypatch):
    value = []
    value.append(value)
    monkeypatch.setattr(interp, "domain", lambda *a: iter([{"x": value}]))
    result = probes.check(task("int"), zero, "pick", seed=False)
    assert result.get("abstained") and "recurs" in result["why"].lower()


def test_interpreter_value_without_python_spelling_declines():
    program = task("map<int, real>")
    result = probes.check(program, zero, "pick", seed=False)
    assert result.get("abstained") and "MapV" in result["why"]


@sandbox
def test_example_replay_runs_on_the_archived_t_input(monkeypatch):
    program = task("seq", out="seq", body="r := x;")
    code, tests = "def pick(x): return x", ["assert pick((0,)) == (0,)"]
    rows = archive(probes.check(program, code, "pick", tests, n=0, seed=False))
    monkeypatch.setattr(probes.spec_experiment, "bind_point", lambda *a: pytest.fail("replay rebound a Python example"))
    assert probes.replay(program, code, "pick", tests, rows)["agrees"]
    rows[0]["t args"] = probes.pack([(1,)])
    with pytest.raises(ValueError, match="pick"):
        probes.replay(program, code, "pick", tests, rows)


@sandbox
def test_replay_requires_the_original_t_input():
    program = task("int")
    rows = archive(probes.check(program, zero, "pick", n=1, seed=False))
    with pytest.raises(ValueError, match="original t input"):
        probes.replay(program, zero, "pick", [], [{k: v for k, v in rows[0].items() if k != "t args"}])
    rows[0]["args"] = [True]
    with pytest.raises(ValueError, match="Python arguments"):
        probes.replay(program, zero, "pick", [], rows)


@sandbox
@pytest.mark.parametrize("ty,source,example", [
    ("seq<seq>", "def pick(x): return tuple(x)", "assert pick(['ab']) == ('ab',)"),
    ("seq<seq>", "def pick(x): return [tuple(v) for v in x]", "assert pick([[1]]) == [(1,)]"),
    ("(int, bool)", "def pick(x): return x", "assert pick((3, True)) == (3, True)"),
    ("map<int, seq>", "def pick(x): return x", "assert pick({2: 'ab'}) == {2: 'ab'}"),
    ("set<bool>", "def pick(x): return x", "assert pick({}) == {}"),
], ids=["tuple-of-strings", "nested-tuple", "pair", "map", "empty-set"])
def test_written_result_shape(ty, source, example):
    program = task(ty, out=ty, body="r := x;")
    rows = archive(probes.check(program, source, "pick", [example], n=6, seed=False))
    assert all("t args" in row for row in rows)
    assert probes.replay(program, source, "pick", [example], rows)["agrees"]


def test_verify_declines_a_recursive_python_boundary():
    import answer
    import verify_py
    program = task("Chain", "datatype Chain = End | Link(next: Chain)\n")
    tests = ["assert pick(None) == 0", "assert pick(1) == 0"]
    result = verify_py._compared(program, zero, "pick", tests, answer.entry_of("", tests, typed=True))
    assert result.get("abstained") and "recurs" in result["why"].lower()


@sandbox
def test_unrecordable_specification_draw_names_the_value(monkeypatch):
    import answer
    import spec_check
    program = surface.parse("t 1\ntask pick(x: int) returns (r: int)\n  ensures r == x\n{\n r := x;\n}\n")
    code, tests = "def pick(x): return x", ["assert pick(2) == 2"]
    monkeypatch.setattr(spec_check, "draw_beyond", lambda *a, **kw: object())
    report = probes.measure(program, answer.entry_of("", tests, typed=True), code)
    assert not report["passes"] and "object" in report["why"], report


def test_no_generated_call_credits_no_literal():
    program = task("int", clauses="  requires x >= 1\n", out="map<int, int>", body="r := map[];")
    result = probes.check(program, "def pick(x):\n marker = 7000\n return {}", "pick", ["assert pick(7000) == {}"], n=0)
    assert result["abstained"] and result["inputs"] == 0
    assert result["seeding"]["probed literals"] == 0 and sum(result["seeding"]["skipped literals"].values()) == 1


@sandbox
def test_invalid_t_example_keeps_the_number_of_calls_that_ran():
    program, tests = task("int"), ["assert pick(23) == 1"]
    result = probes.check(program, "def pick(x): return 1", "pick", tests, n=0)
    assert not result["agrees"] and result["inputs"] == 1 and "t test" in result["why"], result


@sandbox
def test_distinct_t_constructors_share_a_python_argument():
    program = task("Choice", "datatype Choice = A(v: int) | B(v: int)\n",
                   body="r := case x { A(k) => 0, B(k) => if k == 5 * 8192 + 1 then 1 else 0 };")
    result = probes.check(program, "def pick(x):\n marker = 40961\n return 0", "pick", n=20)
    assert not result["agrees"] and result.get("first") == "assert pick(*[40961]) == 1", result
