"""A source hint counts only when the comparison exercises it."""
import ast
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import py_sandbox
import surface
import python_seeds
import verify_probes
import verify_py


def identity(names):
    params = ", ".join(f"{name}: int" for name in names)
    return surface.parse(f"t 1\ntask pick({params}) returns (r: int)\n  ensures true\n{{\n r := {names[0]};\n}}\n")


@pytest.fixture
def capture(monkeypatch):
    runs = []

    def sandbox(code, assertions, per_test):
        runs.append(assertions)
        return {"status": "ran", "all_pass": True, "verdicts": ["pass"] * len(assertions)}

    monkeypatch.setattr(py_sandbox, "run_tests", sandbox)
    return runs


def counts(report):
    s = report["seeding"]
    assert s["mined literals"] == s["probed literals"] + sum(s["skipped literals"].values())
    return s


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
def test_repeated_definition_uses_the_body_bound_at_the_call():
    real = "def pick(x,y,z,u,v): return -1 if x == 40961 and v == 7 else x"
    src = "def pick(x,y,z,u,v): return x\n" + real
    assert verify_py.read_function(src)["shown"] == real
    r = verify_probes.check(identity("abcde"), src, "pick")
    assert r.get("first") == "assert pick(*[40961, 0, 0, 0, 7]) == 40961", r
    counts(r)


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
def test_module_decoys_leave_room_for_the_body_and_count_the_unreached_literals():
    decoys = "".join(f"0 == {100000 + 4*i}\n" for i in range(700))
    src = decoys + "def pick(n): return -1 if n in (40961,) else n"
    r = verify_probes.check(identity("n"), src, "pick")
    assert r.get("first") == "assert pick(*[40961]) == 40961", r
    s = counts(r)
    assert s["mined literals"] == 703 and s["skipped literals"]["draw budget"] > 500


@pytest.mark.parametrize("tail", [
    "pick = other", "pick = lambda n: n", "del pick", "from math import floor as pick",
    "from math import *", "class pick: pass", "class C:\n def pick(self,n): return n\npick = C().pick",
    "if flag:\n def pick(n): return n", "try:\n pick = other\nexcept Exception: pass",
    "@other\ndef pick(n): return n", "async def pick(n): return n", "exec(text)",
])
def test_source_hints_read_the_plain_definition_even_if_the_module_can_rebind_it(capture, tail):
    src = "def pick(n): return n + (n == 40961)\n" + tail
    assert verify_py.read_function(src, "pick")["fn"] == "pick"
    assert "no preferred function" not in counts(verify_probes.check(identity("n"), src, "pick"))


@pytest.mark.parametrize("error", [SyntaxError, SystemError, MemoryError, RecursionError, ValueError, RuntimeError])
@pytest.mark.parametrize("stage", ["_seed_tree", "_comparison_constant", "_comparison_inputs"])
def test_mining_failure_preserves_every_ordinary_assertion(capture, monkeypatch, error, stage):
    task = identity("n")
    examples = ["assert pick(999) == 999"]
    src = "def pick(n): return n"
    expected = verify_probes.check(task, src, "pick", examples)

    def broken(*args, **kw):
        raise error("mine")

    if stage == "_comparison_inputs":
        def partial(*args, **kw):
            yield {"n": 40961}
            raise error("mine")
        monkeypatch.setattr(python_seeds, stage, partial)
    else:
        monkeypatch.setattr(python_seeds, stage, broken)
    r = verify_probes.check(task, src + " if n != 40961 else n", "pick", examples)
    assert capture[0] == capture[1] and r["agrees"] and r["inputs"] == expected["inputs"]
    s = counts(r)
    assert s["mining error"] == error.__name__ and s["added"] == s["attempted"] == 0


@pytest.mark.parametrize("n", [0, 1, 8, 200, 20000])
def test_literal_accounting_matches_the_exact_integers_in_generated_assertions(capture, n):
    src = "def pick(n):\n markers = (-40961, 40960, 40962, 7, 0, 0x7, True)\n return n"
    r = verify_probes.check(identity("n"), src, "pick", n=n)
    tried = {ast.literal_eval(ast.parse(line).body[0].test.args[0].args[0].value)[0]
             for line in (capture[0] if capture else [])}
    values = {-40961, 40960, 40962, 7, 0}
    s = counts(r)
    assert (s["mined literals"], s["probed literals"]) == (len(values), len(values & tried))
    assert sum(s["skipped literals"].values()) == len(values - tried)


def test_module_load_failure_confirms_no_probe(monkeypatch):
    monkeypatch.setattr(py_sandbox, "run_tests", lambda *a, **k: {"status": "load-error", "why": "test"})
    r = verify_probes.check(identity("n"), "def pick(n): return n + 40961", "pick")
    s = counts(r)
    assert r["inputs"] == s["probed literals"] == 0 and s["skipped literals"] == {"sandbox load-error": 1}


def test_python311_fstring_mining_failure_returns_an_ordinary_sandbox_report():
    python = shutil.which("python3.11")
    if not python or not py_sandbox.available():
        pytest.skip("needs CPython 3.11 and the Python sandbox")
    script = """
import ast, json, sys, surface, verify_probes
sys.set_int_max_str_digits(4300)
src = 'def spare(): return f"{' + '9' * 4301 + '}"\\ndef pick(n): return n'
try:
    ast.parse(src)
except SystemError:
    pass
except (SyntaxError, ValueError):
    sys.exit(77)
else:
    sys.exit(77)
task = surface.parse('t 1\\ntask pick(n: int) returns (r: int)\\n  ensures true\\n{\\n r := n;\\n}\\n')
print(json.dumps(verify_probes.check(task, src, 'pick')))
"""
    proc = subprocess.run([python, "-c", script], env=dict(os.environ, PYTHONPATH=str(Path(__file__).resolve().parent)),
                          text=True, capture_output=True)
    if proc.returncode == 77:
        pytest.skip("this CPython build does not raise SystemError for the f-string")
    assert proc.returncode == 0, proc.stderr
    s = counts(json.loads(proc.stdout))
    assert s["mining error"] == "SystemError" and s["attempted"] == 0


def test_a_character_argument_does_not_count_as_its_integer_code_point(capture):
    src = "def pick(n):\n marker = 40961\n return n"
    r = verify_probes.check(identity("n"), src, "pick", ["assert pick('a') == 'a'"])
    s = counts(r)
    assert s["probed literals"] == 0 and sum(s["skipped literals"].values()) == 1


def test_a_finite_boolean_domain_cannot_probe_an_integer(capture):
    task = surface.parse("t 1\ntask pick(b: bool) returns (r: bool)\n  ensures true\n{\n r := b;\n}\n")
    s = counts(verify_probes.check(task, "def pick(b):\n marker = 1\n return b", "pick"))
    assert s["probed literals"] == 0 and s["skipped literals"] == {"not in drawn domain": 1}


def test_a_final_plain_definition_restores_the_binding_and_its_positional_parameters(capture):
    src = "pick = None\ndef pick(x, /, y): return -1 if x == 40961 and y == 7 else x"
    read = verify_py.read_function(src, "pick")
    assert read["params"] == ["x", "y"]
    s = counts(verify_probes.check(identity("ab"), src, "pick"))
    assert "no preferred function" not in s and any("[40961, 7]" in line for line in capture[0])


def test_a_parser_fault_in_the_verify_entry_point_names_the_unreadable_source(monkeypatch):
    def broken(*args):
        raise SystemError("parser failure")
    with monkeypatch.context() as patch:
        patch.setattr(verify_py.ast, "parse", broken)
        with pytest.raises(verify_py.Refused, match="SystemError"):
            verify_py.read_function("def pick(n): return n")


def test_a_method_in_a_separate_class_namespace_leaves_the_module_function_selected(capture):
    src = ("def pick(x,y,z,u,v): return -1 if x == 40961 and v == 7 else x\n"
           "class Other:\n def pick(self): return 42")
    assert verify_py.read_function(src, "pick")["params"] == list("xyzuv")
    s = counts(verify_probes.check(identity("abcde"), src, "pick"))
    assert "no preferred function" not in s and any("[40961, 0, 0, 0, 7]" in a for a in capture[0])


def test_unrelated_literal_data_after_a_function_preserves_its_binding(capture):
    src = "def pick(x,y,z,u,v): return -1 if x == 40961 and v == 7 else x\nsettings = {'offset': -1}"
    assert verify_py.read_function(src, "pick")["fn"] == "pick"
    s = counts(verify_probes.check(identity("abcde"), src, "pick"))
    assert "no preferred function" not in s and any("[40961, 0, 0, 0, 7]" in a for a in capture[0])


@pytest.mark.parametrize("bound, expected", [("-(-40961)", 40961), ("~40960", -40961), ("(1 << 12,)[0]", 4096)])
def test_closed_comparison_operands_use_the_integer_python_folds(capture, bound, expected):
    r = verify_probes.check(identity("n"), f"def pick(n): return -1 if n == {bound} else n", "pick")
    counts(r)
    assert any(f"[{expected}]" in line for line in capture[0])


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
@pytest.mark.parametrize("decl, ty, condition, example, witness", [
    ("", "map<int, int>", "40961 in m", "{}", "{40961: 0}"),
    ("", "map<int, int>", "m.get(0) == 40961", "{}", "{0: 40961}"),
    ("", "map<int, seq>", "40961 in m.get(0, [])", "{}", "{0: [40961]}"),
    ("", "seq<map<int, int>>", "any(40961 in d for d in m)", "[{0: 0}]", "[{40961: 0}]"),
    ("", "(int, bool, map<int, int>)", "40961 in m[2]", "(0, False, {})", "(0, False, {40961: 0})"),
    ("datatype R = Row(a: int, b: int)\n", "R", "m[1] == 40961", "(0, 0)", "(0, 40961)"),
    ("datatype Item = Text(s: seq) | Number(i: int)\n", "map<int, Item>", "m.get(0) == 40961",
     "{0: []}", "{0: 40961}"),
    ("", "set", "40961 in m", "{0}", "{40961}"),
    ("", "seq<seq>", "any(40961 in row for row in m)", "[[0]]", "[[40961]]"),
    ("", "array", "40961 in m", "[0]", "[40961]"),
])
def test_seed_reaches_each_typed_integer_position(decl, ty, condition, example, witness):
    task = surface.parse(decl + f"t 1\ntask pick(m: {ty}) returns (r: int)\n  ensures true\n{{\n r := 0;\n}}\n")
    src = f"def pick(m): return int({condition})"
    assert py_sandbox.run_tests(src, [f"assert pick({witness}) == 1"])["all_pass"]
    r = verify_probes.check(task, src, "pick", [f"assert pick({example}) == 0"], n=20000)
    s = counts(r)
    assert r.get("first") and not r["agrees"] and s["probed literals"] >= 1, r
    assert s["attempted"] <= verify_probes.interp.MAX_POINTS


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
@pytest.mark.parametrize("ty, cond, example", [
    ("seq", "len(m) >= 2 and m[1] == markers[-1]", "[0]"),
    ("array", "len(m) >= 2 and m[1] == markers[-1]", "[0]"),
    ("set", "markers[-1] in m", "{0}"),
    ("seq<seq>", "any(markers[-1] in row for row in m)", "[[0]]"),
    ("(bool, int)", "m[1] == markers[-1]", "(False, 0)"),
])
def test_later_literals_reach_integer_positions_beyond_the_alphabet_cutoff(ty, cond, example):
    task = surface.parse(f"t 1\ntask pick(m: {ty}) returns (r: int)\n  ensures true\n{{\n r := 0;\n}}\n")
    markers = tuple(range(41000, 41080, 4))
    src = f"def pick(m):\n markers = {markers}\n return int({cond})"
    r = verify_probes.check(task, src, "pick", [f"assert pick({example}) == 0"], n=20000)
    counts(r)
    assert r.get("first") and not r["agrees"], r


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
@pytest.mark.parametrize("src", [
    "from __future__ import annotations\ndef pick(n: int): return n\nif __name__ == '__main__': pick(0)",
    "def pick(n: int): return n\nLIMIT = 32 * 1024",
])
def test_import_guards_and_unrelated_module_calculations_admit_comparison(src):
    assert py_sandbox.run_tests(src, ["assert pick(7) == 7"])["all_pass"]
    assert verify_py.read_function(src)["fn"] == "pick"
    assert verify_probes.check(identity("n"), src, "pick")["agrees"]


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
def test_one_supplemental_slot_runs_a_new_boundary():
    src = "def pick(n): return -1 if n == 40961 else n"
    r = verify_probes.check(identity("n"), src, "pick", n=1)
    assert r.get("first") == "assert pick(*[40961]) == 40961", r
    assert counts(r)["added"] == 1 and r["inputs"] == 2


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
def test_a_neighbour_outside_the_digit_limit_leaves_other_map_probes_intact():
    task = surface.parse("t 1\ntask pick(m: map<int, int>) returns (r: int)\n  ensures true\n{\n r := 0;\n}\n")
    source = "def pick(m): return int(40961 in m)"
    tests = ["assert pick({}) == 0"]
    limit = sys.get_int_max_str_digits()
    try:
        sys.set_int_max_str_digits(4300)
        control = verify_probes.check(task, source, "pick", tests)
        r = verify_probes.check(task, source + "\nmarker = " + "9" * 4300, "pick", tests)
    finally:
        sys.set_int_max_str_digits(limit)
    assert control.get("first") == "assert pick(*[{40961: 0}]) == 0", control
    assert r.get("first") == control["first"], r
    assert counts(r)["skipped boundaries"] == {"integer digit limit": 1}


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
@pytest.mark.parametrize("condition, args, budget", [
    ("a == 40961 and b == 7", [40961, 7], 200),
    ("a == 40961 and b == 7", [40961, 7], 20000),
    ("-0xa001 == b and not a", [0, -40961], 200),
    ("40960 < a < 40962 and not b", [40961, 0], 200),
    ("not (b ^ 40961) and not a", [0, 40961], 200),
    ("(1 << 16) == a and not b", [65536, 0], 200),
])
def test_python_literals_and_neighbours_reach_a_sparse_mismatch(condition, args, budget):
    task = surface.parse((Path(__file__).parent / "flight" / "px4_max.t").read_text())
    source = f"def px4_max(a, b):\n    if {condition}:\n        return -1\n    return max(a, b)\n"
    tests = ["assert px4_max(1, 2) == 2", "assert px4_max(5, 3) == 5"]
    report = verify_probes.check(task, source, "px4_max", tests, n=budget, outside=0)
    assert not report["agrees"], report
    assert report["first"] == f"assert px4_max(*{args}) == {max(args)}"
    added = report["seeding"]["added"]
    assert 0 < added <= min(budget, verify_probes.interp.MAX_POINTS)
    assert report["inputs"] == min(budget, verify_probes.interp.MAX_POINTS) + len(tests) + added


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
def test_a_literal_reaches_each_integer_position_within_a_wide_calls_budget():
    task = surface.parse("t 1\ntask pick(a: int, b: int, c: int, d: int, e: int) returns (r: int)\n"
                 "  ensures r == a\n{\n  r := a;\n}")
    for name in ("a", "b", "c", "d", "e"):
        source = f"def pick(a, b, c, d, e):\n    return a + ({name} == 40961)\n"
        report = verify_probes.check(task, source, "pick", n=200)
        assert not report["agrees"] and "40961" in report["first"], (name, report)
    source = "def pick(x, y, z, u, v):\n    return -1 if x == 40961 and 7 == v else x\n"
    report = verify_probes.check(task, source, "pick", n=200)
    assert not report["agrees"] and "40961" in report["first"] and "7]" in report["first"], report


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
def test_seeds_preserve_a_mismatch_at_an_ordinary_input():
    task = surface.parse((Path(__file__).parent / "flight" / "px4_max.t").read_text())
    source = "def px4_max(a, b):\n    marker = 40961\n    return -1 if not a and str(b) == '4' else max(a, b)\n"
    report = verify_probes.check(task, source, "px4_max", n=200)
    assert not report["agrees"] and report["first"] == "assert px4_max(*[0, 4]) == 4", report


@pytest.mark.parametrize("n", [0, 5, 200, 20000])
def test_the_ordinary_assertions_remain_a_prefix_including_examples_and_refusals(monkeypatch, n):
    from test_to_python import DIVMOD
    task = surface.parse(DIVMOD.strip() + "\n")
    runs = []

    def capture(src, assertions, per_test):
        runs.append(assertions)
        return {"status": "ran", "all_pass": True}

    monkeypatch.setattr(py_sandbox, "run_tests", capture)
    tests = ["assert divmod_t(7, 2) == 3001"]
    plain = "def divmod_t(a, b): pass"
    for code in (plain, plain + "\nmarker = 40961"):
        report = verify_probes.check(task, code, "divmod_t", tests, n=n, outside=5)
    ordinary, combined = runs
    assert [line for line in combined if line in ordinary] == ordinary
    assert len(combined) == report["inputs"] + report["refused"]
    seeds = report["seeding"]
    assert seeds["attempted"] == (seeds["already drawn"] + seeds["added"]
                                  + sum(seeds["skipped inputs"].values()))


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
def test_a_nested_result_can_exceed_the_seed_text_budget_without_expanding_it(monkeypatch):
    monkeypatch.setattr(python_seeds, "_SEED_TEXT_LIMIT", 4096)
    task = surface.parse("t 1\ntask copies(n: int) returns (r: seq<seq>)\n"
                 "  requires n >= 0 and (n < 4 or n / 10 == 8)\n  ensures true\n"
                 "{\n  r := seq(n, seq(n, 0));\n}")
    source = ("def copies(n):\n    marker = 81\n"
              "    return [[0] * n] * n\n")
    report = verify_probes.check(task, source, "copies", n=10, outside=0)
    assert report["agrees"], report
    assert report["seeding"]["skipped inputs"]["seed assertion size"] > 0


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
def test_an_uncarriable_helper_literal_is_reported_and_other_seeds_still_run():
    task = surface.parse((Path(__file__).parent / "flight" / "px4_max.t").read_text())
    helper = "def unused():\n    return 0x1" + "0" * 4300 + "\n"
    source = helper + "def px4_max(a, b):\n    return max(a, b)\n"
    good = verify_probes.check(task, source, "px4_max", n=200)
    assert good["agrees"] and good["inputs"] == 200, good
    assert good["seeding"]["skipped literals"] == {"integer digit limit": 1}
    sparse = source.replace("return max(a, b)", "return -1 if a == 40961 and b == 7 else max(a, b)")
    bad = verify_probes.check(task, sparse, "px4_max", n=200)
    assert not bad["agrees"] and bad["first"] == "assert px4_max(*[40961, 7]) == 40961", bad


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
@pytest.mark.parametrize("helper", ["def spare(): return {}",
                                    pytest.param("def spare(x):\n    match x:\n        case -{}: return False",
                                                 marks=pytest.mark.skipif(sys.version_info < (3, 10), reason="match syntax"))])
def test_a_decimal_past_the_parent_digit_limit_leaves_the_other_seeds_available(helper):
    task = surface.parse((Path(__file__).parent / "flight" / "px4_max.t").read_text())
    source = (helper.format("9" * 641) + "\n"
              "def px4_max(a, b): return -1 if a == 40961 and b == 7 else max(a, b)")
    original = sys.get_int_max_str_digits()
    try:
        sys.set_int_max_str_digits(640)
        report = verify_probes.check(task, source, "px4_max")
    finally:
        sys.set_int_max_str_digits(original)
    assert report.get("first") == "assert px4_max(*[40961, 7]) == 40961", report
    assert report["seeding"]["skipped literals"] == {"integer digit limit": 1}


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
def test_a_seed_with_an_unprintable_result_is_counted_without_losing_ordinary_checks():
    task = surface.parse("t 1\ntask twice(n: int) returns (r: int)\n  ensures true\n{\n  r := sum([n, n]);\n}")
    source = "def twice(n):\n    marker = 8" + "0" * 4299 + "\n    return n + n\n"
    report = verify_probes.check(task, source, "twice", n=200)
    assert report["agrees"], report
    assert report["seeding"]["skipped inputs"]["integer digit limit"] == 3
    assert report["inputs"] == verify_probes.check(task, "def twice(n): return n + n", "twice", n=200)["inputs"]


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
def test_reordered_set_leaves_one_slot_for_a_distinct_input():
    task = surface.parse("t 1\ntask pick(s: set) returns (r: int)\n"
                         "  requires s == {-1,-2} or s == {-1,40961}\n  ensures r == 0\n{\n r := 0;\n}\n")
    code = "def pick(s): return int(s == {-1,40961})"
    r = verify_probes.check(task, code, "pick", n=1)
    assert not r["agrees"], r
    assert "40961" in r["first"] and r["inputs"] == 2 and counts(r)["added"] == 1


@pytest.mark.parametrize("kind", ["set[int]", "dict[int, int]"])
def test_drawn_examples_count_reordered_collections_once(monkeypatch, kind):
    monkeypatch.setitem(verify_py._DRAWS, "int", [-1, -2, -2, -1])
    pool = verify_py._pool(kind)
    assert len(pool) == len({frozenset(v) for v in pool}), pool
    first = {-1: 0, -2: 0} if kind.startswith("dict") else set([-1, -2])
    second = {-2: 0, -1: 0} if kind.startswith("dict") else set([-2, -1])
    monkeypatch.setitem(verify_py._DRAWS, kind, [first, second])
    assert len(verify_py.drawn_inputs([kind])) == 1


def test_drawn_examples_keep_the_first_nested_argument_and_its_python_types(monkeypatch):
    left = ({"b": [{-1, -2}], "a": [(True,)]},)
    right = ({"a": [(True,)], "b": [set([-2, -1])]},)
    integer = ({"a": [(1,)], "b": [set([-2, -1])]},)
    monkeypatch.setitem(verify_py._DRAWS, "int", [left, right, integer, list(left)])
    draws = verify_py.drawn_inputs(["int"])
    assert len(draws) == 3 and draws[0][0] is left
    assert list(draws[0][0][0]) == ["b", "a"] and draws[1][0] is integer and type(draws[2][0]) is list
