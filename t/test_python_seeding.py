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
import to_python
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
    r = to_python.check(identity("abcde"), src, "pick")
    assert r.get("first") == "assert pick(*[40961, 0, 0, 0, 7]) == 40961", r
    counts(r)


@pytest.mark.skipif(not py_sandbox.available(), reason="needs Python sandbox")
def test_module_decoys_leave_room_for_the_body_and_count_the_unreached_literals():
    decoys = "".join(f"0 == {100000 + 4*i}\n" for i in range(700))
    src = decoys + "def pick(n): return -1 if n in (40961,) else n"
    r = to_python.check(identity("n"), src, "pick")
    assert r.get("first") == "assert pick(*[40961]) == 40961", r
    s = counts(r)
    assert s["mined literals"] == 703 and s["skipped literals"]["draw budget"] > 500


@pytest.mark.parametrize("tail", [
    "pick = other", "pick = lambda n: n", "del pick", "from math import floor as pick",
    "from math import *", "class pick: pass", "class C:\n def pick(self,n): return n\npick = C().pick",
    "if flag:\n def pick(n): return n", "try:\n pick = other\nexcept Exception: pass",
    "@other\ndef pick(n): return n", "async def pick(n): return n", "exec(text)",
])
def test_unresolved_binding_has_one_reason_for_both_readers(capture, tail):
    src = "def pick(n): return n + (n == 40961)\n" + tail
    with pytest.raises(verify_py.Refused) as exc:
        verify_py.read_function(src, "pick")
    s = counts(to_python.check(identity("n"), src, "pick"))
    assert s["no preferred function"] == str(exc.value)


@pytest.mark.parametrize("error", [SyntaxError, SystemError, MemoryError, RecursionError, ValueError, RuntimeError])
@pytest.mark.parametrize("stage", ["_seed_tree", "_comparison_constant", "_comparison_inputs"])
def test_mining_failure_preserves_every_ordinary_assertion(capture, monkeypatch, error, stage):
    task = identity("n")
    examples = ["assert pick(999) == 999"]
    src = "def pick(n): return n"
    expected = to_python.check(task, src, "pick", examples)

    def broken(*args, **kw):
        raise error("mine")

    if stage == "_comparison_inputs":
        def partial(*args, **kw):
            yield {"n": 40961}
            raise error("mine")
        monkeypatch.setattr(to_python, stage, partial)
    else:
        monkeypatch.setattr(to_python, stage, broken)
    r = to_python.check(task, src + " if n != 40961 else n", "pick", examples)
    assert capture[0] == capture[1] and r["agrees"] and r["inputs"] == expected["inputs"]
    s = counts(r)
    assert s["mining error"] == error.__name__ and s["mined literals"] == s["added"] == s["attempted"] == 0


@pytest.mark.parametrize("n", [0, 1, 8, 200, 20000])
def test_literal_accounting_matches_the_exact_integers_in_generated_assertions(capture, n):
    src = "def pick(n):\n markers = (-40961, 40960, 40962, 7, 0, 0x7, True)\n return n"
    r = to_python.check(identity("n"), src, "pick", n=n)
    tried = {ast.literal_eval(ast.parse(line).body[0].test.args[0].args[0].value)[0]
             for line in (capture[0] if capture else [])}
    values = {-40961, 40960, 40962, 7, 0}
    s = counts(r)
    assert (s["mined literals"], s["probed literals"]) == (len(values), len(values & tried))
    assert sum(s["skipped literals"].values()) == len(values - tried)


def test_module_load_failure_confirms_no_probe(monkeypatch):
    monkeypatch.setattr(py_sandbox, "run_tests", lambda *a, **k: {"status": "load-error", "why": "test"})
    r = to_python.check(identity("n"), "def pick(n): return n + 40961", "pick")
    s = counts(r)
    assert r["inputs"] == s["probed literals"] == 0 and s["skipped literals"] == {"sandbox load-error": 1}


def test_python311_fstring_mining_failure_returns_an_ordinary_sandbox_report():
    python = shutil.which("python3.11")
    if not python or not py_sandbox.available():
        pytest.skip("needs CPython 3.11 and the Python sandbox")
    script = """
import ast, json, sys, surface, to_python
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
print(json.dumps(to_python.check(task, src, 'pick')))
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
    r = to_python.check(identity("n"), src, "pick", ["assert pick('a') == 'a'"])
    s = counts(r)
    assert s["probed literals"] == 0 and s["skipped literals"] == {"argument representation": 1}


def test_a_finite_boolean_domain_cannot_probe_an_integer(capture):
    task = surface.parse("t 1\ntask pick(b: bool) returns (r: bool)\n  ensures true\n{\n r := b;\n}\n")
    s = counts(to_python.check(task, "def pick(b):\n marker = 1\n return b", "pick"))
    assert s["probed literals"] == 0 and s["skipped literals"] == {"not in drawn domain": 1}


def test_a_final_plain_definition_restores_the_binding_and_its_positional_parameters(capture):
    src = "pick = None\ndef pick(x, /, y): return -1 if x == 40961 and y == 7 else x"
    read = verify_py.read_function(src, "pick")
    assert read["params"] == ["x", "y"]
    s = counts(to_python.check(identity("ab"), src, "pick"))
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
    s = counts(to_python.check(identity("abcde"), src, "pick"))
    assert "no preferred function" not in s and any("[40961, 0, 0, 0, 7]" in a for a in capture[0])


def test_unrelated_literal_data_after_a_function_preserves_its_binding(capture):
    src = "def pick(x,y,z,u,v): return -1 if x == 40961 and v == 7 else x\nsettings = {'offset': -1}"
    assert verify_py.read_function(src, "pick")["fn"] == "pick"
    s = counts(to_python.check(identity("abcde"), src, "pick"))
    assert "no preferred function" not in s and any("[40961, 0, 0, 0, 7]" in a for a in capture[0])


@pytest.mark.parametrize("bound, expected", [("-(-40961)", 40961), ("~40960", -40961), ("(1 << 12,)[0]", 4096)])
def test_closed_comparison_operands_use_the_integer_python_folds(capture, bound, expected):
    r = to_python.check(identity("n"), f"def pick(n): return -1 if n == {bound} else n", "pick")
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
    r = to_python.check(task, src, "pick", [f"assert pick({example}) == 0"], n=20000)
    s = counts(r)
    assert r.get("first") and not r["agrees"] and s["probed literals"] >= 1, r
    assert s["attempted"] <= to_python.interp.MAX_POINTS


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
    r = to_python.check(task, src, "pick", [f"assert pick({example}) == 0"], n=20000)
    counts(r)
    assert r.get("first") and not r["agrees"], r
