"""t/certificate.py: a shown answer's record, and the check that replays it without the model. Proof-carrying
code's property is the one tested (Necula and Lee, 1996): a certificate that was altered is "either invalid or
harmless", and a prover this machine lacks is never counted."""
import copy
import functools
import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import answer                                                   # noqa: E402
import certificate                                              # noqa: E402
import prove                                                    # noqa: E402
import py_sandbox                                               # noqa: E402
import run_par                                                  # noqa: E402
import spec_check                                               # noqa: E402

sandbox = pytest.mark.skipif(not py_sandbox.available(), reason="no sandbox for model-written Python here")

ALL = {k: "verified / refuted" for k in spec_check.KERNELS}
ONLY_DAFNY = {k: ("verified / refuted" if k == "dafny" else certificate.ABSENT) for k in spec_check.KERNELS}
SPEC = """t 1
gate loops
task total(a: seq) returns (r: int)
  ensures r == sum_to(a, len(a))
spec fun sum_to(s: seq, n: int): int
  decreases n
= if n <= 0 then 0 else sum_to(s, n - 1) + s[n - 1]
{
  r := 0;
  var i: int := 0;
  while i < len(a)
    invariant 0 <= i and i <= len(a)
    invariant r == sum_to(a, i)
    decreases len(a) - i
  {
    r := r + a[i];
    i := i + 1;
  }
}
"""
TESTS = ["assert total([1, 2, 3]) == 6", "assert total([]) == 0"]
VERSIONS = {"dafny": "4.11.0"}


def prover(cells_for):
    return lambda tasks, jobs: {t["name"]: cells_for(t) for t in tasks}


def proved(tests=TESTS, cells=ALL):
    spec = prove.read_spec(SPEC)
    r = prove.prove(spec, None, prover=prover(lambda t: cells), tests=prove.read_tests(tests, spec))
    assert r["shown"], r
    return certificate.from_proof(r, tests, versions=VERSIONS, now="2026-10-05T09:00:00Z")


def resealed(cert, **changes):
    """The certificate with its predicate changed and every digest taken again: what a careful forger would write."""
    c = copy.deepcopy(cert)
    c["predicate"].update(changes)
    c["subject"] = [{"name": n, "digest": {"sha256": certificate.digest(t)}} for n, t in certificate._artifacts(c["predicate"])]
    return c


def results(report):
    return {s["what"]: s["result"] for s in report["steps"]}


def test_a_certificate_is_an_in_toto_statement_naming_what_was_proved_and_by_what():
    c = proved()
    assert c["_type"] == "https://in-toto.io/Statement/v1" and c["predicateType"] == certificate.PREDICATE
    p = c["predicate"]
    assert p["kind"] == "prove" and p["function"] == "total" and p["tests"] == TESTS
    assert p["specification"] == ["ensures r == sum_to(a, len(a))"]
    assert p["proved"]["by"] == sorted(spec_check.KERNELS) and p["proved"]["cells"] == ALL
    assert p["made"] == {"at": "2026-10-05T09:00:00Z", "provers": VERSIONS, "dawnr": p["made"]["dawnr"]}
    names = {s["name"]: s["digest"]["sha256"] for s in c["subject"]}
    assert names["program.t"] == certificate.digest(p["program"])
    assert json.loads(json.dumps(c)) == c                       # plain JSON: any envelope can sign it


def test_nothing_shown_means_no_certificate():
    assert certificate.from_proof({"shown": None, "name": "total"}) is None
    assert certificate.from_answer({"shown": None, "fn": "double"}) is None


def test_the_check_replays_every_step_and_says_reproduced():
    report = certificate.check(proved(), prover=prover(lambda t: ALL))
    assert report["verdict"] == certificate.REPRODUCED and report["proved here"] == sorted(spec_check.KERNELS)
    r = results(report)
    assert r["digests"] == r["program"] == r["specification"] == r["tests"] == r["proof"] == r["measured"] == "ok"
    assert r["counterexample"] == "ok"
    text = certificate.render(report)
    assert text.startswith("REPRODUCED: proved here by 7 provers")
    assert "What it establishes: `total` meets" in text and "ensures r == sum_to(a, len(a))" in text
    assert "does not establish that this specification is what was meant" in text


@sandbox
def test_a_verify_certificate_without_comparison_inputs_reports_the_missing_evidence():
    program = (Path(__file__).parent / "flight" / "px4_max.t").read_text()
    c = certificate.make(kind="verify", function="px4_max", shown={"program": program, "provers": list(ALL)},
                         reference_python="def px4_max(a,b): return max(a,b)", tests=["assert px4_max(2,3) == 3"],
                         versions={})
    report = certificate.check(c, prover=prover(lambda task: ALL))
    assert report["verdict"] == certificate.UNDECIDED and results(report)["original"] == certificate.SKIPPED


def test_a_prover_this_machine_lacks_is_named_and_never_counted():
    report = certificate.check(proved(), prover=prover(lambda t: ONLY_DAFNY))
    assert report["verdict"] == certificate.REPRODUCED and report["proved here"] == ["dafny"]
    proof = next(s for s in report["steps"] if s["what"] == "proof")
    assert "proved by dafny" in proof["detail"] and "not installed here: framac, fstar, lean, rocq, spark, verus" in proof["detail"]
    assert certificate.render(report).startswith("REPRODUCED: proved here by 1 prover (dafny)")


def test_no_prover_finishing_here_is_undecided_not_reproduced_and_not_failed():
    cells = {k: ("timeout / refuted" if k == "dafny" else certificate.ABSENT) for k in spec_check.KERNELS}
    report = certificate.check(proved(), prover=prover(lambda t: cells))
    assert report["verdict"] == certificate.UNDECIDED and results(report)["proof"] == "not checked here"
    assert "not finished here: dafny (timeout / refuted)" in next(s for s in report["steps"] if s["what"] == "proof")["detail"]
    assert certificate.render(report).startswith("UNDECIDED HERE")


def test_a_prover_that_refutes_the_program_fails_the_certificate():
    report = certificate.check(proved(), prover=prover(lambda t: dict(ALL, verus="refuted / refuted")))
    assert report["verdict"] == certificate.FAILED
    assert certificate.render(report).startswith("FAILED: the provers on this machine: refuted by verus")


def test_a_program_altered_after_the_digest_was_taken_fails_before_anything_runs():
    c = proved()
    c["predicate"]["program"] = c["predicate"]["program"].replace("r := r + a[i];", "r := r + a[i] + 1;")
    called = []
    report = certificate.check(c, prover=lambda tasks, jobs: called.append(tasks) or {})
    assert report["verdict"] == certificate.FAILED and results(report) == {"digests": "FAILED"} and not called
    assert "program.t is not the text its digest was taken of" in certificate.render(report)


def test_a_resealed_wrong_program_fails_its_recorded_test_and_no_prover_is_asked():
    c = proved()
    forged = resealed(c, program=c["predicate"]["program"].replace("r := r + a[i];", "r := r + a[i] + 1;"))
    called = []
    report = certificate.check(forged, prover=lambda tasks, jobs: called.append(tasks) or {})
    assert report["verdict"] == certificate.FAILED and results(report)["tests"] == "FAILED" and not called
    assert "the program fails `assert total([1, 2, 3]) == 6`" in certificate.render(report)


def test_a_resealed_wrong_program_with_no_tests_is_caught_breaking_its_own_specification():
    c = proved(tests=[])
    forged = resealed(c, program=c["predicate"]["program"].replace("r := r + a[i];", "r := r + a[i] + 1;"))
    called = []
    report = certificate.check(forged, prover=lambda tasks, jobs: called.append(tasks) or {})
    assert report["verdict"] == certificate.FAILED and not called
    bad = next(s for s in report["steps"] if s["what"] == "counterexample")
    assert bad["result"] == "FAILED" and "the program breaks its own specification at a = " in bad["detail"]


def test_a_specification_listed_for_the_reader_that_is_not_the_programs_fails():
    forged = resealed(proved(), specification=["ensures r >= 0"])
    report = certificate.check(forged, prover=prover(lambda t: ALL))
    assert report["verdict"] == certificate.FAILED and results(report)["specification"] == "FAILED"


def test_a_claim_about_the_specification_that_does_not_measure_again_fails():
    c = proved()
    assert c["predicate"]["measured"]["completeness"] == 1.0
    weak = SPEC.replace("  ensures r == sum_to(a, len(a))\n", "  ensures r == sum_to(a, len(a)) or r >= 0\n")
    spec = prove.read_spec(weak)
    r = prove.prove(spec, None, prover=prover(lambda t: ALL))
    honest = certificate.from_proof(r, versions=VERSIONS)
    said = honest["predicate"]["measured"]["completeness"]
    assert said < 1.0
    assert certificate.check(honest, prover=prover(lambda t: ALL))["verdict"] == certificate.REPRODUCED
    forged = resealed(honest, measured=dict(honest["predicate"]["measured"], completeness=1.0))
    report = certificate.check(forged, prover=prover(lambda t: ALL))
    assert report["verdict"] == certificate.FAILED and results(report)["measured"] == "FAILED"
    assert "the certificate says 1.0" in certificate.render(report)


def test_with_a_specification_file_the_program_must_keep_it_unchanged():
    c = proved()
    same = prove.read_spec(SPEC)
    assert results(certificate.check(c, prover=prover(lambda t: ALL), spec=same))["specification kept"] == "ok"
    other = prove.read_spec(SPEC.replace("ensures r == sum_to(a, len(a))", "ensures r == sum_to(a, len(a)) + 1"))
    report = certificate.check(c, prover=prover(lambda t: ALL), spec=other)
    assert report["verdict"] == certificate.FAILED and results(report)["specification kept"] == "FAILED"


def test_a_file_that_is_not_a_certificate_fails_plainly(tmp_path, capsys):
    assert certificate.check({"_type": "something else"})["verdict"] == certificate.FAILED
    assert certificate.check(resealed(proved(), version=99))["verdict"] == certificate.FAILED
    path = tmp_path / "c.json"
    path.write_text("not json", encoding="utf-8")
    assert certificate.main(["check", str(path)]) == 1
    assert capsys.readouterr().out.startswith("FAILED: ")


@sandbox
def test_the_python_handed_back_is_run_beside_the_proved_program_again():
    c = proved()
    p = c["predicate"]["python"]
    assert p["function"] == "total" and "def total" in p["source"]
    assert results(certificate.check(c, prover=prover(lambda t: ALL)))["python"] == "ok"
    forged = resealed(c, python=dict(p, source=p["source"].replace("def total", "def total_was") + "\ndef total(a):\n    return 0\n"))
    report = certificate.check(forged, prover=prover(lambda t: ALL))
    assert report["verdict"] == certificate.FAILED and results(report)["python"] == "FAILED"
    assert "the Python does not answer as the proved program does" in certificate.render(report)


ENTRY_TESTS = ["assert double(3) == 6", "assert double(0) == 0"]
RIGHT = "```t\nt 1\ntask double(n: int) returns (r: int)\n  ensures r == 2 * n\n{\n  r := 2 * n;\n}\n```"
PYTHON = "```python\ndef double(n):\n    return 2 * n\n```"


def asked():
    entry = answer.entry_of("Double a number.", ENTRY_TESTS)
    r = answer.answer(entry, lambda *a: [(RIGHT, True, 0)], lambda *a: [(PYTHON, True, 0)], answers=1, prover=prover(lambda t: ALL))
    assert r["shown"], r
    return certificate.from_answer(r, versions=VERSIONS)


@sandbox
def test_a_questions_certificate_carries_the_independent_python_and_the_check_holds_the_specification_against_it_again():
    c = asked()
    p = c["predicate"]
    assert p["kind"] == "ask" and p["question"] == "Double a number." and p["tests"] == ENTRY_TESTS
    assert "def double" in p["reference python"] and {s["name"] for s in c["subject"]} == {"program.t", "function.py", "reference.py"}
    report = certificate.check(c, prover=prover(lambda t: ALL))
    assert report["verdict"] == certificate.REPRODUCED, report
    measured = next(s for s in report["steps"] if s["what"] == "measured")
    assert measured["result"] == "ok" and "holds at the recorded Python's answer on" in measured["detail"]


@sandbox
def test_a_questions_certificate_whose_recorded_python_disagrees_with_the_specification_fails():
    c = asked()
    forged = resealed(c, **{"reference python": "def double(n):\n    return 2 * n + (1 if n > 5 else 0)\n"})
    report = certificate.check(forged, prover=prover(lambda t: ALL))
    assert report["verdict"] == certificate.FAILED and results(report)["measured"] == "FAILED"
    assert "not supported by the recorded Python" in certificate.render(report)


def test_prove_writes_the_certificate_and_check_reads_it_back(tmp_path, monkeypatch, capsys):
    spec, out = tmp_path / "total.t", tmp_path / "total.cert.json"
    spec.write_text(SPEC, encoding="utf-8")
    real = prove.prove
    monkeypatch.setattr(prove, "prove", lambda s, student, answers, max_new=1024, jobs=2, tests=None:
                        real(s, student, answers, prover=prover(lambda t: ALL), jobs=jobs, tests=tests))
    assert prove.main(["prove", "--student", "unused:1", "--spec", str(spec), "--certificate", str(out),
                       "--test", TESTS[0]]) == 0
    assert "Certificate written to" in capsys.readouterr().out
    c = json.loads(out.read_text(encoding="utf-8"))
    assert c["predicate"]["tests"] == [TESTS[0]] and c["predicate"]["kind"] == "prove"
    monkeypatch.setattr(certificate.gate, "prove", prover(lambda t: ONLY_DAFNY))
    assert certificate.main(["check", str(out), "--spec", str(spec), "--json", str(tmp_path / "report.json")]) == 0
    assert capsys.readouterr().out.startswith("REPRODUCED: proved here by 1 prover (dafny)")
    assert json.loads((tmp_path / "report.json").read_text())["verdict"] == "reproduced"


dafny = pytest.mark.skipif("dafny" not in {b for b, _, _ in run_par.probe_backends()[1]}, reason="Dafny is not installed here")
LARGEST = """t 1
gate loops
task largest(s: seq) returns (r: int)
  requires len(s) > 0
  ensures forall i in [0, len(s)) . r >= s[i]
  ensures exists i in [0, len(s)) . r == s[i]
{
  r := s[0];
  var i: int := 1;
  while i < len(s)
    invariant 1 <= i and i <= len(s)
    invariant forall j in [0, i) . r >= s[j]
    invariant exists j in [0, i) . r == s[j]
    decreases len(s) - i
  {
    if s[i] > r {
      r := s[i];
    } else {
    }
    i := i + 1;
  }
}
"""


@dafny
def test_with_the_real_provers_a_true_certificate_reproduces_and_one_whose_proof_is_gone_does_not(monkeypatch):
    monkeypatch.setenv("T_MIN_KERNELS", "1")
    only_dafny = functools.partial(answer.prove, kernels="dafny")   # one prover keeps this to seconds; the path is the real one
    r = prove.prove(prove.read_spec(LARGEST), None, prover=only_dafny)
    assert r["shown"] and r["shown"]["provers"] == ["dafny"], r
    c = certificate.from_proof(r)
    assert c["predicate"]["made"]["provers"].get("dafny")
    report = certificate.check(c, prover=only_dafny)
    assert report["verdict"] == certificate.REPRODUCED and report["proved here"] == ["dafny"]
    # the program is still right, so no test and no bounded search can object; without this invariant the proof is gone
    gone = resealed(c, program=c["predicate"]["program"].replace("    invariant forall j in [0, i) . r >= s[j]\n", ""))
    report = certificate.check(gone, prover=only_dafny)
    assert report["verdict"] == certificate.UNDECIDED and report["proved here"] == []


# Three defects the GPT-6 Astra review of 2026-10-13 named, each reproduced here before the fix.

def test_conflicting_subject_digests_fail_before_any_prover_runs():
    c = copy.deepcopy(proved())
    c["subject"].insert(0, {"name": "program.t", "digest": {"sha256": "0" * 64}})
    called = []

    def recording(tasks, jobs):
        called.append(tasks)
        return {t["name"]: ALL for t in tasks}
    report = certificate.check(c, prover=recording)
    assert report["verdict"] == certificate.FAILED and results(report)["digests"] == certificate.BAD
    assert not called


def test_a_malformed_subject_digest_fails_without_crashing():
    c = copy.deepcopy(proved())
    c["subject"][0]["digest"] = "abc"
    report = certificate.check(c, prover=prover(lambda t: ALL))
    assert report["verdict"] == certificate.FAILED and results(report)["digests"] == certificate.BAD


def test_an_undecided_report_does_not_claim_the_specification_is_established():
    report = {"verdict": certificate.UNDECIDED, "proved here": [], "function": "total",
              "specification": ["ensures r == sum_to(a, len(a))"],
              "steps": [{"what": "proof", "result": certificate.SKIPPED, "detail": "no prover here proved it"}]}
    text = certificate.render(report)
    assert text.startswith("UNDECIDED HERE") and "What it establishes:" not in text
    assert "not established here" in text and "ensures r == sum_to(a, len(a))" in text


@sandbox
@pytest.mark.parametrize("marker, digits, depth, warnings", [
    ("9" * 641, 640, 1000, "default"), ("40961", 4300, 180, "default"), ("40961", 4300, 1000, "error")
], ids=["decimal-limit", "recursion-limit", "startup-warnings"])
def test_verify_certificate_replays_the_recorded_count_under_other_python_settings(marker, digits, depth, warnings):
    import os
    import subprocess
    import verify_py

    program = "t 1\ntask pick(n: int) returns (r: int)\n  ensures r == n\n{\n r := n;\n}\n"
    code = f"def pick(n):\n if n == {marker}: return n\n return n"
    if depth < 1000:
        code += "\nspare = " + "(" * 120 + "0" + ",)" * 120
    if warnings == "error":
        code += "\n" + r'unused = "\q"'
    tests = ["assert pick(1) == 1"]
    task = certificate.surface.parse(program)
    entry = answer.entry_of("", tests, typed=True)
    same = verify_py._compared(task, code, "pick", tests, entry)
    assert same["agrees"] and same["inputs"] == 90, same
    cert = certificate.from_verify({"fn": "pick", "tests": tests,
                                    "shown": {"program": program, "provers": list(ALL), "same as yours on": same["inputs"],
                                              "probes": same["probes"], "specification calls": []}},
                                   {"code": code}, versions={})
    script = """
import json, sys, certificate, verify_py
sys.set_int_max_str_digits(int(sys.argv[1]))
sys.setrecursionlimit(int(sys.argv[2]))
def prover(tasks, jobs):
    return {t["name"]: {"dafny": "verified / refuted"} for t in tasks}
statement = json.load(sys.stdin)
p = statement["predicate"]
print(json.dumps(certificate.check(statement, prover=prover)))
"""
    for salt, limit, recursion, warn in [("0", 4300, 1000, "default"), ("77", digits, depth, warnings)]:
        run = subprocess.run([sys.executable, "-c", script, str(limit), str(recursion)], cwd=Path(__file__).parent,
                             env=dict(os.environ, PYTHONHASHSEED=salt, PYTHONWARNINGS=warn), input=json.dumps(cert), text=True,
                             capture_output=True, check=True)
        replay = json.loads(run.stdout)
        original = next(s for s in replay["steps"] if s["what"] == "original")
        assert replay["verdict"] == certificate.REPRODUCED and "90 compared inputs" in original["detail"], original


@sandbox
def test_verify_archives_comparisons_and_replays_without_a_sampler(monkeypatch):
    import verify_py
    program = "t 1\ntask pick(n: int) returns (r: int)\n  ensures r == n\n{\n r := n;\n}\n"
    code = "def pick(n):\n if n == 40961 and globals().get('changed'): return -1\n return n"
    tests = ["assert pick(3) == 3"]
    entry = answer.entry_of("", tests, typed=True)
    task = certificate.surface.parse(program)
    same = verify_py._compared(task, code, "pick", tests, entry)
    assert same["agrees"]
    c = certificate.from_verify({"fn": "pick", "tests": tests,
                                "shown": verify_py._shown(program, task, ALL, len(ALL),
                                                         verify_py.verify_probes.measure(task, entry, code), same, entry)},
                               {"code": code}, versions={})
    p = json.loads(json.dumps(c))["predicate"]
    assert "reference python sampling" not in p
    assert len(p["reference python probes"]) == same["inputs"]

    def no_sampling(*args, **kw):
        pytest.fail("replay drew a new comparison input")
    monkeypatch.setattr(certificate.to_python, "check", no_sampling)
    monkeypatch.setattr(certificate.spec_check, "draw", no_sampling)
    monkeypatch.setattr(certificate.spec_check, "draw_beyond", no_sampling)
    r = certificate.check(c, prover=prover(lambda task: ALL))
    assert r["verdict"] == certificate.REPRODUCED, r["steps"]

    sandbox_run = py_sandbox.run_tests
    def changed_globals(source, assertions, **kw):
        return sandbox_run("changed = True\n" + source, assertions, **kw)
    monkeypatch.setattr(py_sandbox, "run_tests", changed_globals)
    r = certificate.check(c, prover=prover(lambda task: ALL))
    original = next(step for step in r["steps"] if step["what"] == "original")
    assert r["verdict"] == certificate.FAILED and original["detail"] == "assert pick(*[40961]) == 40961"


@sandbox
def test_replay_preserves_large_map_keys_under_a_smaller_decimal_limit():
    import verify_probes
    task = certificate.surface.parse("t 1\ntask pick(m: map<int, int>) returns (r: int)\n"
                                     "  ensures r == 0\n{\n r := 0;\n}\n")
    code = "def pick(m):\n marker = " + "9" * 641 + "\n return 0"
    tests = ["assert pick({}) == 0"]
    compared = verify_probes.check(task, code, "pick", tests, n=4)
    old = sys.get_int_max_str_digits()
    try:
        sys.set_int_max_str_digits(640)
        replay = verify_probes.replay(task, code, "pick", tests, compared["probes"])
        assert replay["agrees"] and replay["inputs"] == compared["inputs"]
        assert sys.get_int_max_str_digits() == 640
    finally:
        sys.set_int_max_str_digits(old)


@sandbox
def test_ordered_probe_record_matches_the_calls_sent_to_the_sandbox(monkeypatch):
    import ast
    import verify_probes
    programs = [
        ("map<int, int>", "r := 0;", "", "def pick(x):\n marker = 40961\n return 0", "{}"),
        ("int", "r := x;", "  requires x >= 0\n", "def pick(x):\n if x < 0: raise ValueError()\n return x", "4"),
        ("array", "x[0] := 7;\n r := x[0];", "  requires len(x) > 0\n  modifies x\n",
         "def pick(x):\n if not x: raise ValueError()\n x[0] = 7\n return 7", None),
    ]
    real = py_sandbox.run_tests
    calls = []

    def run(source, assertions, **kw):
        calls.clear()
        for line in assertions:
            node = ast.parse(line).body[0].test
            if node.func.id == "_t_refuses":
                args = ast.literal_eval(node.args[1].value)
            elif node.args[0].func.id == "_t_call_heap":
                args = ast.literal_eval(node.args[0].args[1])
            else:
                items = node.args[0].args
                args = (ast.literal_eval(items[0].value) if items and isinstance(items[0], ast.Starred)
                        else [ast.literal_eval(x) for x in items])
            calls.append(verify_probes.pack(args))
        return real(source, assertions, **kw)

    monkeypatch.setattr(py_sandbox, "run_tests", run)
    for ty, body, clauses, code, example in programs:
        task = certificate.surface.parse(f"t 1\ntask pick(x: {ty}) returns (r: int)\n{clauses}  ensures true\n{{\n {body}\n}}\n")
        want = 4 if ty == "int" else 7 if ty == "array" else 0
        tests = [f"assert pick({example}) == {want}"] if example is not None else []
        r = verify_probes.check(task, code, "pick", tests, n=15, outside=4)
        assert r["agrees"], r
        archive = json.loads(json.dumps(r["probes"]))
        assert calls == [row["args"] for row in archive]
        assert verify_probes.replay(task, code, "pick", tests, archive)["agrees"]
        assert calls == [row["args"] for row in archive]


@sandbox
def test_boolean_examples_record_exact_answers_for_both_assertion_forms():
    import verify_probes
    task = certificate.surface.parse("t 1\ntask pick(x: int) returns (r: bool)\n"
                                     "  ensures true\n{\n r := x > 0;\n}\n")
    code = "def pick(x): return x > 0"
    tests = ["assert pick(40961)", "assert not pick(-40961)"]
    r = verify_probes.check(task, code, "pick", tests)
    assert r["agrees"] and verify_probes.replay(task, code, "pick", tests, r["probes"])["agrees"]
    assert [(row["args"], row["answer"]) for row in r["probes"] if "example" in row] == [
        ([40961], True), ([-40961], False)]
    wrong = "def pick(x): return 1 if x == 40961 else x > 0"
    assert not verify_probes.check(task, wrong, "pick", tests, seed=False)["agrees"]


def test_probe_values_round_trip_through_a_certificate_file(tmp_path):
    import verify_probes
    values = [None, True, 42, -(1 << 16000), -0.0, 0.125, "é", "\U00010000", "\ud800", "\udfff",
              "\ud800\udc00", b"\xff".decode("utf-8", "surrogateescape"), "\\ud800", "nul\0line\n",
              [1, ("x",)], ({-1, -2},), frozenset({3, 4}), {("\ud800",): [{False: "\ud800\udc00"}]}]
    archive = [verify_probes.pack(v) for v in values]
    path = tmp_path / "probes.json"
    certificate.write(path, {"probes": archive, "note": "\udfff"})
    loaded = json.loads(path.read_text(encoding="utf-8"))
    assert loaded["note"] == "\udfff"
    assert len(loaded["probes"]) == len(values)
    for value, row in zip(values, loaded["probes"]):
        assert certificate.to_python._t_same(verify_probes.unpack(row), value)
    assert [verify_probes.unpack(row) for row in json.loads(json.dumps(archive))] == values


def test_probe_json_distinguishes_a_surrogate_pair_from_one_unicode_character():
    import verify_probes
    value = {"\ud800\udc00": "two code points", "\U00010000": "one code point"}
    received = verify_probes.unpack(json.loads(json.dumps(verify_probes.pack(value))))
    assert received == value


@sandbox
def test_example_answer_in_the_archive_must_match_the_strict_assertion():
    import verify_probes
    task = certificate.surface.parse("t 1\ntask pick(x: seq) returns (r: seq)\n  ensures r == [0]\n{\n r := [0];\n}\n")
    tests = ["assert pick([0]) == [0]", "assert pick((0,)) == (0,)"]
    code = "def pick(x): return (0,) if isinstance(x, tuple) else [0]"
    r = verify_probes.check(task, code, "pick", tests)
    assert r["agrees"]
    changed = "def pick(x): return [0]"
    replay = verify_probes.replay(task, changed, "pick", tests, r["probes"])
    assert not replay["agrees"] and replay["first"] == tests[1]
    row = next(p for p in r["probes"] if p.get("example") == 1)
    row["answer"] = [0]
    with pytest.raises(ValueError, match="recorded example"):
        verify_probes.replay(task, changed, "pick", tests, r["probes"])


def test_seeded_assertion_replays_the_recorded_set_literal(monkeypatch):
    import verify_probes
    task = certificate.surface.parse("t 1\ntask pick(s: set) returns (r: int)\n  ensures r == 0\n{\n r := 0;\n}\n")
    code = "def pick(s): return 0"
    calls = []
    def capture(source, assertions, **kw):
        calls.append(assertions)
        return {"status": "ran", "all_pass": True}
    monkeypatch.setattr(py_sandbox, "run_tests", capture)
    monkeypatch.setattr(verify_probes.python_seeds, "_comparison_inputs",
                        lambda *a: iter([{"s": frozenset([-1, -2, 0, 1, 2])}]))
    report = verify_probes.check(task, code, "pick", n=1)
    assert report["agrees"] and report["seeding"]["added"] == 1
    record = json.loads(json.dumps(report["probes"]))
    assert verify_probes.replay(task, code, "pick", [], record)["agrees"]
    assert calls[0] == calls[1]


@sandbox
def test_an_explicit_example_requires_a_passing_t_test_at_issue_and_replay():
    import verify_probes
    text = "t 1\ntask pick(x: int) returns (r: int)\n  ensures true\n{\n r := 7;\n}\n"
    right = certificate.surface.parse(text)
    wrong = certificate.surface.parse(text.replace(":= 7", ":= 6"))
    code, tests = "def pick(x): return 7", ["assert pick(3) == 7"]
    issued = verify_probes.check(right, code, "pick", tests, n=0, seed=False)
    assert issued["agrees"]
    assert not verify_probes.check(wrong, code, "pick", tests, n=0, seed=False)["agrees"]
    with pytest.raises(ValueError, match="pick"):
        verify_probes.replay(wrong, code, "pick", tests, issued["probes"])


@pytest.mark.parametrize("value", ["\ud800", "\ud800\udc00"], ids=["surrogate", "two-code-points"])
def test_certificate_text_digest_round_trips_non_utf8_source(tmp_path, value):
    expected = [ord(c) for c in value]
    program = f't 1\ntask pick(n: int) returns (r: seq)\n  ensures r == {expected}\n{{\n r := "{value}";\n}}\n'
    c = certificate.make(kind="prove", function="pick", shown={"program": program}, versions={})
    path = tmp_path / "certificate.json"
    certificate.write(path, c)
    loaded = json.loads(path.read_text(encoding="utf-8"))
    assert loaded == c
    assert loaded["subject"][0]["digest"]["sha256"] == certificate.digest(program)
    report = certificate.check(loaded, prover=prover(lambda t: ALL))
    assert results(report)["digests"] == certificate.OK and report["verdict"] == certificate.REPRODUCED


@sandbox
@pytest.mark.parametrize("line", ["assert box.pick(3) == True", "assert box.pick(3)"])
def test_explicit_examples_keep_the_callee_written_in_the_assertion(line):
    import verify_probes
    task = certificate.surface.parse("t 1\ntask pick(n: int) returns (r: bool)\n  ensures r\n{\n r := true;\n}\n")
    source = "def pick(n): return True\nclass Box:\n def pick(self, n): return True\nbox = Box()"
    report = verify_probes.check(task, source, "pick", [line], n=1, seed=False)
    assert report["agrees"], report
    changed = source.replace("pick(self, n): return True", "pick(self, n): return 1")
    assert not verify_probes.replay(task, changed, "pick", [line], report["probes"])["agrees"]
