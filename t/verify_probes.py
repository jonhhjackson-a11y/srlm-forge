"""Record and replay the Python calls made beside a t program."""
import ast
import json
import math
import subprocess
import sys

import interp
import mbpp_dfy
import py_sandbox
import python_seeds
import to_python
import typed_values


def pack(value):
    """JSON preserves small scalars and lists. Tags preserve every other Python literal type."""
    if type(value) is int and value.bit_length() > 2000:
        return {"int": hex(value)}
    if value is None or type(value) in (bool, int, str):
        return value
    if isinstance(value, float) and math.isfinite(value):
        return {"float": value.hex()}
    if isinstance(value, dict):
        return {"dict": [[pack(k), pack(v)] for k, v in value.items()]}
    if isinstance(value, list):
        return [pack(v) for v in value]
    if isinstance(value, (tuple, set, frozenset)):
        return {type(value).__name__: [pack(v) for v in value]}
    raise ValueError("value has no Python literal")


def unpack(value):
    if value is None or type(value) in (bool, int, str):
        return value
    if isinstance(value, list):
        return [unpack(v) for v in value]
    if not isinstance(value, dict) or len(value) != 1:
        raise ValueError("invalid typed probe value")
    (tag, items), = value.items()
    if tag == "int" and isinstance(items, str):
        return int(items, 16)
    if tag == "float" and isinstance(items, str):
        return float.fromhex(items)
    if tag == "dict" and isinstance(items, list):
        return {unpack(k): unpack(v) for k, v in items}
    if tag in ("tuple", "set", "frozenset") and isinstance(items, list):
        return {"tuple": tuple, "set": set, "frozenset": frozenset}[tag](unpack(v) for v in items)
    raise ValueError("invalid typed probe tag")


def literal(value):
    """Write exact Python literals even when the caller limits decimal conversion."""
    if type(value) is int and value.bit_length() > 2000:
        return hex(value)
    if isinstance(value, dict):
        return "{" + ", ".join(literal(k) + ": " + literal(v) for k, v in value.items()) + "}"
    if isinstance(value, (list, tuple, set, frozenset)):
        parts = ", ".join(map(literal, value))
        if isinstance(value, list):
            return "[" + parts + "]"
        if isinstance(value, tuple):
            return "(" + parts + ("," if len(value) == 1 else "") + ")"
        if isinstance(value, frozenset):
            return "frozenset([" + parts + "])"
        return "{" + parts + "}" if parts else "set()"
    return repr(value)


def example(fn, line):
    """Use the same literal arguments and expected value that the verify entry point reads."""
    point = mbpp_dfy.parse_assertion(line, strings=True, nested_strings=True, tuples=True, nested_ints=True, typed=True)
    if not point["ok"] or point["fn"] != fn:
        raise ValueError("invalid example for " + fn)
    args, answer = point["raw"]["args"], point["raw"]["expected"]
    test = ast.parse(line.strip()).body[0].test
    call = f"{fn}({', '.join(map(literal, args))})"
    if not isinstance(test, ast.Compare):
        # A bare boolean assertion must check the actual boolean answer before the receipt can attest to it.
        line = f"assert _t_same({call}, {answer!r})"
    elif not isinstance(test.left.func, ast.Name):
        line = f"assert {call} == {literal(answer)}"
    return {"args": pack(args), "answer": pack(answer)}, line


class Comparison:
    def __init__(self, task, fn, tests):
        if not isinstance(fn, str) or not fn.isidentifier():
            raise ValueError("invalid Python function name")
        self.task, self.fn = task, fn
        self.names = [(p["name"], p["type"]) for p in task["params"]]
        self.ins, self.out = to_python._boundary_kinds(task, tests)
        self.mods = [i for i, (name, _) in enumerate(self.names) if name in interp.heap_mods(task)]
        self.dts = typed_values.datatypes_of(task)

    def result(self, env, maximum=None, remaining=None):
        if remaining is not None:
            remaining = python_seeds._seed_value_budget(env.values(), maximum, remaining)
        heap = {}
        got, refusal = to_python._interp_result(self.task, env, heap)
        args = [to_python._t_value_to_py(env[name], kind) for (name, _), kind in zip(self.names, self.ins)]
        if refusal:
            return args, {"refuses": True}
        if got is None:
            raise ValueError("no result")
        if remaining is not None:
            python_seeds._seed_value_budget([got, *heap.values()], maximum, remaining)
        outcome = {"answer": pack(to_python._t_value_to_py(got, self.out))}
        if self.mods:
            outcome["heap"] = pack([to_python._t_value_to_py(heap[self.names[i][0]], "array") for i in self.mods])
        return args, outcome

    def assertion(self, args, outcome):
        call = f"{self.fn}(*{literal(args)})"
        if outcome.get("refuses"):
            line = f"assert _t_refuses({self.fn}, *{literal(args)})"
            return line, line
        expected = unpack(outcome["answer"])
        if "heap" in outcome:
            call = f"_t_call_heap({self.fn}, {literal(args)}, {self.mods})"
            expected = (expected, unpack(outcome["heap"]))
        return f"assert _t_same({call}, {literal(expected)})", f"assert {call} == {literal(expected)}"

    def bind(self, args):
        if not isinstance(args, list) or len(args) != len(self.names):
            raise ValueError("wrong probe arity")
        return {name: typed_values.read_at(v, "seq" if ty == "array" else ty, self.dts)
                for (name, ty), v in zip(self.names, args)}

    def ordinary(self, tests, examples, n, outside):
        """Use the engine's domain, conversion and typed example variants in their comparison order."""
        rows, refusals = [], []
        def add(env):
            try:
                args, outcome = self.result(env)
            except (interp.Budget, interp.Undef, RecursionError, ZeroDivisionError, OverflowError, TypeError, ValueError):
                return
            if "refuses" in outcome:
                if len(refusals) < outside:
                    refusals.append({"args": pack(args), **outcome})
            else:
                rows.append({"args": pack(args), **outcome})
        for env in interp.domain(self.task, self.names, interp.MAX_POINTS):
            if len(rows) >= n:
                break
            add(env)
        if any(k.startswith("form:") for k in self.ins):
            for env in to_python._example_inputs(self.task, tests, self.ins):
                add(env)
        rows.extend({**row, "example": i} for i, (row, _) in enumerate(examples))
        return rows, refusals


def check(task, src, fn, tests=None, n=200, per_test=3, outside=0, *, seed=True):
    tests = [t.strip() for t in tests or [] if t.strip()]
    try:
        comp = Comparison(task, fn, tests)
    except to_python.Uncarried:
        return to_python.check(task, src, fn, tests, n, per_test, outside)
    examples = [example(fn, line) for line in tests]
    rows, refusals = comp.ordinary(tests, examples, n, outside)
    existing = {json.dumps(r["args"]) for r in rows + refusals}
    tried_integers = {v for r in rows + refusals for v in python_seeds._input_integers(unpack(r["args"]))}

    def make_probe(env, maximum, remaining):
        args, outcome = comp.result(env, maximum, remaining)
        if "refuses" in outcome:
            raise ValueError("outside requires")
        assertion, shown = comp.assertion(args, outcome)
        if len(assertion) > remaining:
            raise ValueError("seed assertion size")
        row = {"args": pack(args), **outcome}
        return json.dumps(row["args"]), row, assertion, shown, args

    extra, seeding = python_seeds.additions(task, src, fn, comp.names, existing, tried_integers, n, make_probe) if seed else ([], {})
    appended = [assertion for _, assertion, _ in extra]
    report = to_python.check(task, src, fn, [line for _, line in examples] + appended, n, per_test, outside)
    probes = rows + [row for row, _, _ in extra] + refusals
    if seed:
        report["seeding"] = seeding
    if report.get("agrees"):
        if report["inputs"] + report["refused"] != len(probes):
            raise ValueError("engine comparison count differs from the recorded inputs")
        report["probes"] = probes
    elif "first" in report:
        report["first"] = dict(zip(appended, (shown for _, _, shown in extra))).get(report["first"], report["first"])
    else:
        report.update(inputs=0, refused=0)
        if seeding.get("probed literals"):
            try:
                status = json.loads(report.get("why", ""))["status"]
            except (ValueError, KeyError, TypeError):
                status = "unavailable"
            seeding["skipped literals"]["sandbox " + status] = seeding["probed literals"]
            seeding["probed literals"] = 0
    return report


def ordinary(task, src, fn, tests):
    return check(task, src, fn, tests, outside=50, seed=False)


def _replay_checks(task, fn, tests, probes):
    """Evaluate the recorded inputs in t and prepare the corresponding Python assertions."""
    if not isinstance(probes, list) or not probes:
        raise ValueError("the certificate has no recorded probes")
    comp = Comparison(task, fn, tests)
    checks, shown = [], []
    inputs = 0
    for row in probes:
        args = unpack(row["args"])
        _, outcome = comp.result(comp.bind(args))
        if "example" in row:
            index = row["example"]
            if type(index) is not int or not 0 <= index < len(tests):
                raise ValueError("invalid example index")
            point, _ = example(fn, tests[index])
            if not to_python._t_same(unpack(point["args"]), args):
                raise ValueError(f"recorded example differs at {fn}(*{literal(args)})")
            outcome.pop("heap", None)
        recorded = {k: unpack(v) for k, v in row.items() if k not in ("args", "example")}
        if not to_python._t_same(recorded, {k: unpack(v) for k, v in outcome.items()}):
            raise ValueError(f"{fn}(*{literal(args)}) differs from the recorded t result")
        strict, witness = comp.assertion(args, outcome)
        checks.append(strict)
        shown.append(witness)
        inputs += "refuses" not in outcome
    return checks, shown, inputs


def replay(task, src, fn, tests, probes):
    """Check both implementations on the recorded calls. The Python runs once, in its sandbox."""
    try:
        checks, shown, inputs = _replay_checks(task, fn, tests, probes)
    except ValueError as why:
        if "integer string conversion" not in str(why) or not (0 < sys.get_int_max_str_digits() < sys.int_info.default_max_str_digits):
            raise
        # The engine sorts map keys in decimal. Retry only the t calculation with its usual limit.
        cmd = [sys.executable, "-E", "-s", "-B", "-X", f"int_max_str_digits={sys.int_info.default_max_str_digits}", __file__]
        payload = json.dumps(pack([task, fn, tests, probes]))
        child = subprocess.run(cmd, input=payload, text=True, capture_output=True, check=True)
        result = json.loads(child.stdout)
        if "error" in result:
            raise ValueError(result["error"])
        checks, shown, inputs = result["checks"]
    result = py_sandbox.run_tests(src + to_python._REFUSES, checks)
    if result["status"] != "ran":
        return {"agrees": False, "why": result.get("why", result["status"])}
    if not result["all_pass"]:
        at = next(i for i, v in enumerate(result["verdicts"]) if v != "pass")
        return {"agrees": False, "first": shown[at]}
    return {"agrees": True, "inputs": inputs}


class SpecificationCalls:
    """Keep the inputs and replies to the separate specification-strength measurement in order."""
    def __init__(self, recorded=None):
        self.recorded = recorded
        self.calls = []
        self.pending = []
        self.difference = None

    def drawer(self, draw):
        def one(*args, **kw):
            if self.recorded is None:
                value = draw(*args, **kw)
            else:
                value = unpack(self.recorded[len(self.calls)]["draw"][len(self.pending)])
            self.pending.append(pack(value))
            return value
        return one

    def oracle(self, call):
        def one(*args):
            row = {"draw": self.pending}
            self.pending = []
            try:
                reply = call(*args)
            except Exception as why:
                row["raises"] = type(why).__name__ + ": " + str(why)
                raise
            else:
                if reply is typed_values.NO_VALUE:
                    row["unrepresentable"] = True
                else:
                    row["answer"] = pack(reply)
                return reply
            finally:
                if self.recorded is not None and self.difference is None:
                    expected = self.recorded[len(self.calls)]
                    if row.keys() != expected.keys() or any(not to_python._t_same(unpack(row[k]), unpack(expected[k])) for k in row):
                        self.difference = f"the recorded Python reply differs at {literal(args)}"
                self.calls.append(row)
        return one


def measure(task, entry, code, recorded=None):
    import spec_gate
    evidence = SpecificationCalls(recorded)
    result = spec_gate.judge(task, entry, code, evidence=evidence)
    if recorded is None:
        result["specification calls"] = evidence.calls
    elif evidence.difference or len(evidence.calls) != len(recorded):
        result.update(passes=False, why=evidence.difference or "the specification call count differs")
    return result


if __name__ == "__main__":
    try:
        result = {"checks": _replay_checks(*unpack(json.load(sys.stdin)))}
    except Exception as error:
        result = {"error": str(error)}
    json.dump(result, sys.stdout)
