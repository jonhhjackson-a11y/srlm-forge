"""Record and replay the Python calls made beside a t program."""
import ast
from fractions import Fraction
import json
import math
import subprocess
import sys

import answer
import interp
import py_sandbox
import python_seeds
import spec_experiment
import to_python
import typed_values


def pack(value):
    """Preserve each interpreter and Python value, including the types of nested fields."""
    try:
        return _pack(value)
    except RecursionError as error:
        raise python_seeds.Unrecordable("the probe archive cannot represent this recursive value") from error


def _pack(value):
    if value is typed_values.NO_VALUE:
        return {"no value": True}
    if type(value) is int and value.bit_length() > 2000:
        return {"int": hex(value)}
    if type(value) is str:
        try:
            value.encode("utf-8")
        except UnicodeEncodeError:
            # JSON readers join adjacent surrogate escapes. Code points preserve the Python string exactly.
            return {"str": list(map(ord, value))}
        return value
    if value is None or type(value) in (bool, int):
        return value
    if type(value) is float and math.isfinite(value):
        return {"float": value.hex()}
    if type(value) is dict:
        return {"dict": [[_pack(k), _pack(v)] for k, v in value.items()]}
    if type(value) is list:
        return [_pack(v) for v in value]
    if type(value) in (tuple, set, frozenset):
        return {type(value).__name__: [_pack(v) for v in value]}
    if type(value) is Fraction:
        return {"real": [_pack(value.numerator), _pack(value.denominator)]}
    if type(value) is interp.Pair:
        return {"pair": [_pack(value.a), _pack(value.b)]}
    if type(value) is interp.Tup:
        return {"product": [_pack(v) for v in value.items]}
    if type(value) is interp.MapV:
        return {"t-map": [[_pack(k), _pack(v)] for k, v in value.items]}
    if type(value) is interp.Ctor:
        return {"constructor": [value.dtype, value.ctor, [_pack(v) for v in value.args]]}
    raise python_seeds.Unrecordable(f"the probe archive cannot represent {type(value).__name__}")


def unpack(value):
    if value is None or type(value) in (bool, int, str):
        return value
    if isinstance(value, list):
        return [unpack(v) for v in value]
    if not isinstance(value, dict) or len(value) != 1:
        raise ValueError("invalid typed probe value")
    (tag, items), = value.items()
    if tag == "no value" and items is True:
        return typed_values.NO_VALUE
    if tag == "str" and isinstance(items, list):
        return "".join(map(chr, items))
    if tag == "int" and isinstance(items, str):
        return int(items, 16)
    if tag == "float" and isinstance(items, str):
        return float.fromhex(items)
    if tag == "real":
        return Fraction(*map(unpack, items))
    if tag == "pair":
        return interp.Pair(*map(unpack, items))
    if tag == "product":
        return interp.Tup(tuple(map(unpack, items)))
    if tag == "t-map":
        return interp.MapV(tuple((unpack(k), unpack(v)) for k, v in items))
    if tag == "constructor":
        dtype, ctor, args = items
        return interp.Ctor(dtype, ctor, tuple(map(unpack, args)))
    if tag == "dict" and isinstance(items, list):
        return {unpack(k): unpack(v) for k, v in items}
    if tag in ("tuple", "set", "frozenset") and isinstance(items, list):
        return {"tuple": tuple, "set": set, "frozenset": frozenset}[tag](unpack(v) for v in items)
    raise ValueError("invalid typed probe tag")


def value_key(value):
    """Keep the type at every depth and ignore the order of sets and maps."""
    kind = type(value)
    if kind is float:
        return kind, value.hex()
    if kind is interp.Pair:
        return kind, value_key(value.a), value_key(value.b)
    if kind is interp.Tup:
        return kind, value_key(value.items)
    if kind is interp.Ctor:
        return kind, value.dtype, value.ctor, value_key(value.args)
    if isinstance(value, (dict, interp.MapV)):
        items = value.items if kind is interp.MapV else value.items()
        return kind, frozenset((value_key(k), value_key(v)) for k, v in items)
    if isinstance(value, (set, frozenset)):
        return kind, frozenset(map(value_key, value))
    if isinstance(value, (tuple, list)):
        return kind, tuple(map(value_key, value))
    return kind, value


def _in_recorded_order(packed, written):
    """Order the projected arguments as the sandbox received them, including nested sets and dicts."""
    if packed == written:
        return packed
    if isinstance(packed, list):
        return [_in_recorded_order(v, w) for v, w in zip(packed, written)]
    (tag, items), = packed.items()
    order = written[tag]
    if tag in ("dict", "set", "frozenset"):
        def key(item):
            return value_key(unpack(item[0] if tag == "dict" else item))
        by_key = {key(item): item for item in items}
        items = [by_key[key(item)] for item in order]
    return {tag: _in_recorded_order(items, order)}


def literal(packed):
    """Render the archived order directly so set construction cannot reorder the assertion."""
    if isinstance(packed, list):
        return "[" + ", ".join(map(literal, packed)) + "]"
    if not isinstance(packed, dict):
        return repr(packed)
    (tag, items), = packed.items()
    if tag == "dict":
        return "{" + ", ".join(literal(k) + ": " + literal(v) for k, v in items) + "}"
    if tag in ("tuple", "set", "frozenset"):
        parts = ", ".join(map(literal, items))
        if tag == "tuple":
            return "(" + parts + ("," if len(items) == 1 else "") + ")"
        if tag == "frozenset":
            return "frozenset([" + parts + "])"
        return "{" + parts + "}" if items else "set()"
    if tag == "real":
        return f"__import__('fractions').Fraction({literal(items[0])}, {literal(items[1])})"
    value = unpack(packed)
    if tag not in ("float", "int", "str"):
        raise python_seeds.Unrecordable(f"the Python call cannot represent {type(value).__name__}")
    return hex(value) if tag == "int" else repr(value)


def _example(line, raw):
    """Keep the literal arguments and answer that the verify entry point reads."""
    args, answer = raw["args"], raw["expected"]
    test = ast.parse(line.strip()).body[0].test
    row = {"args": pack(args), "answer": pack(answer)}
    if not isinstance(test, ast.Compare):
        # A bare assertion expects a boolean and can call a method on the supplied object.
        call = test.operand if isinstance(test, ast.UnaryOp) else test
        line = f"assert _t_same({ast.unparse(call)}, {answer!r})"
    return row, line


class Comparison:
    def __init__(self, task, fn, tests):
        if not isinstance(fn, str) or not fn.isidentifier():
            raise ValueError("invalid Python function name")
        self.task, self.fn = task, fn
        self.names = [(p["name"], p["type"]) for p in task["params"]]
        self.ins, self.out = to_python._boundary_kinds(task, tests)
        self.mods = [i for i, (name, _) in enumerate(self.names) if name in interp.heap_mods(task)]
        self.dts = typed_values.datatypes_of(task)

        self.points = answer.entry_of("", tests, typed=True)["points"] if tests else []
        if any(p["fn"] != fn for p in self.points):
            raise ValueError("invalid example for " + fn)
        self.examples = [_example(line, p["raw"]) for line, p in zip(tests, self.points)]

    def check_example(self, index, env):
        verdict = spec_experiment.evaluate_point(self.task, self.points[index], env=env)["verdict"]
        if verdict != "pass":
            raise ValueError(f"the t test {self.examples[index][1]} reports {verdict}")

    def example_input(self, index):
        env, refusal = spec_experiment.bind_point(self.task, self.points[index])
        if refusal:
            raise ValueError(f"the t test {self.examples[index][1]} reports {refusal['verdict']}")
        return self.input(env)

    def result(self, env, maximum=None, remaining=None):
        heap = {}
        got, refusal = to_python._interp_result(self.task, env, heap)
        args = [to_python._t_value_to_py(env[name], kind) for (name, _), kind in zip(self.names, self.ins)]
        if refusal:
            return args, {"refuses": True}
        if got is None:
            raise ValueError("no result")
        if remaining is not None:
            python_seeds._seed_value_budget([got, *heap.values()], maximum, remaining)
        checked = typed_values.runtime_value(got, self.task["returns"][0]["type"], self.dts)
        outcome = {"answer": pack(to_python._t_value_to_py(checked, self.out))}
        if self.mods:
            outcome["heap"] = pack([to_python._t_value_to_py(heap[self.names[i][0]], "array") for i in self.mods])
        return args, outcome

    def assertion(self, row):
        if "example" in row:
            line = self.examples[row["example"]][1]
            return to_python._strict_example(line), line
        args = literal(row["args"])
        if row.get("refuses"):
            line = f"assert _t_refuses({self.fn}, *{args})"
            return line, line
        call = f"{self.fn}(*{args})"
        expected = row["answer"]
        if "heap" in row:
            call = f"_t_call_heap({self.fn}, {args}, {self.mods})"
            expected = {"tuple": [expected, row["heap"]]}
        want = literal(expected)
        return f"assert _t_same({call}, {want})", f"assert {call} == {want}"

    def input(self, env):
        return pack([env[name] for name, _ in self.names])

    def environment(self, row):
        if "t args" not in row:
            raise ValueError("the original t input was not recorded")
        original = unpack(row["t args"])
        if not isinstance(original, list) or len(original) != len(self.names):
            raise ValueError("wrong t probe arity")
        return {name: value for (name, _), value in zip(self.names, original)}

    def probe(self, env, maximum=None, remaining=None):
        if remaining is not None:
            remaining = python_seeds._seed_value_budget(env.values(), maximum, remaining)
        original = self.input(env)
        args, outcome = self.result(env, maximum, remaining)
        return {"t args": original, "args": pack(args), **outcome}

    def ordinary(self, tests, n, outside):
        """Use the engine's domain, conversion and typed example variants in their comparison order."""
        rows, refusals = [], []
        def add(env):
            try:
                row = self.probe(env)
            except python_seeds.Unrecordable:
                raise
            except (interp.Budget, interp.Undef, RecursionError, ZeroDivisionError, OverflowError, TypeError, ValueError, typed_values.Unreadable):
                return
            if "refuses" in row:
                if len(refusals) < outside:
                    refusals.append(row)
            else:
                rows.append(row)
        for env in interp.domain(self.task, self.names, interp.MAX_POINTS):
            if len(rows) >= n:
                break
            add(env)
        if any(k.startswith("form:") for k in self.ins):
            for env in to_python._example_inputs(self.task, tests, self.ins):
                add(env)
        return rows, refusals


def check(task, src, fn, tests=None, n=200, per_test=3, outside=0, *, seed=True):
    tests = [t.strip() for t in tests or [] if t.strip()]
    try:
        comp = Comparison(task, fn, tests)
        return _compare(comp, src, tests, n, per_test, outside, seed)
    except to_python.Uncarried as why:
        return {"agrees": False, "abstained": True, "inputs": 0, "why": f"the comparison with your function cannot carry {why}"}
    except (ValueError, RecursionError) as why:
        return {"agrees": False, "abstained": True, "inputs": 0, "why": str(why)}


def _compare(comp, src, tests, n, per_test, outside, seed):
    ordinary, refusals = comp.ordinary(tests, n, outside)
    examples = [{**row, "example": i, "t args": comp.example_input(i)} for i, (row, _) in enumerate(comp.examples)]

    def key(row, args):
        # Two constructors can have different t answers at the same Python argument.
        return value_key(unpack(row["t args"])), value_key(args)

    existing, tried_integers = set(), set()
    for row in ordinary + examples + refusals:
        args = unpack(row["args"])
        existing.add(key(row, args))
        tried_integers.update(python_seeds._input_integers(args))

    def make_probe(env, maximum, remaining):
        row = comp.probe(env, maximum, remaining)
        if "refuses" in row:
            raise ValueError("outside requires")
        assertion, _ = comp.assertion(row)
        if len(assertion) > remaining:
            raise ValueError("seed assertion size")
        args = unpack(row["args"])
        return key(row, args), row, len(assertion), args

    extra, seeding = (python_seeds.additions(comp.task, src, comp.fn, comp.names, existing, tried_integers, n, make_probe)
                      if seed else ([], {}))
    report = {"agrees": False, "inputs": 0, "refused": 0}
    if seed:
        report["seeding"] = seeding
    if seeding.get("unrecordable"):
        return {**report, "abstained": True, "why": seeding["unrecordable"]}
    if not ordinary and not extra and any(k.startswith("form:") for k in [*comp.ins, comp.out]):
        _unrun(seeding, "no generated input")
        return {**report, "abstained": True,
                "why": "no input of the program's domain could be written as the values your function takes"}
    if not (ordinary or examples or extra):
        _unrun(seeding, "no input")
        return {**report, "why": "no input to check on"}

    rows = ordinary + examples + extra + refusals
    # The sandbox and the certificate consume the same ordered comparisons.
    lines = [comp.assertion(row) for row in rows]
    result = py_sandbox.run_tests(src + to_python._REFUSES, [strict for strict, _ in lines], per_test=per_test)
    if result.get("status") == "ran":
        report.update(inputs=len(rows) - len(refusals), refused=len(refusals))
        if result.get("all_pass"):
            try:
                for i, row in enumerate(examples):
                    comp.check_example(i, comp.environment(row))
            except ValueError as why:
                return {**report, "abstained": isinstance(why, python_seeds.Unrecordable), "why": str(why)}
            return {**report, "agrees": True, "probes": rows}
        for (_, shown), verdict in zip(lines, result.get("verdicts") or []):
            if verdict != "pass":
                report["first"] = shown
                break
    else:
        _unrun(seeding, "sandbox " + result.get("status", "unavailable"))
    return {**report, "why": json.dumps(result)[:300]}


def _unrun(seeding, reason):
    if seeding.get("probed literals"):
        seeding["skipped literals"][reason] = seeding["probed literals"]
        seeding["probed literals"] = 0


def ordinary(task, src, fn, tests):
    return check(task, src, fn, tests, outside=50, seed=False)


def _replay_checks(task, fn, tests, probes):
    """Evaluate the recorded inputs in t and prepare the corresponding Python assertions."""
    if not isinstance(probes, list) or not probes:
        raise ValueError("the certificate has no recorded probes")
    comp = Comparison(task, fn, tests)
    if [r["example"] for r in probes if "example" in r] != list(range(len(comp.examples))):
        raise ValueError("the recorded examples differ from the supplied assertions")
    checks, shown = [], []
    inputs = 0
    for row in probes:
        args = row["args"]
        env = comp.environment(row)
        archived = {k: unpack(v) for k, v in row.items() if k not in ("example", "t args")}
        if "example" in row:
            index = row["example"]
            if type(index) is not int or not 0 <= index < len(tests):
                raise ValueError("invalid example index")
            # The t test reads values at their declared types. The Python assertion keeps its own literal shapes.
            point, _ = comp.examples[index]
            comp.check_example(index, env)
            if value_key(archived) != value_key({k: unpack(v) for k, v in point.items()}):
                raise ValueError(f"recorded example differs at {fn}(*{literal(args)})")
            inputs += 1
        else:
            rebuilt, outcome = comp.result(env)
            if value_key(rebuilt) != value_key(archived.pop("args")):
                raise ValueError(f"{fn}(*{literal(args)}) differs from the recorded Python arguments")
            if value_key(archived) != value_key({k: unpack(v) for k, v in outcome.items()}):
                raise ValueError(f"{fn}(*{literal(args)}) differs from the recorded t result")
            row = {**row, "args": _in_recorded_order(pack(rebuilt), args)}
            inputs += "refuses" not in outcome
        strict, witness = comp.assertion(row)
        checks.append(strict)
        shown.append(witness)
    return checks, shown, inputs


def replay(task, src, fn, tests, probes):
    """Check both implementations on the recorded calls. The Python runs once, in its sandbox."""
    try:
        checks, shown, inputs = _replay_checks(task, fn, tests, probes)
    except (ValueError, typed_values.Unreadable) as why:
        cause = why.__context__ if isinstance(why, typed_values.Unreadable) else why
        if "integer string conversion" not in str(cause) or not (0 < sys.get_int_max_str_digits() < sys.int_info.default_max_str_digits):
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
        self.unrecordable = None

    def encode(self, value):
        try:
            return pack(value)
        except python_seeds.Unrecordable as why:
            # The specification check can recover from a failed draw, but its archive still needs that value.
            self.unrecordable = str(why)
            raise

    def drawer(self, draw):
        def one(*args, **kw):
            if self.recorded is None:
                value = draw(*args, **kw)
            else:
                value = unpack(self.recorded[len(self.calls)]["draw"][len(self.pending)])
            self.pending.append(self.encode(value))
            return value
        return one

    def oracle(self, call):
        def one(*args):
            row = {"draw": self.pending}
            self.pending = []
            try:
                reply = call(*args)
            except Exception as why:
                row["raises"] = pack(type(why).__name__ + ": " + str(why))
                raise
            else:
                if reply is typed_values.NO_VALUE:
                    row["unrepresentable"] = True
                else:
                    row["answer"] = self.encode(reply)
                return reply
            finally:
                self._record(row, args)
        return one

    def _record(self, row, args=None):
        if self.recorded is not None and self.difference is None:
            expected = self.recorded[len(self.calls)]
            if row.keys() != expected.keys() or any(not to_python._t_same(unpack(row[k]), unpack(expected[k])) for k in row):
                self.difference = (f"the recorded Python reply differs at {literal(pack(args))}" if args is not None
                                   else "the final specification draw differs")
        self.calls.append(row)

    def finish(self):
        # A trailing draw can fail its declared input type before the Python runs.
        if self.pending:
            self._record({"draw": self.pending})
            self.pending = []


def measure(task, entry, code, recorded=None):
    import spec_gate
    evidence = SpecificationCalls(recorded)
    result = spec_gate.judge(task, entry, code, evidence=evidence)
    evidence.finish()
    if evidence.unrecordable:
        return {**result, "passes": False, "why": evidence.unrecordable}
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
