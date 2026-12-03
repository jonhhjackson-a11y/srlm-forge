"""Generate bounded supplemental comparison inputs from the submitted Python source."""
import ast
from collections import Counter
from decimal import Decimal
import dis
import io
import itertools
import sys
import tokenize

import interp
import typed_values


class Unrecordable(ValueError):
    """A probe needs a value the archive cannot preserve."""


def _integer_literal(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        if isinstance(node.operand, ast.Constant) and type(node.operand.value) is int:
            return -node.operand.value if isinstance(node.op, ast.USub) else node.operand.value
    return None


def _comparison_constant(node):
    """Read both literal bounds and integer expressions that Python folds, without running candidate code."""
    literal = _integer_literal(node)
    if literal is not None or isinstance(node, (ast.Name, ast.Constant)):
        return literal
    if any(isinstance(n, (ast.Name, ast.Yield, ast.YieldFrom, ast.Await)) for n in ast.walk(node)):
        return None
    code = compile(ast.Expression(node), "<comparison>", "eval")
    ops = [op for op in dis.get_instructions(code) if op.opname not in ("RESUME", "NOP")]
    if [op.opname for op in ops] in (["LOAD_CONST", "RETURN_VALUE"], ["LOAD_SMALL_INT", "RETURN_VALUE"], ["RETURN_CONST"]):
        return ops[0].argval if type(ops[0].argval) is int else None
    return None


def _seed_tree(src):
    try:
        return src, ast.parse(src)
    except SyntaxError as why:
        if "integer string conversion" not in why.msg:
            raise
    # The sandbox can load decimals up to its default limit even when the parent uses a smaller limit.
    # Hex preserves the exact value and its sign for deduplication without changing either process's settings.
    digits = sys.get_int_max_str_digits()
    tokens = []
    for token in tokenize.generate_tokens(io.StringIO(src).readline):
        if token.type == tokenize.NUMBER:
            numeral = token.string.replace("_", "")
            if digits < len(numeral) <= sys.int_info.default_max_str_digits and numeral.isdecimal():
                token = token._replace(string=hex(int(Decimal(numeral))))
        tokens.append(token)
    src = tokenize.untokenize(tokens)
    return src, ast.parse(src)


def _python_seeds(src, fn):
    """Read the selected body's boundaries first, then the remaining module literals."""
    src, tree = _seed_tree(src)
    reason = None
    params = {}
    scopes = []
    import verify_py
    try:
        selected = verify_py.read_function(src, fn)
    except verify_py.Refused as why:
        reason = str(why)
    else:
        params = {name: i for i, name in enumerate(selected["params"])}
        scopes.append((ast.walk(ast.parse(selected["definition"])), params))
    scopes.append((ast.walk(tree), {}))

    values, preferred, visited = {}, {}, set()
    for nodes, positions in scopes:
        bounds, literals = {}, {}
        for node in nodes:
            if node in visited:
                continue
            visited.add(node)
            if isinstance(node, ast.Compare):
                sides = [node.left, *node.comparators]
                for left, right in zip(sides, sides[1:]):
                    for side, other in ((left, right), (right, left)):
                        value = _comparison_constant(side)
                        if value is not None:
                            bounds[value] = None
                            if isinstance(other, ast.Name) and other.id in positions:
                                preferred.setdefault(positions[other.id], {})[value] = None
            elif (value := _integer_literal(node)) is not None:
                literals[value] = None
                if isinstance(node, ast.UnaryOp):
                    visited.add(node.operand)
        values.update(bounds)
        values.update(literals)
    return values, preferred, reason


def _field_slots(parts, types, build, first, datatypes, active):
    for i, (part, part_type) in enumerate(zip(parts, types)):
        for fill in _integer_slots(part_type, part, first, datatypes, active):
            yield lambda value, i=i, fill=fill: build(parts[:i] + (fill(value),) + parts[i + 1:])


def _integer_slots(ty, base, first, datatypes, active=()):
    """Yield a way to fill each integer leaf while keeping the other parts of this draw."""
    if ty == "int":
        yield lambda value: value
        return
    if ty in ("seq", "array", "set"):
        ty = {"set" if ty == "set" else "seq": "int"}
    if not isinstance(ty, dict):
        return
    (kind, inner), = ty.items()
    if kind in ("seq", "set"):
        parts = tuple(base) or (first(inner),)
        types = (inner,) * len(parts)
        build = tuple if kind == "seq" else frozenset
    elif kind == "map":
        # An empty container still has typed key and value positions for a singleton probe.
        entries = base.items or ((first(inner[0]), first(inner[1])),)
        parts = tuple(v for pair in entries for v in pair)
        types = tuple(inner) * len(entries)
        def build(items):
            return interp.MapV.of(zip(items[::2], items[1::2]))
    elif kind == "pair":
        parts, types = (base.a, base.b), inner
        def build(items):
            return interp.Pair(*items)
    elif kind == "tuple":
        parts, types, build = base.items, inner, interp.Tup
    elif kind == "datatype":
        for ctor in datatypes[inner]["ctors"]:
            name = ctor["name"]
            types = [f["type"] for f in ctor.get("fields") or ()]
            if name == base.ctor:
                parts = base.args
            elif inner not in active:
                # A capped map or sequence can contain only the datatype's first constructor.
                parts = tuple(first(t) for t in types)
            else:
                continue

            def build(items, name=name):
                return interp.Ctor(inner, name, items)

            yield from _field_slots(parts, types, build, first, datatypes, (*active, inner))
        return
    else:
        return
    yield from _field_slots(parts, types, build, first, datatypes, active)


def _comparison_inputs(task, names, boundaries, preferred):
    """The mixed draws in their own bounded order, including any overlap with the ordinary domain."""
    ordinary = interp.domain(task, names, interp.MAX_POINTS)
    # Direct comparisons put their checked boundaries first so several arguments can reach them together.
    ladders = interp.ladders(task)
    positions = [(name, tuple(preferred[i])) for i, (name, ty) in enumerate(names) if ty == "int" and preferred.get(i)]
    bases, combinations = itertools.tee(ordinary)

    def combined():
        if positions:
            keys, columns = zip(*positions)
            for base in combinations:
                for row in interp._shell(columns, interp.MAX_POINTS):
                    yield base | dict(zip(keys, row))

    datatypes = typed_values.datatypes_of(task)
    first_values = {}

    def first(ty):
        key = repr(ty)
        if key not in first_values:
            first_values[key] = interp._ladder(ladders, ty)[0]
        return first_values[key]

    def replacements():
        for base in bases:
            positions = ((name, fill) for name, ty in names
                         for fill in _integer_slots(ty, base[name], first, datatypes))
            slots = list(itertools.islice(positions, interp.MAX_POINTS))
            if slots:
                for value in boundaries:
                    for name, fill in slots:
                        try:
                            yield base | {name: fill(value)}
                        except Exception as why:
                            yield type(why).__name__

    draws = [combined(), replacements()]
    seen = set()
    for group in itertools.islice(itertools.zip_longest(*draws), interp.MAX_POINTS):
        for env in group:
            if env is None:
                continue
            if isinstance(env, str):
                yield env
                continue
            key = tuple(env.values())
            if key not in seen:
                seen.add(key)
                yield env
                if len(seen) >= interp.MAX_POINTS:
                    return


# Text for extra assertions stays bounded even when a small seed expands to a nested collection.
_SEED_TEXT_LIMIT = 1 << 20


def _seed_value_budget(values, max_integer, remaining):
    """Bound expansion before converting shared interpreter values to Python lists and literal text."""
    def charge(v):
        nonlocal remaining
        remaining -= 3
        if remaining < 0:
            raise interp.Budget("seed assertion size")
        if type(v) is int:
            if max_integer is not None and abs(v) > max_integer:
                raise ValueError("integer digit limit")
            remaining -= v.bit_length() // 3 + 1
        elif isinstance(v, interp.Pair):
            charge(v.a)
            charge(v.b)
        elif isinstance(v, (tuple, frozenset, interp.Ctor, interp.MapV, interp.Tup)):
            if isinstance(v, interp.Ctor):
                items = v.args
            elif isinstance(v, (interp.MapV, interp.Tup)):
                items = v.items
            else:
                items = v
            if len(items) > remaining:
                raise interp.Budget("seed assertion size")
            for part in items:
                charge(part)
        if remaining < 0:
            raise interp.Budget("seed assertion size")
    for value in values:
        charge(value)
    return remaining


def _input_integers(value):
    """Exact integer components of a typed draw, including map keys and datatype fields."""
    if type(value) is int:
        yield value
    elif isinstance(value, dict):
        yield from _input_integers(tuple(value.items()))
    elif isinstance(value, (list, tuple, set, frozenset)):
        for part in value:
            yield from _input_integers(part)


def additions(task, src, fn, names, existing, tried_integers, n, make_probe):
    """Return distinct successful supplemental probes and the disposition of every mined integer."""
    report = {"attempted": 0, "already drawn": 0, "added": 0, "mined literals": 0,
              "probed literals": 0, "skipped literals": {}, "skipped inputs": {}}
    try:
        values, preferred, reason = _python_seeds(src, fn)
        digits = min(filter(None, (getattr(sys.int_info, "default_max_str_digits", 4300),
                                   getattr(sys, "get_int_max_str_digits", lambda: 0)())))
        maximum = 10 ** digits - 1
        outcomes = {v: "not in drawn domain" if abs(v) <= maximum else "integer digit limit" for v in values}
        report["mined literals"] = len(values)
        if reason:
            report["no preferred function"] = reason
        skipped = Counter()
        oversized_boundaries = set()
        eligible = [v for v in values if abs(v) <= maximum]
        for v in eligible[interp.MAX_POINTS:]:
            outcomes[v] = "draw budget"

        def boundaries(literals):
            result = {}
            for v in itertools.islice((v for v in literals if abs(v) <= maximum), interp.MAX_POINTS):
                for candidate in (v, v + 1, v - 1):
                    if abs(candidate) <= maximum:
                        result[candidate] = None
                    else:
                        oversized_boundaries.add(candidate)
            return result

        candidates = boundaries(eligible)
        columns = {i: boundaries(vs) for i, vs in preferred.items()}
        remaining = _SEED_TEXT_LIMIT
        seen = set(existing)
        extra = []
        exhausted = len(candidates) == 0 and bool(values)
        if candidates:
            for env in _comparison_inputs(task, names, candidates, columns):
                if len(extra) >= n:
                    exhausted = True
                    break
                report["attempted"] += 1
                if isinstance(env, str):
                    skipped[env] += 1
                    continue
                try:
                    key, row, size, args = make_probe(env, maximum, remaining)
                    if key in seen:
                        report["already drawn"] += 1
                        continue
                    remaining -= size
                    seen.add(key)
                    extra.append(row)
                    tried_integers.update(_input_integers(args))
                except Unrecordable:
                    raise
                except Exception as why:
                    skipped[str(why) or type(why).__name__] += 1
            exhausted |= report["attempted"] >= interp.MAX_POINTS
        for v in tried_integers.intersection(outcomes):
            outcomes[v] = None
        tally = Counter(outcomes.values())
        report["probed literals"] = tally.pop(None, 0)
        if exhausted and tally.get("not in drawn domain"):
            tally["draw budget"] += tally.pop("not in drawn domain")
        report.update(added=len(extra))
        if oversized_boundaries:
            report["skipped boundaries"] = {"integer digit limit": len(oversized_boundaries)}
        report["skipped inputs"], report["skipped literals"] = dict(skipped), dict(tally)
        return extra, report
    except Unrecordable as why:
        report["unrecordable"] = str(why)
        report["skipped literals"] = {"unrecordable input": report["mined literals"]}
        return [], report
    except Exception as why:
        report.update(attempted=0, added=0)
        report["mining error"] = type(why).__name__
        report["skipped literals"] = {"mining error": report["mined literals"]} if report["mined literals"] else {}
        return [], report
