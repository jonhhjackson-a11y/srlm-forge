"""Lossless JSON for runtime evidence and Python literals crossing the sandbox."""
import json
import math
import re
from collections import namedtuple
from fractions import Fraction


_TAG = "$dawnr"
_SURROGATE = re.compile(r"[\ud800-\udfff]")


Unencoded = namedtuple("Unencoded", ["reason"])


def _record(value, ancestors, runtime):
    """Keep ordinary JSON records readable and tag the values JSON cannot distinguish."""
    def tag(kind, payload):
        return {_TAG: [kind, payload]}

    def item(v):
        return _record(v, ancestors, runtime)

    if id(value) in ancestors or len(ancestors) > 128:
        return tag("unencoded", "cyclic or too deeply nested")
    ancestors = ancestors | {id(value)}
    if type(value) is int and value.bit_length() > 53:
        return tag("integer", hex(value))
    if type(value) is float and not math.isfinite(value):
        return tag("float", value.hex())
    if type(value) is str and _SURROGATE.search(value):
        return tag("codepoints", list(map(ord, value)))
    if value is None or type(value) in (bool, int, float, str):
        return value
    if isinstance(value, dict):
        if _TAG not in value and all(type(k) is str and not _SURROGATE.search(k) for k in value):
            return {k: item(v) for k, v in value.items()}
        return tag("map", [[item(k), item(v)] for k, v in value.items()])
    if type(value) is list:
        return [item(v) for v in value]
    if isinstance(value, Unencoded):
        return tag("unencoded", value.reason)
    if type(value) is tuple:
        return tag("tuple", [item(v) for v in value])
    if type(value) in (set, frozenset):
        members = sorted((item(v) for v in value), key=lambda v: json.dumps(v, sort_keys=True))
        return tag("frozenset" if isinstance(value, frozenset) else "set", members)
    if type(value) is Fraction:
        return tag("rational", [item(value.numerator), item(value.denominator)])
    if runtime and isinstance(value, runtime.Pair):
        return tag("pair", [item(value.a), item(value.b)])
    if runtime and isinstance(value, runtime.Tup):
        return tag("product", [item(v) for v in value.items])
    if runtime and isinstance(value, runtime.MapV):
        return tag("t-map", [[item(k), item(v)] for k, v in value.items])
    if runtime and isinstance(value, runtime.Ctor):
        return tag("constructor", [value.dtype, value.ctor, [item(v) for v in value.args]])
    return tag("unencoded", type(value).__name__)


def _restore(obj, runtime, strict):
    if set(obj) != {_TAG}:
        return obj
    payload = obj[_TAG]
    if not isinstance(payload, list) or len(payload) != 2 or not isinstance(payload[0], str):
        return obj
    kind, value = payload
    if kind == "unencoded" and strict:
        raise ValueError("value cannot be represented")
    if runtime and kind == "constructor":
        return runtime.Ctor(value[0], value[1], tuple(value[2]))
    if runtime and kind == "pair":
        return runtime.Pair(*value)
    if runtime and kind == "product":
        return runtime.Tup(tuple(value))
    if kind == "codepoints":
        return "".join(map(chr, value))
    if kind == "rational":
        return Fraction(*value)
    if runtime and kind == "t-map":
        return runtime.MapV(tuple((k, v) for k, v in value))
    readers = {"integer": lambda x: int(x, 16), "float": float.fromhex, "map": dict, "tuple": tuple,
               "set": set, "frozenset": frozenset, "unencoded": Unencoded}
    return readers[kind](value) if isinstance(kind, str) and kind in readers else obj


def json_record(record, runtime=None):
    """Return JSON data for APIs that serialize their own response."""
    return _record(record, frozenset(), runtime)


def dumps(record, runtime=None, **options):
    """Write an evidence record, preserving the types of its examples and witnesses."""
    return json.dumps(json_record(record, runtime), **options)


def loads(text, runtime=None, strict=False):
    """Read tagged values and ordinary JSON records from the same evidence file."""
    return json.loads(text, object_hook=lambda obj: _restore(obj, runtime, strict))
