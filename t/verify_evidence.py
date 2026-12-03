"""Evaluate a verify certificate's sampling recipe in a fresh interpreter with fixed settings."""
import json
import marshal
import os
from pathlib import Path
import subprocess
import sys


def _send(stream, value):
    # Both ends run this module with the same executable. Binary numbers need no decimal or float formatting.
    stream.write(marshal.dumps(value))
    stream.flush()


def run(operation, *args, prover=None):
    """Run a measurement, forwarding a proof request to the caller's prover when one is supplied."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env.update(PYTHONHASHSEED="0", PYTHONINTMAXSTRDIGITS="4300", PYTHONUTF8="1")
    with subprocess.Popen([sys.executable, "-B", str(Path(__file__).resolve()), operation], env=env,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
        _send(child.stdin, (args, prover is not None))
        while True:
            kind, value = marshal.load(child.stdout)
            if kind == "result":
                return value
            if kind == "error":
                raise ValueError(value)
            if kind != "prove" or prover is None:
                raise ValueError("unexpected verify evidence response")
            _send(child.stdin, prover(*value))


def _work(operation, args, prover):
    import answer
    import certificate
    import interp
    import spec_gate
    import to_python

    # The corpus reader configures decimal conversion at import. Apply the recipe after loading the readers.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(4300)
    sys.setrecursionlimit(1000)
    if operation == "compare":
        return to_python.check(*args, outside=0)
    if operation == "measure":
        # A weak specification can admit a typed counterexample. Keep its public representation in the report.
        return json.loads(json.dumps(spec_gate.judge(*args), default=interp._j))
    if operation == "translation":
        return answer.python_of(*args)
    if operation == "replay":
        statement, jobs, spec = args
        return certificate._check(statement, prover, jobs, spec)
    raise ValueError("unknown verify evidence operation")


if __name__ == "__main__":
    # Keep solver and library output off the response pipe, including output written directly to fd 1.
    with os.fdopen(os.dup(sys.stdout.fileno()), "wb") as output:
        os.dup2(sys.stderr.fileno(), sys.stdout.fileno())
        args, external_prover = marshal.load(sys.stdin.buffer)

        def prove(tasks, jobs):
            _send(output, ("prove", (tasks, jobs)))
            return marshal.load(sys.stdin.buffer)

        try:
            _send(output, ("result", _work(sys.argv[1], args, prove if external_prover else None)))
        except Exception as error:
            _send(output, ("error", f"{type(error).__name__}: {error}"))
