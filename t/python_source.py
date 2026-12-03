"""Select a plain module function without loading or executing the candidate."""
import ast


class Unresolved(ValueError):
    """The source does not identify one plain positional function for this call."""


def body_nodes(function):
    """Visit the selected body, leaving names bound in nested scopes to those scopes."""
    scopes = (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda,
              ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    pending = list(reversed(function.body))
    while pending:
        node = pending.pop()
        if not isinstance(node, scopes):
            yield node
            pending.extend(reversed(list(ast.iter_child_nodes(node))))


def _passive(expr):
    """These expressions read names or build literal values without calling user code."""
    if expr is None or isinstance(expr, (ast.Name, ast.Constant)):
        return True
    if isinstance(expr, (ast.List, ast.Tuple)):
        return all(_passive(item) for item in expr.elts)
    # Even set() can call a name supplied by the module. Other literal displays contain only built-in values.
    if any(isinstance(n, ast.Call) for n in ast.walk(expr)):
        return False
    try:
        ast.literal_eval(expr)
    except (TypeError, ValueError):
        return False
    return True


def _leaves_binding(stmt, name):
    if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
        args = stmt.args
        params = args.posonlyargs + args.args + args.kwonlyargs + [args.vararg, args.kwarg]
        evaluated = args.defaults + args.kw_defaults + [stmt.returns] + [p.annotation for p in params if p]
        return stmt.name != name and not stmt.decorator_list and all(_passive(e) for e in evaluated)
    if isinstance(stmt, ast.ClassDef):
        # An ordinary class builds its own namespace. Its methods do not bind names in the module.
        return (stmt.name != name and not (stmt.bases or stmt.keywords or stmt.decorator_list or getattr(stmt, "type_params", ()))
                and all(_leaves_binding(member, None) for member in stmt.body))
    if isinstance(stmt, ast.Assign):
        return all(isinstance(t, ast.Name) and t.id != name for t in stmt.targets) and _passive(stmt.value)
    return isinstance(stmt, ast.Pass) or (isinstance(stmt, ast.Expr) and _passive(stmt.value))


def select_function(tree, name=None, entry=False):
    """Return the selected definition and the module definitions used to display its local helpers."""
    defs = {d.name: d for d in tree.body if isinstance(d, ast.FunctionDef)}
    if name is None:
        public = [n for n in defs if not n.startswith("_")]
        if entry and len(public) > 1:
            called = {n.id for k, d in defs.items() for n in ast.walk(d) if isinstance(n, ast.Name) and n.id != k}
            roots = [n for n in public if n not in called]
            if len(roots) == 1:
                public = roots
        if len(public) != 1:
            raise Unresolved("the file has no top-level function" if not defs else
                             f"the file has more than one function; say which with --fn ({', '.join(sorted(defs))})")
        name = public[0]
    if name not in defs:
        raise Unresolved(f"the file has no top-level function `{name}`")
    node = defs[name]
    if node.decorator_list:
        raise Unresolved(f"`{name}` has a decorator that can replace the function")
    if not all(_leaves_binding(stmt, name) for stmt in tree.body[tree.body.index(node) + 1:]):
        raise Unresolved(f"the reader cannot establish the final binding of `{name}` from the code after its definition")
    args = node.args
    if args.vararg or args.kwarg or args.kwonlyargs:
        raise Unresolved(f"`{name}` takes *args, **kwargs or keyword-only parameters; only positional parameters are read")
    if any(isinstance(n, (ast.Yield, ast.YieldFrom, ast.Await)) for n in body_nodes(node)):
        raise Unresolved(f"`{name}` is a generator or awaits; only a function that returns a value is read")
    if not (args.posonlyargs or args.args):
        raise Unresolved(f"`{name}` takes no parameter; there is nothing to specify")
    return node, defs
