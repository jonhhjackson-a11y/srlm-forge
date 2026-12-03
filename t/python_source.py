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


def _active_suite(stmt, solution_name):
    """Resolve tests whose truth follows from a literal or the sandbox's initial module name."""
    test = stmt.test
    if isinstance(test, ast.Constant):
        return stmt.body if test.value else stmt.orelse
    if (solution_name and isinstance(test, ast.Compare) and len(test.ops) == 1
            and isinstance(test.ops[0], (ast.Eq, ast.NotEq))):
        left, right = test.left, test.comparators[0]
        if isinstance(right, ast.Name):
            left, right = right, left
        if (isinstance(left, ast.Name) and left.id == "__name__" and isinstance(right, ast.Constant)
                and type(right.value) is str):
            equal = right.value == "solution"
            return stmt.body if equal == isinstance(test.ops[0], ast.Eq) else stmt.orelse
    return None


def _module_statements(tree):
    """Yield statements that can execute, tracking the names used to justify skipping a suite."""
    pending = list(reversed(tree.body))
    solution_name = plain_annotations = True
    while pending:
        stmt = pending.pop()
        if isinstance(stmt, ast.If):
            suite = _active_suite(stmt, solution_name)
            if suite is not None:
                pending.extend(reversed(suite))
                continue
        if isinstance(stmt, ast.While) and isinstance(stmt.test, ast.Constant) and not stmt.test.value:
            pending.extend(reversed(stmt.orelse))
            continue
        if isinstance(stmt, ast.For) and isinstance(stmt.iter, (ast.List, ast.Tuple)) and not stmt.iter.elts:
            pending.extend(reversed(stmt.orelse))
            continue
        if isinstance(stmt, ast.Assert) and isinstance(stmt.test, ast.Constant) and stmt.test.value:
            continue
        if isinstance(stmt, ast.Global):
            continue
        if (isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name)
                and plain_annotations and _passive(stmt.annotation)):
            # A simple annotation writes the module's annotation dictionary. Its optional value binds the name.
            if stmt.value is None:
                continue
            stmt = ast.Assign(targets=[stmt.target], value=stmt.value)
        yield stmt
        solution_name = solution_name and _leaves_binding(stmt, "__name__")
        plain_annotations = plain_annotations and _leaves_binding(stmt, "__annotations__")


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
    statements = _module_statements(tree)
    for stmt in statements:
        if stmt is node:
            break
    if not all(_leaves_binding(stmt, name) for stmt in statements):
        raise Unresolved(f"the reader cannot establish the final binding of `{name}` from the code after its definition")
    args = node.args
    if args.vararg or args.kwarg or args.kwonlyargs:
        raise Unresolved(f"`{name}` takes *args, **kwargs or keyword-only parameters; only positional parameters are read")
    if any(isinstance(n, (ast.Yield, ast.YieldFrom, ast.Await)) for n in body_nodes(node)):
        raise Unresolved(f"`{name}` is a generator or awaits; only a function that returns a value is read")
    if not (args.posonlyargs or args.args):
        raise Unresolved(f"`{name}` takes no parameter; there is nothing to specify")
    return node, defs
