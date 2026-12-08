"""Translate a pure, integer-only subset of Python into Lean 4.

Python `int` and Lean `Int` are both unbounded, so every construct accepted
here means the same thing on both sides. Anything else raises `Unsupported`
rather than being translated approximately.
"""

from __future__ import annotations
import __future__

import ast
import builtins
import inspect
import itertools
import textwrap
import types
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field

INT, PROP = "Int", "Prop"
NAMESPACE = "LilProof"

_TYPES = {"int": INT, "bool": PROP}
_PYTHON = {INT: "int", PROP: "bool"}
_ARITH = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}
_COMPARE = {
    ast.Lt: "<",
    ast.LtE: "≤",
    ast.Gt: ">",
    ast.GtE: "≥",
    ast.Eq: "=",
    ast.NotEq: "≠",
}


class Unsupported(Exception):
    """A function uses Python outside the subset lilproof can translate."""


def implies(p: bool, q: bool) -> bool:
    """`p → q`. Use it in a theorem to state a precondition."""
    return (not p) or q


def lean_name(name: str) -> str:
    # «» quotes any identifier, so Python names never clash with Lean keywords.
    return f"«{name}»"


@dataclass(frozen=True)
class Origin:
    """Where a generated Lean declaration came from in Python."""

    file: str
    line: int
    name: str

    def __str__(self) -> str:
        return f"{self.file}:{self.line}: {self.name}"


@dataclass(frozen=True)
class _Function:
    obj: types.FunctionType
    name: str
    params: tuple[str, ...]
    returns: str
    body: list[ast.stmt]
    assigned: frozenset[str]
    origin: Origin


@dataclass
class Declaration:
    origin: Origin
    text: str


@dataclass
class Program:
    """A generated Lean file proving one theorem about one function."""

    theorem: str
    origin: Origin
    declarations: list[Declaration] = field(default_factory=list)

    @property
    def source(self) -> str:
        # Locals the Python assigns but never reads would each draw a warning.
        parts = [f"set_option linter.unusedVariables false\nnamespace {NAMESPACE}\n"]
        parts += [d.text for d in self.declarations]
        parts.append(f"end {NAMESPACE}\n")
        parts.append(f"#print axioms {NAMESPACE}.{lean_name(self.theorem)}\n")
        return "\n".join(parts)

    def origin_of_line(self, line: int) -> Origin:
        """The Python origin of a 1-based line of `source`."""
        start = 4  # after `set_option`, `namespace` and a blank line
        for d in self.declarations:
            size = d.text.count("\n") + 1  # the declaration and the blank line after it
            if line < start + size:
                return d.origin
            start += size
        return self.origin


def _origin(fn: types.FunctionType, node: ast.AST | None = None) -> Origin:
    code = fn.__code__
    # `getsource` starts at the first decorator; `co_firstlineno` does too.
    line = code.co_firstlineno + (node.lineno - 1 if node is not None else 0)
    return Origin(code.co_filename, line, fn.__qualname__)


def _parse(fn: object) -> _Function:
    if not isinstance(fn, types.FunctionType):
        raise Unsupported(f"{fn!r} is not a plain Python function")
    if inspect.unwrap(fn) is not fn:
        raise Unsupported(
            f"{_origin(fn)} is wrapped by another decorator; put @prove directly above `def`"
        )
    try:
        source = textwrap.dedent(inspect.getsource(fn))
    except (OSError, TypeError) as e:
        raise Unsupported(f"{fn.__qualname__}: cannot read its source ({e})") from None
    node = ast.parse(source).body[0]
    origin = _origin(fn)
    if not isinstance(node, ast.FunctionDef) or node.name != fn.__name__:
        raise Unsupported(f"{origin}: only `def` functions can be translated")
    if not _same_code(_compile(fn, source), fn.__code__):
        raise Unsupported(
            f"{origin}: the source file has changed since {fn.__name__} was compiled; "
            "reload the module"
        )
    a = node.args
    if a.vararg or a.kwarg or a.kwonlyargs or a.defaults:
        raise Unsupported(f"{origin}: only plain positional parameters are supported")
    params = []
    for arg in [*a.posonlyargs, *a.args]:
        if _type(arg.annotation) != INT:
            raise Unsupported(f"{origin}: parameter `{arg.arg}` must be annotated `int`")
        params.append(arg.arg)
    returns = _type(node.returns)
    if returns is None:
        raise Unsupported(f"{origin}: return type must be annotated `int` or `bool`")
    body = node.body
    if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant):
        body = body[1:]  # docstring
    assigned = frozenset(
        n.id for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
    )
    return _Function(fn, fn.__name__, tuple(params), returns, body, assigned, origin)


_FUTURE_FLAGS = 0
for _feature in __future__.all_feature_names:
    _FUTURE_FLAGS |= getattr(__future__, _feature).compiler_flag


def _compile(fn: types.FunctionType, source: str) -> types.CodeType | None:
    """The code object `source` compiles to for `fn`, compiled as `fn` was."""
    free = fn.__code__.co_freevars
    if free:
        # Inside a function that binds the free variables, so they compile as
        # closure reads rather than globals.
        cells = "".join(f"    {name} = None\n" for name in free)
        source = f"def _lilproof_scope():\n{cells}{textwrap.indent(source, '    ')}"
    flags = fn.__code__.co_flags & _FUTURE_FLAGS
    module = compile(source, fn.__code__.co_filename, "exec", flags=flags, dont_inherit=True)
    pending = [module]
    while pending:
        for const in pending.pop().co_consts:
            if isinstance(const, types.CodeType):
                if const.co_name == fn.__name__:
                    return const
                pending.append(const)
    return None


def _same_code(a: types.CodeType | None, b: types.CodeType) -> bool:
    """Equal bytecode, constants and names; positions and nesting may differ."""
    if a is None:
        return False
    fields = (
        "co_code",
        "co_names",
        "co_varnames",
        "co_freevars",
        "co_cellvars",
        "co_argcount",
        "co_posonlyargcount",
        "co_kwonlyargcount",
    )
    if any(getattr(a, f) != getattr(b, f) for f in fields):
        return False
    if a.co_flags & ~inspect.CO_NESTED != b.co_flags & ~inspect.CO_NESTED:
        return False
    if len(a.co_consts) != len(b.co_consts):
        return False
    return all(
        _same_code(x, y)
        if isinstance(x, types.CodeType) and isinstance(y, types.CodeType)
        else type(x) is type(y) and x == y
        for x, y in zip(a.co_consts, b.co_consts)
    )


def _type(annotation: ast.expr | None) -> str | None:
    if isinstance(annotation, ast.Name):
        return _TYPES.get(annotation.id)
    return None


_Env = dict[str, tuple[str, str]]  # Python name -> (Lean expression, type)


class _Unbound(Exception):
    """A local is unassigned on some path (see `_Translator.value_after`)."""


def _returns(stmts: list[ast.stmt]) -> bool:
    return any(isinstance(n, ast.Return) for s in stmts for n in ast.walk(s))


class _Translator:
    def __init__(self, target: types.FunctionType):
        # `target` is being decorated, so its module-level name is not bound yet.
        self.target = target
        self.parsed: dict[types.FunctionType, _Function] = {}
        self.defs: dict[types.FunctionType, Declaration] = {}
        self.lean_names: dict[str, types.FunctionType] = {}
        self.stack: list[types.FunctionType] = []
        self.called_target = False
        self.counters: list[Iterator[int]] = []

    def function(self, fn: object) -> _Function:
        if fn not in self.parsed:
            f = _parse(fn)
            other = self.lean_names.setdefault(f.name, f.obj)
            if other is not f.obj:
                raise Unsupported(f"{f.origin}: two different functions are both named `{f.name}`")
            self.parsed[f.obj] = f
        return self.parsed[fn]

    def fail(self, fn: _Function, node: ast.AST, message: str) -> Unsupported:
        return Unsupported(f"{_origin(fn.obj, node)}: `{ast.unparse(node)}`: {message}")

    def translate(self, fn: _Function, env: _Env, wrap: Callable[[str], str] = str) -> str:
        """`fn`'s body as one Lean term; `wrap` is applied to each returned value."""
        if fn.obj in self.stack:
            raise Unsupported(f"{fn.origin}: recursion is not supported")
        self.stack.append(fn.obj)
        # Fresh names are numbered per declaration, so a function's Lean text
        # does not depend on what else is being translated.
        self.counters.append(itertools.count(1))
        try:
            return self.block(fn, fn.body, env, wrap)
        finally:
            self.stack.pop()
            self.counters.pop()

    def define(self, fn: _Function) -> None:
        """Emit `fn` as a Lean `def`, after the functions it calls.

        A `bool` function returns a Lean `Bool`, the `decide` of its statement,
        so a call to it can stand in an `if` condition."""
        if fn.obj in self.defs:
            return
        params = [lean_name(p) for p in fn.params]
        env = {p: (lean_name(p), INT) for p in fn.params}
        if fn.returns == INT:
            body, typ = self.translate(fn, env), "Int"
        else:
            body, typ = self.translate(fn, env, lambda p: f"(decide {p})"), "Bool"
        binders = f" ({' '.join(params)} : Int)" if params else ""
        self.defs[fn.obj] = Declaration(
            fn.origin, f"def {lean_name(fn.name)}{binders} : {typ} :=\n  {body}\n"
        )

    def fresh(self, name: str) -> str:
        # Python names cannot contain `'`, so these never clash with them.
        return lean_name(f"{name}'{next(self.counters[-1])}")

    def let(self, name: str, code: str, typ: str) -> tuple[str, tuple[str, str]]:
        """A `let` binding `code` once, and what later uses of `name` refer to."""
        var = self.fresh(name)
        if typ == INT:
            return f"let {var} := {code};", (var, INT)
        return f"let {var} : Bool := decide {code};", (f"({var} = true)", PROP)

    def block(
        self,
        fn: _Function,
        stmts: list[ast.stmt],
        env: _Env,
        wrap: Callable[[str], str],
        end: Callable[[_Env], str] | None = None,
    ) -> str:
        """`stmts` as a Lean term. Running off the end calls `end`, or is an error.

        Each local is bound by a `let` once, and each `if` whose branches only
        assign merges their results, so the term grows linearly with the code."""
        for i, s in enumerate(stmts):
            rest = stmts[i + 1 :]
            match s:
                case ast.Return(value=None):
                    raise self.fail(fn, s, "must return a value")
                case ast.Return(value=value):
                    code, typ = self.expr(fn, value, env)
                    if typ != fn.returns:
                        raise self.fail(
                            fn,
                            s,
                            f"returns {_PYTHON[typ]}, but {fn.name} returns {_PYTHON[fn.returns]}",
                        )
                    return wrap(code)
                case ast.If(test=test, body=body, orelse=orelse):
                    cond = self.expect(fn, test, env, PROP)
                    if not _returns(body) and not _returns(orelse):
                        return self.merge(fn, s, cond, env, rest, wrap, end)
                    # A branch that returns never reaches `rest`; one that may
                    # not continues with it.
                    yes = self.block(fn, body + rest, env, wrap, end)
                    no = self.block(fn, orelse + rest, env, wrap, end)
                    return f"(if {cond} then {yes} else {no})"
                case ast.Assign(targets=[ast.Name(id=name)], value=value):
                    return self.bind(fn, name, self.expr(fn, value, env), env, rest, wrap, end)
                case ast.AnnAssign(target=ast.Name(id=name), annotation=ann, value=value) if (
                    value is not None
                ):
                    typ = _type(ann)
                    if typ is None:
                        raise self.fail(fn, s, "annotate locals as `int` or `bool`")
                    value = (self.expect(fn, value, env, typ), typ)
                    return self.bind(fn, name, value, env, rest, wrap, end)
                case ast.AugAssign(target=ast.Name(id=name), op=op, value=value):
                    target = ast.copy_location(ast.Name(name, ast.Load()), s)
                    update = ast.copy_location(ast.BinOp(target, op, value), s)
                    return self.bind(fn, name, self.expr(fn, update, env), env, rest, wrap, end)
                case ast.Pass():
                    pass
                case ast.For() | ast.While():
                    raise self.fail(fn, s, "loops are not supported")
                case _:
                    raise self.fail(fn, s, "unsupported statement")
        if end is not None:
            return end(env)
        raise Unsupported(f"{fn.origin}: not every path returns a value")

    def bind(
        self,
        fn: _Function,
        name: str,
        value: tuple[str, str],
        env: _Env,
        rest: list[ast.stmt],
        wrap: Callable[[str], str],
        end: Callable[[_Env], str] | None,
    ) -> str:
        decl, ref = self.let(name, *value)
        body = self.block(fn, rest, {**env, name: ref}, wrap, end)
        return f"({decl} {body})"

    def merge(
        self,
        fn: _Function,
        node: ast.If,
        cond: str,
        env: _Env,
        rest: list[ast.stmt],
        wrap: Callable[[str], str],
        end: Callable[[_Env], str] | None,
    ) -> str:
        """An `if` whose branches only assign: bind each changed local to
        `if cond then <its value after body> else <its value after orelse>`."""
        changed = sorted(
            {
                n.id
                for st in node.body + node.orelse
                for n in ast.walk(st)
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
            }
        )
        decl, (test, _) = self.let("if", cond, PROP)
        decls, env = [decl], dict(env)
        for name in changed:
            yes = self.value_after(fn, node.body, env, name)
            no = self.value_after(fn, node.orelse, env, name)
            if yes is None or no is None:
                env.pop(name, None)  # assigned on one branch only: unbound after
                continue
            if len(yes[1] | no[1]) != 1:
                raise self.fail(fn, node, f"`{name}` is an int on one path, a bool on another")
            (typ,) = yes[1]
            decl, env[name] = self.let(name, f"(if {test} then {yes[0]} else {no[0]})", typ)
            decls.append(decl)
        return f"({' '.join(decls)} {self.block(fn, rest, env, wrap, end)})"

    def value_after(
        self, fn: _Function, stmts: list[ast.stmt], env: _Env, name: str
    ) -> tuple[str, set[str]] | None:
        """The value of `name` after `stmts`, which do not return, and its types
        on each path; None if some path leaves it unbound."""
        types_seen: set[str] = set()

        def end(after: _Env) -> str:
            if name not in after:
                raise _Unbound
            code, typ = after[name]
            types_seen.add(typ)
            return code

        try:
            code = self.block(fn, stmts, env, str, end)
        except _Unbound:
            return None
        return code, types_seen

    def expect(self, fn: _Function, node: ast.expr, env: _Env, typ: str) -> str:
        code, actual = self.expr(fn, node, env)
        if actual != typ:
            want = "an int" if typ == INT else "a bool"
            raise self.fail(fn, node, f"expected {want}")
        return code

    def expr(self, fn: _Function, node: ast.expr, env: _Env) -> tuple[str, str]:
        match node:
            case ast.Constant(value=bool() as b):
                return ("True" if b else "False"), PROP
            case ast.Constant(value=int() as v):
                # Typed, or Lean reads an all-literal subterm like `3 - 5 = 0`
                # as `Nat`, where it is true.
                return f"({v} : Int)", INT
            case ast.Name(id=name):
                if name in env:
                    return env[name]
                if name in fn.assigned:
                    raise self.fail(fn, node, "may be unassigned here")
                raise self.fail(fn, node, "only parameters and local variables can be used")
            case ast.UnaryOp(op=ast.USub(), operand=a):
                return f"(-{self.expect(fn, a, env, INT)})", INT
            case ast.UnaryOp(op=ast.UAdd(), operand=a):
                return self.expect(fn, a, env, INT), INT
            case ast.UnaryOp(op=ast.Not(), operand=a):
                return f"(¬{self.expect(fn, a, env, PROP)})", PROP
            case ast.BinOp(left=l, op=op, right=r) if type(op) in _ARITH:
                lhs, rhs = self.expect(fn, l, env, INT), self.expect(fn, r, env, INT)
                return f"({lhs} {_ARITH[type(op)]} {rhs})", INT
            case ast.BinOp(left=l, op=ast.Pow(), right=ast.Constant(value=int() as k)) if (
                not isinstance(k, bool) and k >= 0
            ):
                return f"({self.expect(fn, l, env, INT)} ^ {k})", INT
            case ast.BinOp(op=ast.Pow()):
                raise self.fail(fn, node, "the exponent must be a non-negative integer literal")
            case ast.BinOp(
                left=l, op=ast.FloorDiv() | ast.Mod() as op, right=ast.Constant(value=int() as k)
            ) if not isinstance(k, bool) and k > 0:
                # For a positive divisor, Python's floor division and Lean's
                # Euclidean `/` and `%` agree. For others they differ, or Python raises.
                sym = "/" if isinstance(op, ast.FloorDiv) else "%"
                return f"({self.expect(fn, l, env, INT)} {sym} ({k} : Int))", INT
            case ast.BinOp(op=ast.FloorDiv() | ast.Mod()):
                raise self.fail(fn, node, "the divisor must be a positive integer literal")
            case ast.BinOp(op=ast.Div()):
                raise self.fail(fn, node, "`/` produces a float; use `//`")
            case ast.BoolOp(op=op, values=values):
                sep = " ∧ " if isinstance(op, ast.And) else " ∨ "
                return "(" + sep.join(self.expect(fn, v, env, PROP) for v in values) + ")", PROP
            case ast.Compare(left=left, ops=ops, comparators=comparators):
                terms, prev = [], self.expect(fn, left, env, INT)
                for op, c in zip(ops, comparators):
                    if type(op) not in _COMPARE:
                        raise self.fail(fn, node, "only <, <=, >, >=, ==, != compare ints")
                    nxt = self.expect(fn, c, env, INT)
                    terms.append(f"{prev} {_COMPARE[type(op)]} {nxt}")
                    prev = nxt
                return "(" + " ∧ ".join(terms) + ")", PROP
            case ast.IfExp(test=test, body=body, orelse=orelse):
                cond = self.expect(fn, test, env, PROP)
                yes, typ = self.expr(fn, body, env)
                no = self.expect(fn, orelse, env, typ)
                return f"(if {cond} then {yes} else {no})", typ
            case ast.Call(func=ast.Name(id=name), args=args, keywords=[]) if not any(
                isinstance(a, ast.Starred) for a in args
            ):
                return self.call(fn, node, name, args, env)
        raise self.fail(fn, node, "unsupported expression")

    def call(
        self, fn: _Function, node: ast.Call, name: str, args: list[ast.expr], env: _Env
    ) -> tuple[str, str]:
        if name in env:
            raise self.fail(fn, node, "cannot call a local variable")
        callee = self.resolve(fn, node, name)
        if callee is implies:
            if len(args) != 2:
                raise self.fail(fn, node, "implies takes two arguments")
            p, q = (self.expect(fn, a, env, PROP) for a in args)
            return f"({p} → {q})", PROP
        if callee is builtins.min or callee is builtins.max:
            if len(args) < 2:
                raise self.fail(fn, node, f"{name} needs at least two int arguments")
            op = "Min.min" if callee is builtins.min else "Max.max"
            codes = [self.expect(fn, a, env, INT) for a in args]
            out = codes[-1]
            for c in reversed(codes[:-1]):
                out = f"({op} {c} {out})"
            return out, INT
        if callee is builtins.abs:
            if len(args) != 1:
                raise self.fail(fn, node, "abs takes one argument")
            x = self.expect(fn, args[0], env, INT)
            v = self.fresh("abs")  # bound once: `x` may be large
            return f"(let {v} := {x}; if {v} < 0 then (-{v}) else {v})", INT
        if not isinstance(callee, types.FunctionType):
            raise self.fail(fn, node, f"`{name}` is not a function lilproof can translate")
        f = self.function(callee)
        if len(args) != len(f.params):
            raise self.fail(fn, node, f"{f.name} takes {len(f.params)} arguments")
        codes = [self.expect(fn, a, env, INT) for a in args]
        self.called_target |= callee is self.target
        self.define(f)
        call = " ".join([lean_name(f.name), *codes])
        call = f"({call})" if codes else call
        return (call, INT) if f.returns == INT else (f"({call} = true)", PROP)

    def resolve(self, fn: _Function, node: ast.AST, name: str) -> object:
        """What `name` refers to in `fn`, as Python would look it up when called."""
        code = fn.obj.__code__
        if name in code.co_freevars:
            cell = fn.obj.__closure__[code.co_freevars.index(name)]
            try:
                return cell.cell_contents
            except ValueError:
                if name == self.target.__name__:
                    return self.target
                raise self.fail(fn, node, f"`{name}` is not defined yet") from None
        g = fn.obj.__globals__
        if name == self.target.__name__ and g is self.target.__globals__:
            return self.target
        if name in g:
            return g[name]
        b = g.get("__builtins__", builtins)
        b = b if isinstance(b, dict) else vars(b)
        if name in b:
            return b[name]
        raise self.fail(fn, node, f"`{name}` is not defined (define helpers before use)")


def translate(func: types.FunctionType, theorem: types.FunctionType, tactic: str | None) -> Program:
    """Build the Lean program stating that `theorem` holds for all int arguments."""
    tr = _Translator(func)
    thm = tr.function(theorem)
    if thm.returns != PROP:
        raise Unsupported(f"{thm.origin}: a theorem must return `bool`")
    statement = tr.translate(thm, {p: (lean_name(p), INT) for p in thm.params})
    if not tr.called_target:
        raise Unsupported(f"{thm.origin}: the theorem never calls {func.__name__}")

    defs = [lean_name(f.__name__) for f in tr.defs]
    if tactic is None:
        tactic = f"grind [{', '.join(defs)}]" if defs else "grind"
    params = " ".join(lean_name(p) for p in thm.params)
    head = f"theorem {lean_name(thm.name)} :"
    head += f" ∀ ({params} : Int), {statement} := by\n" if params else f" {statement} := by\n"
    if params:
        head += f"  intro {params}\n"
    # Cleaned like a docstring, so a triple-quoted tactic can start on the
    # line of its opening quotes and be indented with the code around it.
    proof = textwrap.indent(inspect.cleandoc(tactic), "  ")

    program = Program(thm.name, thm.origin, list(tr.defs.values()))
    program.declarations.append(Declaration(thm.origin, f"{head}{proof}\n"))
    return program
