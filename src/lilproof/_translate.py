"""Translate a pure, integer-only subset of Python into Lean 4.

Python `int` and Lean `Int` are both unbounded, so every construct accepted
here means the same thing on both sides. Anything else raises `Unsupported`
rather than being translated approximately.
"""

from __future__ import annotations
import __future__

import ast
import builtins
import contextlib
import functools
import inspect
import itertools
import linecache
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
    params: tuple[tuple[str, str], ...]  # (name, INT or PROP)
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
    params: tuple[tuple[str, str], ...] = ()  # the theorem's (name, INT or PROP)

    @property
    def source(self) -> str:
        parts = [_HEADER]
        parts += [d.text for d in self.declarations]
        parts.append(f"end {NAMESPACE}\n")
        parts.append(f"#print axioms {NAMESPACE}.{lean_name(self.theorem)}\n")
        return "\n".join(parts)

    def origin_of_line(self, line: int) -> Origin:
        """The Python origin of a 1-based line of `source`."""
        start = _HEADER.count("\n") + 2  # the first line after the header's blank line
        for d in self.declarations:
            size = d.text.count("\n") + 1  # the declaration and the blank line after it
            if line < start + size:
                return d.origin
            start += size
        return self.origin


# Locals the Python assigns but never reads would each draw a warning, and
# `decide` on a long statement needs a `Decidable` instance as large as it.
# The lemmas give `grind` facts it cannot derive itself (its arithmetic is
# linear): the signs of products and squares, and how `/` and `%` relate for
# any divisor. `grind_pattern` makes it apply them to every matching term.
# Their names contain `'`, so no Python name can clash.
_HEADER = f"""\
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
namespace {NAMESPACE}

theorem «lilproof'mul_self_nonneg» (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
grind_pattern «lilproof'mul_self_nonneg» => a * a
theorem «lilproof'mul_nonneg» (a b : Int) : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := Int.mul_nonneg
grind_pattern «lilproof'mul_nonneg» => a * b
theorem «lilproof'mul_nonpos» (a b : Int) : 0 ≤ a → b ≤ 0 → a * b ≤ 0 :=
  Int.mul_nonpos_of_nonneg_of_nonpos
grind_pattern «lilproof'mul_nonpos» => a * b
theorem «lilproof'pow_two» (a : Int) : a ^ 2 = a * a := by simp [Int.pow_succ, Int.pow_zero]
grind_pattern «lilproof'pow_two» => a ^ 2
theorem «lilproof'ediv_add_emod» (a b : Int) : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
grind_pattern «lilproof'ediv_add_emod» => a / b
grind_pattern «lilproof'ediv_add_emod» => a % b
theorem «lilproof'emod_nonneg» (a b : Int) : b ≠ 0 → 0 ≤ a % b := Int.emod_nonneg a
grind_pattern «lilproof'emod_nonneg» => a % b
theorem «lilproof'emod_lt» (a b : Int) : b ≠ 0 → a % b < b.natAbs := fun h => Int.emod_lt a h
grind_pattern «lilproof'emod_lt» => a % b
theorem «lilproof'ediv_le_self» (a b : Int) : 0 ≤ a → a / b ≤ a := Int.ediv_le_self b
grind_pattern «lilproof'ediv_le_self» => a / b
theorem «lilproof'ediv_nonneg» (a b : Int) : 0 ≤ a → 0 ≤ b → 0 ≤ a / b := Int.ediv_nonneg
grind_pattern «lilproof'ediv_nonneg» => a / b
"""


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
        typ = _type(arg.annotation)
        if typ is None:
            raise Unsupported(f"{origin}: parameter `{arg.arg}` must be annotated `int` or `bool`")
        params.append((arg.arg, typ))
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


def _partial_op(node: ast.AST) -> bool:
    """`a // b` or `a % b` where `b` is not a positive literal: raises when `b` is 0."""
    match node:
        case ast.BinOp(op=ast.FloorDiv() | ast.Mod(), right=ast.Constant(value=int() as k)) if (
            not isinstance(k, bool) and k > 0
        ):
            return False
        case ast.BinOp(op=ast.FloorDiv() | ast.Mod()):
            return True
    return False


def _conj(*parts: str | None) -> str | None:
    """The conjunction of the parts that are not None; None if there are none."""
    present = [p for p in parts if p is not None]
    if not present:
        return None
    return present[0] if len(present) == 1 else "(" + " ∧ ".join(present) + ")"


def _guard(ok: str | None, term: str) -> str:
    """In ok mode, whose terms are `Bool`s: `ok` (a Prop) holds, and then `term`.
    `Bool` rather than `Prop`, so `decide` never needs an instance for a whole
    body of `let`s and local functions, only for each small condition."""
    return term if ok is None else f"(decide {ok} && {term})"


class _Translator:
    def __init__(self, target: types.FunctionType):
        # `target` is being decorated, so its module-level name is not bound yet.
        self.target = target
        self.parsed: dict[types.FunctionType, _Function] = {}
        self.defs: dict[object, Declaration] = {}  # by function, or (function, "ok")
        self.def_names: list[str] = []  # Lean names of `defs`, for the default proof
        self.lean_names: dict[str, types.FunctionType] = {}
        self.stack: list[types.FunctionType] = []
        self.called_target = False
        self.counters: list[Iterator[int]] = []
        self.partials: dict[types.FunctionType, bool] = {}
        # In "ok" mode a body translates to when running it raises no exception
        # (a Prop), rather than to what it returns.
        self.ok_mode = False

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
        so a call to it can stand in an `if` condition. A function that can
        raise (see `partial`) also gets `«f'ok»`: whether a call returns."""
        if fn.obj in self.defs:
            return
        env = _param_env(fn.params)
        if fn.returns == INT:
            body, typ = self.translate(fn, env), "Int"
        else:
            body, typ = self.translate(fn, env, lambda p: f"(decide {p})"), "Bool"
        binders = f" {_binders(fn.params)}" if fn.params else ""
        self.defs[fn.obj] = Declaration(
            fn.origin, f"def {lean_name(fn.name)}{binders} : {typ} :=\n  {body}\n"
        )
        self.def_names.append(lean_name(fn.name))
        if self.partial(fn):
            with self.mode(ok=True):
                ok = self.translate(fn, env)
            name = lean_name(f"{fn.name}'ok")
            self.defs[fn.obj, "ok"] = Declaration(
                fn.origin, f"def {name}{binders} : Bool :=\n  {ok}\n"
            )
            self.def_names.append(name)

    @contextlib.contextmanager
    def mode(self, *, ok: bool) -> Iterator[None]:
        saved, self.ok_mode = self.ok_mode, ok
        try:
            yield
        finally:
            self.ok_mode = saved

    def partial(self, fn: _Function) -> bool:
        """Whether calling `fn` can raise: it divides by something other than a
        positive literal, or calls a function that can raise."""
        if fn.obj not in self.partials:
            self.partials[fn.obj] = False  # recursion is rejected elsewhere
            for node in (n for s in fn.body for n in ast.walk(s)):
                if _partial_op(node):
                    self.partials[fn.obj] = True
                    break
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    try:
                        callee = self.resolve(fn, node, node.func.id)
                    except Unsupported:
                        continue  # reported when the call is translated
                    if (
                        isinstance(callee, types.FunctionType)
                        and callee is not implies
                        and self.partial(self.function(callee))
                    ):
                        self.partials[fn.obj] = True
                        break
        return self.partials[fn.obj]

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
                    if self.ok_mode:
                        ok = self.ok(fn, value, env)
                        return "true" if ok is None else f"(decide {ok})"
                    return wrap(code)
                case ast.If(test=test, body=body, orelse=orelse):
                    cond = self.expect(fn, test, env, PROP)
                    guard = self.ok(fn, test, env) if self.ok_mode else None
                    if not _returns(body) and not _returns(orelse):
                        return _guard(guard, self.merge(fn, s, cond, env, rest, wrap, end))
                    if rest:
                        exits = (self.exits(fn, body, env), self.exits(fn, orelse, env))
                        if all(exits):
                            joined = self.join(fn, s, cond, env, exits, rest, wrap, end)
                            return _guard(guard, joined)
                    # A branch that returns never reaches `rest`; at most one
                    # branch continues with it.
                    yes = self.block(fn, body + rest, env, wrap, end)
                    no = self.block(fn, orelse + rest, env, wrap, end)
                    return _guard(guard, f"(if {cond} then {yes} else {no})")
                case ast.Assign(targets=[ast.Name(id=name)], value=value):
                    guard = self.ok(fn, value, env) if self.ok_mode else None
                    value = self.expr(fn, value, env)
                    return _guard(guard, self.bind(fn, name, value, env, rest, wrap, end))
                case ast.AnnAssign(target=ast.Name(id=name), annotation=ann, value=value) if (
                    value is not None
                ):
                    typ = _type(ann)
                    if typ is None:
                        raise self.fail(fn, s, "annotate locals as `int` or `bool`")
                    guard = self.ok(fn, value, env) if self.ok_mode else None
                    value = (self.expect(fn, value, env, typ), typ)
                    return _guard(guard, self.bind(fn, name, value, env, rest, wrap, end))
                case ast.AugAssign(target=ast.Name(id=name), op=op, value=value):
                    target = ast.copy_location(ast.Name(name, ast.Load()), s)
                    update = ast.copy_location(ast.BinOp(target, op, value), s)
                    guard = self.ok(fn, update, env) if self.ok_mode else None
                    value = self.expr(fn, update, env)
                    return _guard(guard, self.bind(fn, name, value, env, rest, wrap, end))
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
        decls, env = [], dict(env)
        branches_ok = None
        if self.ok_mode:
            # Whether the branch taken raises, before the values it leaves.
            yes = self.block(fn, node.body, env, str, lambda _: "true")
            no = self.block(fn, node.orelse, env, str, lambda _: "true")
            branches_ok = f"(if {test} then {yes} else {no})"
        for name in changed:
            yes = self.value_after(fn, node.body, env, name)
            no = self.value_after(fn, node.orelse, env, name)
            if yes is None or no is None:
                env.pop(name, None)  # assigned on one branch only: unbound after
                continue
            if len(yes[1] | no[1]) != 1:
                raise self.fail(fn, node, f"`{name}` is an int on one path, a bool on another")
            (typ,) = yes[1]
            let, env[name] = self.let(name, f"(if {test} then {yes[0]} else {no[0]})", typ)
            decls.append(let)
        rest_term = self.block(fn, rest, env, wrap, end)
        if branches_ok is None:
            return f"({' '.join([decl, *decls])} {rest_term})"
        if decls:
            rest_term = f"({' '.join(decls)} {rest_term})"
        return f"({decl} ({branches_ok} && {rest_term}))"

    def exits(self, fn: _Function, stmts: list[ast.stmt], env: _Env) -> list[_Env]:
        """The environments on each path through `stmts` that falls off the end."""
        found: list[_Env] = []

        def end(after: _Env) -> str:
            found.append(after)
            return "_"

        with self.mode(ok=False):
            self.block(fn, stmts, env, str, end)
        return found

    def join(
        self,
        fn: _Function,
        node: ast.If,
        cond: str,
        env: _Env,
        exits: tuple[list[_Env], list[_Env]],
        rest: list[ast.stmt],
        wrap: Callable[[str], str],
        end: Callable[[_Env], str] | None,
    ) -> str:
        """An `if` both of whose branches may continue: `rest` becomes one
        local function of the locals the branches change, called at each exit."""
        changed = sorted(
            {
                n.id
                for st in node.body + node.orelse
                for n in ast.walk(st)
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
            }
        )
        every_exit = [*exits[0], *exits[1]]
        params: list[tuple[str, str]] = []
        rest_env = dict(env)
        for name in changed:
            rest_env.pop(name, None)  # differs per path; unbound unless a parameter
            types_seen = {e[name][1] for e in every_exit if name in e}
            if all(name in e for e in every_exit) and len(types_seen) == 1:
                params.append((name, types_seen.pop()))
        k = self.fresh("k")
        binders = []
        for name, typ in params:
            var = self.fresh(name)
            binders.append(f"({var} : {'Int' if typ == INT else 'Bool'})")
            rest_env[name] = (var, INT) if typ == INT else (f"({var} = true)", PROP)
        body = self.block(fn, rest, rest_env, wrap, end)
        k_def = (
            f"let {k} := fun {' '.join(binders)} => {body};" if params else f"let {k} := {body};"
        )

        def call_k(after: _Env) -> str:
            args = [after[n][0] if t == INT else f"(decide {after[n][0]})" for n, t in params]
            return f"({k} {' '.join(args)})" if args else k

        yes = self.block(fn, node.body, env, wrap, call_k)
        no = self.block(fn, node.orelse, env, wrap, call_k)
        return f"({k_def} (if {cond} then {yes} else {no}))"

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
            with self.mode(ok=False):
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

    def ok(self, fn: _Function, node: ast.expr, env: _Env) -> str | None:
        """When evaluating `node` raises no exception, as a Lean Prop; None
        when it never raises. Follows Python's evaluation order and
        short-circuiting: `b` in `a and b` is evaluated only if `a` holds."""
        match node:
            case ast.UnaryOp(operand=a):
                return self.ok(fn, a, env)
            case ast.BinOp(left=l, right=r) if _partial_op(node):
                divisor = self.expect(fn, r, env, INT)
                return _conj(self.ok(fn, l, env), self.ok(fn, r, env), f"({divisor} ≠ 0)")
            case ast.BinOp(left=l, right=r):
                return _conj(self.ok(fn, l, env), self.ok(fn, r, env))
            case ast.BoolOp(op=op, values=values):
                acc = self.ok(fn, values[-1], env)
                for v in reversed(values[:-1]):
                    if acc is not None:
                        p = self.expect(fn, v, env, PROP)
                        acc = f"({p} → {acc})" if isinstance(op, ast.And) else f"(¬{p} → {acc})"
                    acc = _conj(self.ok(fn, v, env), acc)
                return acc
            case ast.Compare(left=left, ops=ops, comparators=comparators):
                # `a < b < c` evaluates `c` only if `a < b` holds.
                values = [left, *comparators]
                acc = None
                for i in range(len(ops), 0, -1):
                    if acc is not None:
                        a = self.expect(fn, values[i - 1], env, INT)
                        b = self.expect(fn, values[i], env, INT)
                        acc = f"(({a} {_COMPARE[type(ops[i - 1])]} {b}) → {acc})"
                    acc = _conj(self.ok(fn, values[i], env), acc)
                return _conj(self.ok(fn, left, env), acc)
            case ast.IfExp(test=test, body=body, orelse=orelse):
                yes, no = self.ok(fn, body, env), self.ok(fn, orelse, env)
                branch = None
                if yes is not None or no is not None:
                    cond = self.expect(fn, test, env, PROP)
                    branch = f"(if {cond} then {yes or 'True'} else {no or 'True'})"
                return _conj(self.ok(fn, test, env), branch)
            case ast.Call(func=ast.Name(id=name), args=args):
                # Every argument is evaluated, `implies`'s included.
                parts = [self.ok(fn, a, env) for a in args]
                callee = self.resolve(fn, node, name)
                if isinstance(callee, types.FunctionType) and callee is not implies:
                    f = self.function(callee)
                    if self.partial(f):
                        self.expr(fn, node, env)  # defines `f` and `«f'ok»`
                        codes = [
                            self.expect(fn, a, env, INT)
                            if t == INT
                            else f"(decide {self.expect(fn, a, env, PROP)})"
                            for a, (_, t) in zip(args, f.params)
                        ]
                        call = " ".join([lean_name(f"{f.name}'ok"), *codes])
                        parts.append(f"(({call}) = true)")
                return _conj(*parts)
        return None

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
                return self.constant(fn, node, name)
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
            case ast.BinOp(left=l, op=ast.FloorDiv() | ast.Mod() as op, right=r):
                # Python floors; `Int.fdiv`/`Int.fmod` floor too. Python raises on
                # a zero divisor, which `ok` makes the proof rule out.
                lhs, rhs = self.expect(fn, l, env, INT), self.expect(fn, r, env, INT)
                name = "Int.fdiv" if isinstance(op, ast.FloorDiv) else "Int.fmod"
                return f"({name} {lhs} {rhs})", INT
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
        codes = []
        for a, (_, typ) in zip(args, f.params):
            code = self.expect(fn, a, env, typ)
            codes.append(code if typ == INT else f"(decide {code})")
        self.called_target |= callee is self.target
        self.define(f)
        call = " ".join([lean_name(f.name), *codes])
        call = f"({call})" if codes else call
        return (call, INT) if f.returns == INT else (f"({call} = true)", PROP)

    def constant(self, fn: _Function, node: ast.AST, name: str) -> tuple[str, str]:
        """A module-level `NAME: Final = <int or bool literal>`, as its value.

        Python reads globals when the function runs; `Final` is the promise
        that the value seen now is the value then."""
        g = fn.obj.__globals__
        literal = _final_constants(fn.obj.__code__.co_filename).get(name, _MISSING)
        if name in fn.obj.__code__.co_freevars or literal is _MISSING:
            raise self.fail(
                fn,
                node,
                "only parameters, local variables and `Final` module constants can be used",
            )
        value = g.get(name, _MISSING)
        if type(value) is not type(literal) or value != literal:
            raise self.fail(fn, node, f"`{name}` is `Final`, but has been reassigned")
        if isinstance(value, bool):
            return ("True" if value else "False"), PROP
        return f"({value} : Int)", INT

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


_MISSING = object()


def _final_constants(filename: str) -> dict[str, int]:
    """Module-level `NAME: Final = <int or bool literal>` in a source file."""
    return _parse_finals("".join(linecache.getlines(filename)))


@functools.lru_cache(maxsize=64)
def _parse_finals(source: str) -> dict[str, int]:
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return {}
    finals: dict[str, int] = {}
    for s in tree.body:
        match s:
            case ast.AnnAssign(target=ast.Name(id=name), annotation=ann, value=value) if (
                value is not None and _is_final(ann)
            ):
                try:
                    literal = ast.literal_eval(value)
                except ValueError:
                    continue
                if isinstance(literal, int):
                    finals[name] = literal
    # A name that is also assigned elsewhere at module level, or declared
    # `global` in a function, is not constant whatever its annotation says.
    for n in ast.walk(tree):
        if isinstance(n, ast.Global):
            for name in n.names:
                finals.pop(name, None)
    for s in tree.body:
        if isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.AnnAssign)):
            continue
        for n in ast.walk(s):
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                finals.pop(n.id, None)
    return finals


def _is_final(annotation: ast.expr) -> bool:
    if isinstance(annotation, ast.Subscript):  # Final[int]
        annotation = annotation.value
    match annotation:
        case ast.Name(id="Final") | ast.Attribute(attr="Final"):
            return True
    return False


def _param_env(params: tuple[tuple[str, str], ...]) -> _Env:
    """What each parameter's Python name refers to in Lean; `bool`s are Lean `Bool`s."""
    return {
        p: (lean_name(p), INT) if t == INT else (f"({lean_name(p)} = true)", PROP)
        for p, t in params
    }


def _binders(params: tuple[tuple[str, str], ...]) -> str:
    return " ".join(f"({lean_name(p)} : {'Int' if t == INT else 'Bool'})" for p, t in params)


def translate(func: types.FunctionType, theorem: types.FunctionType, tactic: str | None) -> Program:
    """Build the Lean program stating that `theorem` holds for all arguments."""
    tr = _Translator(func)
    thm = tr.function(theorem)
    if thm.returns != PROP:
        raise Unsupported(f"{thm.origin}: a theorem must return `bool`")
    statement = tr.translate(thm, _param_env(thm.params))
    if tr.partial(thm):
        # The theorem also claims that evaluating it raises nothing.
        with tr.mode(ok=True):
            ok = tr.translate(thm, _param_env(thm.params))
        statement = f"(({ok}) = true ∧ {statement})"
    if not tr.called_target:
        raise Unsupported(f"{thm.origin}: the theorem never calls {func.__name__}")

    defs = tr.def_names
    if tactic is None:
        tactic = f"grind [{', '.join(defs)}]" if defs else "grind"
    head = f"theorem {lean_name(thm.name)} :"
    if thm.params:
        head += f" ∀ {_binders(thm.params)}, {statement} := by\n"
        head += f"  intro {' '.join(lean_name(p) for p, _ in thm.params)}\n"
    else:
        head += f" {statement} := by\n"
    # Cleaned like a docstring, so a triple-quoted tactic can start on the
    # line of its opening quotes and be indented with the code around it.
    proof = textwrap.indent(inspect.cleandoc(tactic), "  ")

    program = Program(thm.name, thm.origin, list(tr.defs.values()), thm.params)
    program.declarations.append(Declaration(thm.origin, f"{head}{proof}\n"))
    return program
