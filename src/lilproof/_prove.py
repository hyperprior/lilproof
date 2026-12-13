"""`@theorem`, `@prove` and `@requires`, proving registered proofs, proof records and
counterexample search."""

from __future__ import annotations

import dataclasses
import fractions
import functools
import hashlib
import inspect
import itertools
import math
import os
import random
import re
import sys
import types
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import TypeVar

from . import _lean
from ._translate import (
    ARRAY,
    FRAC,
    HEADER_MODULE,
    HEADER_SOURCE,
    INT,
    LIST,
    OPT,
    PROP,
    SHAPE,
    STR,
    Program,
    _ListOf,
    _origin,
    _Record,
    _TupleOf,
    translate,
)

F = TypeVar("F", bound=Callable[..., object])


class ProofError(Exception):
    """Lean did not prove the theorem, or the proof is not trusted."""

    def __init__(
        self,
        message: str,
        *,
        program: Program,
        lean_output: str = "",
        counterexample: dict[str, int] | None = None,
    ):
        super().__init__(message)
        self.lean_source = program.standalone
        self.lean_output = lean_output
        self.counterexample = counterexample


_THEOREM_PARAMS = (inspect.Parameter.POSITIONAL_ONLY, inspect.Parameter.POSITIONAL_OR_KEYWORD)


def theorem(func: F) -> F:
    """Mark `func` as a theorem: a claim that it returns True for every argument,
    which `@prove(func)` has Lean prove about the function it decorates.

    A theorem is a plain function whose parameters are all annotated (no
    defaults, `*args`, `**kwargs` or keyword-only ones) and whose return is
    annotated `bool`. `prove` and `to_lean` accept only theorems.
    """
    if not isinstance(func, types.FunctionType) or func.__name__ == "<lambda>":
        raise TypeError(f"@theorem decorates a function defined with `def`, not {func!r}")
    where = _origin(func)
    if inspect.iscoroutinefunction(func) or inspect.isgeneratorfunction(func):
        raise TypeError(
            f"{where}: a theorem must be a plain function, not a coroutine or generator"
        )
    signature = inspect.signature(func)
    for p in signature.parameters.values():
        if p.kind not in _THEOREM_PARAMS or p.default is not p.empty:
            raise TypeError(f"{where}: theorem parameter `{p}` must be a plain positional one")
        if p.annotation is p.empty:
            raise TypeError(f"{where}: theorem parameter `{p.name}` must be annotated")
    if signature.return_annotation not in (bool, "bool"):
        raise TypeError(f"{where}: a theorem must be annotated `-> bool`")
    func.__lilproof_theorem__ = True
    return func


def _require_theorem(func: Callable[..., bool]) -> None:
    if not getattr(func, "__lilproof_theorem__", False):
        name = getattr(func, "__qualname__", repr(func))
        raise TypeError(f"`{name}` is not a theorem: decorate it with @theorem")


def to_lean(
    func: Callable[..., int | bool],
    theorem: Callable[..., bool],
    *,
    tactic: str | None = None,
    using: Sequence[Callable[..., bool]] = (),
) -> str:
    """The Lean source `@prove(theorem, tactic=tactic, using=using)` checks for
    `func`, as one file (the header it imports inlined)."""
    for t in (theorem, *using):
        _require_theorem(t)
    return translate(func, theorem, tactic, tuple(using)).standalone


@dataclasses.dataclass(frozen=True)
class Proof:
    """A `@prove(theorem, tactic=tactic, using=lemmas)` on `func`, proved by
    `lilproof check`."""

    func: Callable[..., object]
    theorem: Callable[..., bool]
    tactic: str | None
    lemmas: tuple[Callable[..., bool], ...] = ()


# Every `@prove` this process has run, in order.
_registry: list[Proof] = []


def prove(
    theorem: Callable[..., bool],
    *,
    tactic: str | None = None,
    using: Sequence[Callable[..., bool]] = (),
) -> Callable[[F], F]:
    """Claim that `theorem`, a function decorated with `@theorem`, returns True for
    every argument; `lilproof check` has Lean prove it.

    At runtime this only registers the claim: the decorated function is
    returned unchanged, and nothing is translated, proved or read from disk.
    `tactic` replaces the default proof, `grind` told to unfold every translated
    function. Its indentation is cleaned like a docstring's.

    `using` lists other theorems, lemmas, proved first (in order, each with the
    default proof) and then available to this proof: a general fact the theorem
    is a case of, or a stronger statement whose induction goes through.
    """
    for t in (theorem, *using):
        _require_theorem(t)

    def decorator(func: F) -> F:
        proof = Proof(func, theorem, tactic, tuple(using))
        if proof not in _registry:
            _registry.append(proof)
        return func

    return decorator


def registered() -> list[Proof]:
    """Every proof registered so far, in order."""
    return list(_registry)


def check(func: Callable[..., object], *theorems: Callable[..., bool]) -> None:
    """Prove now what `@prove` claims about `func` (only `theorems`, if given), as
    `lilproof check` does: reuse a matching record, else run Lean and record the
    proof. Raises `ProofError` for the first failure, `Unsupported` for code
    outside the translatable subset."""
    target = inspect.unwrap(func)
    proofs = [
        p
        for p in _registry
        if inspect.unwrap(p.func) is target and (not theorems or p.theorem in theorems)
    ]
    if not proofs:
        name = getattr(func, "__qualname__", repr(func))
        raise ValueError(f"no @prove registered for {name} with those theorems")
    for p in proofs:
        run(p, frozen=False)


def run(proof: Proof, *, frozen: bool) -> Path:
    """Prove `proof`, reusing its record, or always running Lean when `frozen`
    (then the proof must also be recorded). Returns the record's path."""
    program = translate(proof.func, proof.theorem, proof.tactic, proof.lemmas)
    return _prove_or_reuse(program, proof.func, proof.theorem, check=frozen)


class PreconditionError(ValueError):
    """A function decorated with `requires` was called on inputs its predicate rejects."""


def requires(predicate: Callable[..., bool]) -> Callable[[F], F]:
    """Check `predicate` on every call's arguments, raising PreconditionError when it
    is False: a theorem `implies(predicate(...), ...)` assumes it; this enforces it.

    `predicate` takes the function's parameters and returns `bool`. Proofs of
    code that calls the function account for the check: such a call raises
    unless the predicate holds, so a theorem about it must show it does.
    """

    def decorator(func: F) -> F:
        @functools.wraps(func)
        def checked(*args: object) -> object:
            if not predicate(*args):
                call = f"{func.__qualname__}({', '.join(map(repr, args))})"
                raise PreconditionError(f"{call} does not satisfy {predicate.__qualname__}")
            return func(*args)

        checked.__lilproof_requires__ = predicate
        return checked  # type: ignore[return-value]

    return decorator


def _prove_or_reuse(
    program: Program, func: types.FunctionType, theorem: types.FunctionType, *, check: bool
) -> Path:
    """Reuse the record, or run Lean (always when `check`); returns the record's path."""
    source = program.source
    record = _record_path(func, theorem, source)
    stored = _read_record(record)
    recorded = stored is not None and stored[1] == source
    if recorded and not check:
        return record

    module_dir = _module(func).parent
    try:
        result = _lean.run(
            source, module_dir if module_dir.is_dir() else None, {HEADER_MODULE: HEADER_SOURCE}
        )
    except _lean.LeanNotFound as e:
        raise _lean.LeanNotFound(f"{program.origin}: no recorded proof, and {e}") from None
    if not result.ok:
        error = _failure(program, result, func, theorem)
        note = _version_note(record, source, result.version)
        if note is not None:
            lines = str(error).split("\n")
            lines.insert(1, f"{program.origin}: {note}")
            error = ProofError(
                "\n".join(lines),
                program=program,
                lean_output=error.lean_output,
                counterexample=error.counterexample,
            )
        raise error
    if check:
        if not recorded:
            raise ProofError(
                f"{program.origin}: proved, but the proof is not recorded in {record.parent}; "
                "run `lilproof check` without --frozen and commit the record",
                program=program,
            )
        return record
    _write_record(record, source, result.version)
    return record


def _module(func: types.FunctionType) -> Path:
    """The file `func` is defined in (inside any `requires` wrapper)."""
    return Path(inspect.unwrap(func).__code__.co_filename)


def _record_path(func: types.FunctionType, theorem: types.FunctionType, source: str) -> Path:
    module = _module(func)
    directory = Path(os.environ.get("LILPROOF_DIR") or module.parent / ".lilproof")
    digest = hashlib.sha256(source.encode()).hexdigest()[:16]
    return directory / f"{_record_stem(module, func, theorem)}.{digest}.lean"


def _record_stem(module: Path, func: types.FunctionType, theorem: types.FunctionType) -> str:
    name = f"{module.stem}.{func.__qualname__}.{theorem.__qualname__}"
    return re.sub(r"[^\w.-]", "_", name)


# A record is this header, then exactly the generated source its name hashes.
# Records written before the header existed are the bare source.
_HEADER = "-- lilproof: checked with Lean {}\n"
_HEADER_PATTERN = re.compile(r"-- lilproof: checked with Lean (\S+)\n")


def _read_record(record: Path) -> tuple[str | None, str] | None:
    """The Lean version that checked a record (None if not noted) and its source."""
    try:
        text = record.read_text(encoding="utf-8")
    except OSError:
        return None
    header = _HEADER_PATTERN.match(text)
    if header is None:
        return None, text
    return header[1], text[header.end() :]


def _same_stem(record: Path) -> list[Path]:
    """Every record of the same function and theorem, `record` included if it exists."""
    stem = record.name.rsplit(".", 2)[0]
    return [p for p in record.parent.glob(f"{stem}.*.lean") if p.name.rsplit(".", 2)[0] == stem]


def _write_record(record: Path, source: str, version: str) -> None:
    try:
        record.parent.mkdir(parents=True, exist_ok=True)
        for old in _same_stem(record):
            old.unlink()
        record.write_text(_HEADER.format(version) + source, encoding="utf-8")
    except OSError:
        pass  # A read-only install still runs; it just proves again next time.


def _version_note(record: Path, source: str, version: str) -> str | None:
    """Lean `version` rejected the proof: say if another Lean release recorded it."""
    for old in sorted(_same_stem(record), key=lambda p: p != record):
        stored = _read_record(old)
        if stored is None or stored[0] in (None, version):
            continue
        if old == record and stored[1] == source:
            return f"recorded with Lean {stored[0]}; Lean {version} rejects it"
        return (
            f"an earlier version of this proof was recorded with Lean {stored[0]}; "
            f"this is Lean {version}"
        )
    return None


def unused_records(proved: list[tuple[Proof, Path]]) -> list[Path]:
    """The records no proof used, among those of the modules whose proofs were
    checked: `(proof, record)` pairs. Only those modules' records are considered,
    so checking one module never touches another's in a shared directory."""
    used = {record.resolve() for _, record in proved}
    modules = {(record.parent, _module(p.func).stem) for p, record in proved}
    return sorted(
        p
        for directory, module in modules
        for p in directory.glob(f"{module}.*.lean")
        if p.resolve() not in used
    )


def _failure(
    program: Program, result: _lean.Result, func: types.FunctionType, theorem: types.FunctionType
) -> ProofError:
    found, false = None, theorem
    if result.errors:
        # A lemma Lean rejected may be the false one: try those first.
        failed = {id(program.declaration_of_line(m.line)) for m in result.errors}
        candidates = [(t, p) for t, p, d in program.lemmas if id(d) in failed]
        for t, params in [*candidates, (theorem, program.params)]:
            found = _counterexample(params, func, t, arrays="«lilproof'fits»" in program.source)
            if found is not None:
                false = t
                break
    if found is not None:
        # Python itself shows the theorem is false; Lean's goal dump adds nothing.
        args, outcome = found
        call = ", ".join(f"{k}={v!r}" for k, v in args.items())
        where = _origin(false) if false is not theorem else program.origin
        message = f"{where}: false: {false.__name__}({call}) {outcome}"
    elif result.errors:
        recursive = (program.declaration_of_line(m.line) for m in result.errors)
        looping = sorted({str(d.origin) for d in recursive if d and "\ndecreasing_by" in d.text})
        lines = [
            f"{origin}: Lean could not prove that it terminates: each call it makes to itself "
            "must pass a smaller argument (nearer 0, or a shorter list) on the path to that call"
            for origin in looping
        ] or [
            (
                f"{program.origin}: Lean could not prove {theorem.__name__}, and no "
                "counterexample was found; pass tactic= to guide the proof"
            )
        ]
        lines += [f"{program.origin_of_line(m.line)}: Lean: {m.text}" for m in result.errors]
        lines.append("--- generated Lean ---\n" + program.source)
        message = "\n".join(lines)
    elif result.untrusted_axioms:
        axioms = ", ".join(sorted(result.untrusted_axioms))
        message = (
            f"{program.origin}: the proof relies on axioms Lean's kernel did not check: {axioms}"
        )
    else:
        message = f"{program.origin}: Lean failed (exit {result.returncode})\n{result.output}"
    return ProofError(
        message,
        program=program,
        lean_output=result.output,
        counterexample=found[0] if found else None,
    )


_INT_PROBES = (0, 1, -1, 2, -2, 3, -3, 7, -7, 10, -10, 100, -100)
_BOOL_PROBES = (False, True)
_LIST_PROBES = ((), (0,), (1,), (-1,), (2, -3), (-2, -2), (3, 1, 2), (0, 5, -5, 1))
_OPTIONAL_PROBES = (None, 0, 1, -1, 2, -2, 7, -7)
_SMALL_INT_PROBES = (0, 1, -1, 2, 3, -2, 4)
_SHAPE_PROBES = ((), (0,), (1,), (3,), (2, 3), (3, 2), (1, 3), (2, 2), (0, 3), (2, 1, 3), (2, 3, 4))
_FRACTION_PROBES = tuple(
    fractions.Fraction(n, d)
    for n, d in ((0, 1), (1, 1), (-1, 1), (1, 2), (-1, 2), (3, 2), (-3, 2), (2, 1), (1, 3), (-7, 4))
)
_STR_PROBES = ("", "a", "b", "ab", "ba", "aa", "abc", " ", "A", "é")
_SAMPLES = 24
_BUDGET = 20_000


def _probes(typ: str) -> tuple[object, ...]:
    """Sample values of `typ`. Lists are tuples here, so a probe can be reused;
    `_fresh` turns one into the value passed."""
    if isinstance(typ, _Record):
        ordinary = [_probes(t) for _, t in typ.fields]
        if not typ.constraints:
            return _combinations(ordinary)
        edges = [_boundaries(typ, n, pool) for (n, _), pool in zip(typ.fields, ordinary)]
        # Try boundaries together before mixing in ordinary probes. Their offsets
        # in the full pools differ, so even the shortest valid model can be missed.
        rows = _aligned([edge or pool[:1] for edge, pool in zip(edges, ordinary)])
        return tuple(rows) + _combinations([p + e for p, e in zip(ordinary, edges)])
    if isinstance(typ, _TupleOf):
        return _combinations([_probes(t) for t in typ.items])
    if typ in (ARRAY, SHAPE):  # arrays are built from these shapes
        return _SHAPE_PROBES
    if isinstance(typ, _ListOf) and typ != LIST:
        # Every element alone, then a few longer lists, repeats included.
        items = _probes(typ.elem)
        return ((), *((x,) for x in items), (items[0], items[0]), items[1:4], items[-3:])
    return {
        INT: _INT_PROBES,
        LIST: _LIST_PROBES,
        OPT: _OPTIONAL_PROBES,
        PROP: _BOOL_PROBES,
        FRAC: _FRACTION_PROBES,
        STR: _STR_PROBES,
    }[typ]


def _boundaries(rec: _Record, name: str, ordinary: tuple[object, ...]) -> tuple[object, ...]:
    """Probes of field `name` at its constraints' edges, where a theorem that
    leans on a constraint is most often false: `0` and `1` for `ge=0`, a
    `Literal`'s values, the shortest string or list allowed."""
    out: list[object] = []
    for field, kind, v in rec.constraints:
        if field != name:
            continue
        if kind == "in":
            out += v
        elif kind == "min_len":
            # Repeat a singleton of the right type, including for lists of models.
            # _fresh constructs a separate value for each element.
            single = next(p for p in ordinary if len(p) == 1)
            out.append(single * v)
        elif kind in ("ge", "le"):
            out += [v, v + 1 if kind == "ge" else v - 1]
        elif kind in ("gt", "lt"):
            out.append(v + 1 if kind == "gt" else v - 1)
    if dict(rec.fields)[name] == FRAC:  # a strict model takes no int for a Fraction
        out = [fractions.Fraction(x) for x in out]
    return tuple(out)


def _aligned(pools: list[tuple[object, ...]]) -> list[tuple[object, ...]]:
    """Each pool's probes side by side, cycling shorter pools."""
    longest = max(map(len, pools), default=1)
    return [tuple(p[i % len(p)] for p in pools) for i in range(longest)]


def _combinations(pools: list[tuple[object, ...]]) -> tuple[tuple[object, ...], ...]:
    """Each pool's probes side by side with the others', then random combinations."""
    combos = _aligned(pools)
    rng = random.Random(0)
    combos += [tuple(rng.choice(p) for p in pools) for _ in range(_SAMPLES)]
    return tuple(combos)


def _fresh(probe: object, typ: str) -> object:
    """The Python value of a probe of `typ`, with new lists."""
    if typ == ARRAY:
        return sys.modules["numpy"].zeros(probe)
    if typ == SHAPE:
        return tuple(probe)
    if isinstance(typ, _ListOf):
        return [_fresh(x, typ.elem) for x in probe]
    if isinstance(typ, _TupleOf):
        return tuple(_fresh(x, t) for x, t in zip(probe, typ.items))
    if isinstance(typ, _Record):
        fields = {n: _fresh(x, t) for x, (n, t) in zip(probe, typ.fields)}
        return typ.cls(**fields)
    return probe


def _counterexample(
    params: tuple[tuple[str, str], ...],
    func: types.FunctionType,
    theorem: types.FunctionType,
    *,
    arrays: bool = False,
) -> tuple[dict[str, int | bool], str] | None:
    """Run the theorem, whose parameters are `params`, in Python on sample inputs,
    looking for one where it returns False or raises; the inputs and what happened.
    With `arrays` (NumPy builds arrays from the ints) ints stay small: an array's
    size is the product of its dimensions."""
    names = [p for p, _ in params]
    probes = [_SMALL_INT_PROBES if arrays and t == INT else _probes(t) for _, t in params]
    runnable = _bind(theorem, func)
    if math.prod(len(p) for p in probes) <= _BUDGET or arrays:
        inputs = itertools.islice(itertools.product(*probes), _BUDGET)
    else:
        rng = random.Random(0)
        wide = [*_INT_PROBES, *range(-1000, 1001)]
        pools = [wide if p is _INT_PROBES else p for p in probes]
        inputs = (tuple(rng.choice(pool) for pool in pools) for _ in range(_BUDGET))
    for args in inputs:
        try:
            args = tuple(_fresh(a, t) for a, (_, t) in zip(args, params))
        except ValueError:  # pydantic's ValidationError: no model has these fields
            continue
        try:
            holds = runnable(*args)
        except (ZeroDivisionError, IndexError, ValueError, TypeError, AssertionError) as e:
            return dict(zip(names, args)), f"raises {type(e).__name__}"
        except MemoryError:  # an array too large to try
            continue
        except Exception:  # noqa: BLE001
            # The translated subset raises nothing else, so this is an
            # environment problem (say, a helper not bound yet): give up.
            return None
        if not holds:
            return dict(zip(names, args)), "returns False"
    return None


def _bind(theorem: types.FunctionType, func: types.FunctionType) -> types.FunctionType:
    """`theorem`, with the name of `func` pointing at `func` where it is not bound to
    it yet. A binding to `func` wrapped (by `@requires`) is kept: calls go through it,
    as they do at runtime."""
    name, target = func.__name__, inspect.unwrap(func)

    def binds(cell_or_globals: object) -> bool:
        try:
            value = (
                cell_or_globals.cell_contents
                if isinstance(cell_or_globals, types.CellType)
                else cell_or_globals[name]
            )
        except (ValueError, KeyError):  # an empty cell, or not bound yet
            return False
        return inspect.unwrap(value) is target

    closure = theorem.__closure__
    if name in theorem.__code__.co_freevars:
        i = theorem.__code__.co_freevars.index(name)
        if not binds(closure[i]):
            closure = (*closure[:i], types.CellType(func), *closure[i + 1 :])
    namespace = theorem.__globals__
    if not binds(namespace):
        namespace = {**namespace, name: func}
    return types.FunctionType(theorem.__code__, namespace, theorem.__name__, None, closure)
