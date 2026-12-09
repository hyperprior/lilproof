"""The `@prove` decorator, proof records and counterexample search."""

from __future__ import annotations

import atexit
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
from collections.abc import Callable
from pathlib import Path
from typing import TypeVar

from . import _lean
from ._translate import (
    FRAC,
    HEADER_MODULE,
    HEADER_SOURCE,
    INT,
    LIST,
    OPT,
    PROP,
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
    func: Callable[..., int | bool], theorem: Callable[..., bool], *, tactic: str | None = None
) -> str:
    """The Lean source `@prove(theorem, tactic=tactic)` checks for `func`, as one
    file (the header it imports inlined)."""
    _require_theorem(theorem)
    return translate(func, theorem, tactic).standalone


def prove(theorem: Callable[..., bool], *, tactic: str | None = None) -> Callable[[F], F]:
    """Have Lean prove that `theorem`, a function decorated with `@theorem`,
    returns True for every argument.

    Both functions, and every function they call, are translated to Lean when
    the decorator runs. The decorated function is returned unchanged.
    `tactic` replaces the default proof, `grind` told to unfold every
    translated `int` function. Its indentation is cleaned like a docstring's.

    A proof is recorded in a `.lilproof/` directory beside the module, and
    reused while the generated Lean is unchanged, so only whoever changes a
    proof needs Lean. With `LILPROOF=check` (for CI) every proof is rerun in
    Lean and must also be recorded. With `LILPROOF=prune`, records no proof
    used are deleted when the interpreter exits.
    """
    _require_theorem(theorem)

    def decorator(func: F) -> F:
        program = translate(func, theorem, tactic)
        _check(program, func, theorem)
        return func

    return decorator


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


def _check(program: Program, func: types.FunctionType, theorem: types.FunctionType) -> None:
    mode = os.environ.get("LILPROOF")
    if mode not in ("check", "prune"):
        _prove_or_reuse(program, func, theorem, check=False)
        return
    try:
        record = _prove_or_reuse(program, func, theorem, check=mode == "check")
    except BaseException:
        _usage.failed = True
        raise
    _usage.used.add(record.resolve())
    _usage.modules.add((record.parent.resolve(), _module(func).stem))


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
                "run without LILPROOF=check and commit the record",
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


class _Usage:
    """What `LILPROOF=check` and `LILPROOF=prune` saw in this process."""

    def __init__(self) -> None:
        self.used: set[Path] = set()  # resolved paths of every record used or written
        self.modules: set[tuple[Path, str]] = set()  # (record directory, module stem)
        self.failed = False  # a proof failed, so some records may not have been reached


_usage = _Usage()


def _report_unused() -> None:
    """At exit, the records of modules that ran proofs in this process that no
    proof used: `LILPROOF=prune` deletes them, `LILPROOF=check` lists them.

    Only those modules' records are considered, so a process proving one
    module never touches the records of another sharing the directory."""
    mode = os.environ.get("LILPROOF")
    used, modules, failed = _usage.used, _usage.modules, _usage.failed
    _usage.__init__()
    if mode not in ("check", "prune") or not used:
        return
    if failed:
        if mode == "prune":
            print("lilproof: a proof failed, so no records were pruned", file=sys.stderr)
        return
    unused = sorted(
        p
        for directory, module in modules
        for p in directory.glob(f"{module}.*.lean")
        if p.resolve() not in used
    )
    if mode == "prune":
        for p in unused:
            p.unlink()
            print(f"lilproof: deleted unused record {p}", file=sys.stderr)
    elif unused:
        print(
            "lilproof: records no proof used (delete them, or rerun with LILPROOF=prune):",
            *unused,
            sep="\n  ",
            file=sys.stderr,
        )


atexit.register(_report_unused)


def _failure(
    program: Program, result: _lean.Result, func: types.FunctionType, theorem: types.FunctionType
) -> ProofError:
    found = None
    if result.errors:
        found = _counterexample(program, func, theorem)
    if found is not None:
        # Python itself shows the theorem is false; Lean's goal dump adds nothing.
        args, outcome = found
        call = ", ".join(f"{k}={v!r}" for k, v in args.items())
        message = f"{program.origin}: false: {theorem.__name__}({call}) {outcome}"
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
        return _combinations([_probes(t) for _, t in typ.fields])
    if isinstance(typ, _TupleOf):
        return _combinations([_probes(t) for t in typ.items])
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


def _combinations(pools: list[tuple[object, ...]]) -> tuple[tuple[object, ...], ...]:
    """Each pool's probes side by side with the others', then random combinations."""
    longest = max(map(len, pools), default=1)
    combos = [tuple(p[i % len(p)] for p in pools) for i in range(longest)]
    rng = random.Random(0)
    combos += [tuple(rng.choice(p) for p in pools) for _ in range(_SAMPLES)]
    return tuple(combos)


def _fresh(probe: object, typ: str) -> object:
    """The Python value of a probe of `typ`, with new lists."""
    if isinstance(typ, _ListOf):
        return [_fresh(x, typ.elem) for x in probe]
    if isinstance(typ, _TupleOf):
        return tuple(_fresh(x, t) for x, t in zip(probe, typ.items))
    if isinstance(typ, _Record):
        fields = {n: _fresh(x, t) for x, (n, t) in zip(probe, typ.fields)}
        return typ.cls(**fields)
    return probe


def _counterexample(
    program: Program, func: types.FunctionType, theorem: types.FunctionType
) -> tuple[dict[str, int | bool], str] | None:
    """Run the theorem in Python on sample inputs, looking for one where it
    returns False or raises; the inputs and what happened."""
    names = [p for p, _ in program.params]
    probes = [_probes(t) for _, t in program.params]
    runnable = _bind(theorem, func)
    if math.prod(len(p) for p in probes) <= _BUDGET:
        inputs = itertools.product(*probes)
    else:
        rng = random.Random(0)
        wide = [*_INT_PROBES, *range(-1000, 1001)]
        pools = [wide if p is _INT_PROBES else p for p in probes]
        inputs = (tuple(rng.choice(pool) for pool in pools) for _ in range(_BUDGET))
    for args in inputs:
        args = tuple(_fresh(a, t) for a, (_, t) in zip(args, program.params))
        try:
            holds = runnable(*args)
        except (ZeroDivisionError, IndexError, ValueError, TypeError, AssertionError) as e:
            return dict(zip(names, args)), f"raises {type(e).__name__}"
        except Exception:  # noqa: BLE001
            # The translated subset raises nothing else, so this is an
            # environment problem (say, a helper not bound yet): give up.
            return None
        if not holds:
            return dict(zip(names, args)), "returns False"
    return None


def _bind(theorem: types.FunctionType, func: types.FunctionType) -> types.FunctionType:
    """`theorem`, with the not-yet-bound name of `func` pointing at `func`."""
    name = func.__name__
    closure = theorem.__closure__
    if name in theorem.__code__.co_freevars:
        cells = list(closure)
        cells[theorem.__code__.co_freevars.index(name)] = types.CellType(func)
        closure = tuple(cells)
    return types.FunctionType(
        theorem.__code__, {**theorem.__globals__, name: func}, theorem.__name__, None, closure
    )
