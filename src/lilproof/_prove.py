"""The `@prove` decorator, proof records and counterexample search."""

from __future__ import annotations

import hashlib
import itertools
import os
import random
import re
import types
from collections.abc import Callable
from pathlib import Path
from typing import TypeVar

from . import _lean
from ._translate import Program, translate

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
        self.lean_source = program.source
        self.lean_output = lean_output
        self.counterexample = counterexample


def to_lean(
    func: Callable[..., int | bool], theorem: Callable[..., bool], *, tactic: str | None = None
) -> str:
    """The Lean source `@prove(theorem, tactic=tactic)` checks for `func`."""
    return translate(func, theorem, tactic).source


def prove(theorem: Callable[..., bool], *, tactic: str | None = None) -> Callable[[F], F]:
    """Have Lean prove that `theorem` returns True for every int argument.

    Both functions, and every function they call, are translated to Lean when
    the decorator runs. The decorated function is returned unchanged.
    `tactic` replaces the default proof, `grind` told to unfold every
    translated `int` function. Its indentation is cleaned like a docstring's.

    A proof is recorded in a `.lilproof/` directory beside the module, and
    reused while the generated Lean is unchanged, so only whoever changes a
    proof needs Lean. With `LILPROOF=check` (for CI) every proof is rerun in
    Lean and must also be recorded.
    """

    def decorator(func: F) -> F:
        program = translate(func, theorem, tactic)
        _check(program, func, theorem)
        return func

    return decorator


def _check(program: Program, func: types.FunctionType, theorem: types.FunctionType) -> None:
    source = program.source
    record = _record_path(func, theorem, source)
    recorded = record.is_file() and record.read_text(encoding="utf-8") == source
    check_mode = os.environ.get("LILPROOF") == "check"
    if recorded and not check_mode:
        return

    try:
        result = _lean.run(source)
    except _lean.LeanNotFound as e:
        raise _lean.LeanNotFound(f"{program.origin}: no recorded proof, and {e}") from None
    if not result.ok:
        raise _failure(program, result, func, theorem)
    if check_mode:
        if not recorded:
            raise ProofError(
                f"{program.origin}: proved, but the proof is not recorded in {record.parent}; "
                "run without LILPROOF=check and commit the record",
                program=program,
            )
        return
    _write_record(record, source)


def _record_path(func: types.FunctionType, theorem: types.FunctionType, source: str) -> Path:
    module = Path(func.__code__.co_filename)
    directory = Path(os.environ.get("LILPROOF_DIR") or module.parent / ".lilproof")
    digest = hashlib.sha256(source.encode()).hexdigest()[:16]
    return directory / f"{_record_stem(module, func, theorem)}.{digest}.lean"


def _record_stem(module: Path, func: types.FunctionType, theorem: types.FunctionType) -> str:
    name = f"{module.stem}.{func.__qualname__}.{theorem.__qualname__}"
    return re.sub(r"[^\w.-]", "_", name)


def _write_record(record: Path, source: str) -> None:
    stem = record.name.rsplit(".", 2)[0]
    try:
        record.parent.mkdir(parents=True, exist_ok=True)
        for old in record.parent.glob(f"{stem}.*.lean"):
            if old.name.rsplit(".", 2)[0] == stem:
                old.unlink()
        record.write_text(source, encoding="utf-8")
    except OSError:
        pass  # A read-only install still runs; it just proves again next time.


def _failure(
    program: Program, result: _lean.Result, func: types.FunctionType, theorem: types.FunctionType
) -> ProofError:
    found = None
    if result.errors:
        found = _counterexample(func, theorem)
    if found is not None:
        # Python itself shows the theorem is false; Lean's goal dump adds nothing.
        call = ", ".join(f"{k}={v}" for k, v in found.items())
        message = f"{program.origin}: false: {theorem.__name__}({call}) returns False"
    elif result.errors:
        lines = [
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
    return ProofError(message, program=program, lean_output=result.output, counterexample=found)


_PROBES = (0, 1, -1, 2, -2, 3, -3, 7, -7, 10, -10, 100, -100)
_BUDGET = 20_000


def _counterexample(func: types.FunctionType, theorem: types.FunctionType) -> dict[str, int] | None:
    """Run the theorem in Python on sample inputs, looking for one where it is False."""
    params = theorem.__code__.co_varnames[: theorem.__code__.co_argcount]
    runnable = _bind(theorem, func)
    if len(_PROBES) ** len(params) <= _BUDGET:
        inputs = itertools.product(_PROBES, repeat=len(params))
    else:
        rng = random.Random(0)
        pool = [*_PROBES, *range(-1000, 1001)]
        inputs = (tuple(rng.choice(pool) for _ in params) for _ in range(_BUDGET))
    for args in inputs:
        try:
            holds = runnable(*args)
        except Exception:  # noqa: BLE001
            # The translated subset cannot raise, so this is an environment
            # problem (say, a helper whose name is not bound yet): give up.
            return None
        if not holds:
            return dict(zip(params, args))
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
