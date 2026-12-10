"""Prove properties of Python functions in Lean 4.

from lilproof import implies, prove, theorem

@theorem
def clamp_bounds(lo: int, hi: int, x: int) -> bool:
    return implies(lo <= hi, lo <= clamp(lo, hi, x) <= hi)

@prove(clamp_bounds)
def clamp(lo: int, hi: int, x: int) -> int:
    return max(lo, min(hi, x))

`lilproof check` (from the `lilproof-cli` package) proves it at build time; importing the
module does no proof work.
"""

from ._check import check_paths
from ._lean import LeanNotFound
from ._prove import (
    PreconditionError,
    ProofError,
    check,
    prove,
    requires,
    theorem,
    to_lean,
)
from ._translate import Unsupported, fits, implies

__all__ = [
    "LeanNotFound",
    "PreconditionError",
    "ProofError",
    "Unsupported",
    "check",
    "check_paths",
    "fits",
    "implies",
    "prove",
    "requires",
    "theorem",
    "to_lean",
]
