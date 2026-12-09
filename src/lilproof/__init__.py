"""Prove properties of Python functions in Lean 4.

from lilproof import implies, prove, theorem

@theorem
def clamp_bounds(lo: int, hi: int, x: int) -> bool:
    return implies(lo <= hi, lo <= clamp(lo, hi, x) <= hi)

@prove(clamp_bounds)
def clamp(lo: int, hi: int, x: int) -> int:
    return max(lo, min(hi, x))
"""

from ._lean import LeanNotFound
from ._prove import PreconditionError, ProofError, prove, requires, theorem, to_lean
from ._translate import Unsupported, implies

__all__ = [
    "LeanNotFound",
    "PreconditionError",
    "ProofError",
    "Unsupported",
    "implies",
    "prove",
    "requires",
    "theorem",
    "to_lean",
]
