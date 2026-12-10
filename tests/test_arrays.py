"""NumPy's shape rules as the Lean header states them, against NumPy itself: on a grid
of small shapes, Lean must compute the shape NumPy returns, and `none` where it raises."""

import itertools

import numpy as np
from conftest import needs_lean

from lilproof import _lean, fits
from lilproof._translate import _HEADER_BODY, NAMESPACE

# Every shape of up to 3 dimensions, each 0, 1 or 2; and a few of 4.
SHAPES = [s for n in range(4) for s in itertools.product((0, 1, 2), repeat=n)]
SHAPES += [(2, 1, 2, 2), (1, 2, 2, 1), (0, 2, 1, 2)]
# `reshape` targets: inferred (-1, or any negative) and zero entries included.
TARGETS = [(), (-1,), (4,), (0,), (2, -1), (-1, 2), (-1, 0), (0, -1), (2, 2), (-1, -1)]
TARGETS += [(1, -2), (4, 1, 1), (1, -1, 1), (2, 0), (-1, 4), (3, -1)]
# Shapes at NumPy's limits, each of no elements (so nothing is allocated): 64
# dimensions, dimensions up to 2**63 - 1, and 8 bytes times the nonzero ones' product
# up to 2**63 - 1.
LIMITS = [(0, 2**60 - 1), (0, 2**60), (0, 2**63 - 1), (0, 2**63), (2**62, 0, 2)]
LIMITS += [(0,) * 64, (0,) * 65, (0, 2**30, 2**30), (0, 2**30, 2**29), (-1, 2**63)]
BIG_PAIRS = [((2**31, 0), (0, 2**31)), ((0, 2**31), (2**31, 0)), ((2**31, 1, 0), (1, 2**31, 0))]
BIG_PAIRS += [((2**20, 1, 0), (1, 2**20, 0))]
BIG_RESHAPES = [((0,), (0, 2**60)), ((0,), (0, 2**59)), ((0,), (-1, 2**62)), ((0,), (0, 2**63))]
BIG_RESHAPES += [((1,), (-(2**63),)), ((1,), (-(2**63) - 1,)), ((0,), (0, -(2**63) - 1))]


def lean(shape: tuple[int, ...]) -> str:
    return f"([{', '.join(map(str, shape))}] : List Int)"


def outcome(f, *args: object) -> str:
    """What NumPy returns for `f(*args)`, a shape, as Lean's `some`; `none` if it raises."""
    try:
        return f"some {lean(f(*args))}"
    except ValueError:
        return "none"


def matmul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return (np.zeros(a) @ np.zeros(b)).shape


def reshape(a: tuple[int, ...], dims: tuple[int, ...]) -> tuple[int, ...]:
    return np.zeros(a).reshape(dims).shape


def zeros(dims: tuple[int, ...]) -> tuple[int, ...]:
    return np.zeros(dims).shape


def add(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return (np.zeros(a) + np.zeros(b)).shape


def facts() -> list[str]:
    """Each operation as the translation applies it: the rule, then whether NumPy can
    make the array it returns."""
    out = []
    pairs = [*itertools.product(SHAPES, repeat=2), *BIG_PAIRS]
    for a, b in pairs:
        expect = outcome(add, a, b)
        out.append(f"«lilproof'alloc» («lilproof'broadcast» {lean(a)} {lean(b)}) = {expect}")
        expect = outcome(matmul, a, b)
        out.append(f"«lilproof'alloc» («lilproof'matmul» {lean(a)} {lean(b)}) = {expect}")
    for a, d in [*itertools.product(SHAPES, TARGETS), *BIG_RESHAPES]:
        expect = outcome(reshape, a, d)
        out.append(f"«lilproof'alloc» («lilproof'reshape» {lean(a)} {lean(d)}) = {expect}")
    for d in [(2, -1), (-1,), (0, 3), (), (1, 2, 3), *LIMITS]:
        out.append(f"«lilproof'zeros» {lean(d)} = {outcome(zeros, d)}")
    for a in SHAPES:
        out.append(f"List.reverse {lean(a)} = {lean(np.zeros(a).T.shape)}")
    return out


def test_fits_is_what_numpy_can_make():
    for shape in [*SHAPES, *LIMITS]:
        try:
            np.zeros(shape)
            made = True
        except ValueError:
            made = False
        assert fits(shape) == made, shape


@needs_lean
def test_shape_rules_match_numpy():
    lines = [*_HEADER_BODY.splitlines(), ""]
    stated = facts()
    for i in range(0, len(stated), 200):
        chunk = " ∧\n  ".join(f"({f})" for f in stated[i : i + 200])
        lines += [f"example :\n  {chunk} := by decide +kernel", ""]
    lines.append(f"end {NAMESPACE}")
    result = _lean.run("\n".join(lines) + "\n")
    assert not result.errors and result.returncode == 0, result.output[:3000]
