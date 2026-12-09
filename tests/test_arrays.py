"""NumPy's shape rules as the Lean header states them, against NumPy itself: on a grid
of small shapes, Lean must compute the shape NumPy returns, and `none` where it raises."""

import itertools

import numpy as np
from conftest import needs_lean

from lilproof import _lean
from lilproof._translate import _HEADER_BODY, NAMESPACE

# Every shape of up to 3 dimensions, each 0, 1 or 2; and a few of 4.
SHAPES = [s for n in range(4) for s in itertools.product((0, 1, 2), repeat=n)]
SHAPES += [(2, 1, 2, 2), (1, 2, 2, 1), (0, 2, 1, 2)]
# `reshape` targets: inferred (-1, or any negative) and zero entries included.
TARGETS = [(), (-1,), (4,), (0,), (2, -1), (-1, 2), (-1, 0), (0, -1), (2, 2), (-1, -1)]
TARGETS += [(1, -2), (4, 1, 1), (1, -1, 1), (2, 0), (-1, 4), (3, -1)]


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


def facts() -> list[str]:
    out = []
    for a, b in itertools.product(SHAPES, repeat=2):
        out.append(
            f"«lilproof'broadcast» {lean(a)} {lean(b)} = {outcome(np.broadcast_shapes, a, b)}"
        )
        out.append(f"«lilproof'matmul» {lean(a)} {lean(b)} = {outcome(matmul, a, b)}")
    for a, d in itertools.product(SHAPES, TARGETS):
        out.append(f"«lilproof'reshape» {lean(a)} {lean(d)} = {outcome(reshape, a, d)}")
    for d in [(2, -1), (-1,), (0, 3), (), (1, 2, 3)]:
        out.append(f"«lilproof'zeros» {lean(d)} = {outcome(zeros, d)}")
    for a in SHAPES:
        out.append(f"List.reverse {lean(a)} = {lean(np.zeros(a).T.shape)}")
    return out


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
