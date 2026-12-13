"""Functions with loop invariants (`assert`). They live outside the test modules:
pytest rewrites `assert` there, so the compiled code would not match the source."""

import numpy as np

from lilproof import theorem


def positives_minus_count(xs: list[int]) -> int:
    total = 0
    count = 0
    for x in xs:
        if x > 0:
            total += x
            count += 1
        assert count <= total  # an invariant: what induction on `xs` needs
    return total - count


@theorem
def positives_minus_count_is_non_negative(xs: list[int]) -> bool:
    return positives_minus_count(xs) >= 0


def running_total(xs: list[int]) -> int:
    total = 0
    for x in xs:
        total += x
        assert total >= 0  # false: a negative item breaks it
    return total


@theorem
def running_total_is_non_negative(xs: list[int]) -> bool:
    return running_total(xs) >= 0


def squares_of_calls(xs: list[int], ys: list[int]) -> int:
    """Invariants next to recursive calls (#42): one call bounds a slice passed
    to another, and one sits in the loop whose invariant holds whatever it returns."""
    if len(xs) == 0:
        return len(ys)
    first = squares_of_calls(xs[1:], ys[: squares_of_calls(xs[1:], ys)])
    total = first * first
    for y in ys:
        total += squares_of_calls(xs[1:], ys[:y]) ** 2
        assert total >= 0
    return total


@theorem
def squares_of_calls_are_non_negative(xs: list[int], ys: list[int]) -> bool:
    return squares_of_calls(xs, ys) >= 0


def matmul_columns(n: int, m: int, total: int, xs: list[int]) -> int:
    """An invariant loop after a recursive call, over a range from NumPy's shapes:
    Lean once evaluated that range while checking the recursion (#55)."""
    if len(xs) == 0:
        return 0
    rest = matmul_columns(n, m, total, xs[1:])
    count = 0
    for i in range((np.zeros((n % 4 + 1, m % 4 + 1)) @ np.zeros((m % 4 + 1, 2))).shape[-1] % 7):
        count += 1
        total -= rest
        assert count >= 0
    return count


@theorem
def matmul_columns_non_negative(n: int, m: int, total: int, xs: list[int]) -> bool:
    return matmul_columns(n, m, total, xs) >= 0


def count_columns(n: int, m: int, total: int) -> int:
    """Even without recursion, evaluating the range during a proof timed out (#58)."""
    count = 0
    for i in range((np.zeros((n % 4 + 1, m % 4 + 1)) @ np.zeros((m % 4 + 1, 2))).shape[-1] % 7):
        count += 1
        total -= n
        assert count >= 0
    return count


@theorem
def count_columns_non_negative(n: int, m: int, total: int) -> bool:
    return count_columns(n, m, total) >= 0


def raising_invariant(x: int) -> int:
    total = x
    for i in range(3):
        total += i
        assert 10 // total > 0
    return total


def stray_assert(x: int) -> int:
    assert x > 0
    return x


@theorem
def calls_raising_invariant(x: int) -> bool:
    return raising_invariant(x) == raising_invariant(x)


@theorem
def calls_stray_assert(x: int) -> bool:
    return stray_assert(x) == stray_assert(x)
