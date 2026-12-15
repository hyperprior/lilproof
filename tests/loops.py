"""Functions with loop invariants (`assert`). They live outside the test modules:
pytest rewrites `assert` there, so the compiled code would not match the source."""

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


def conditional_calls(xs: list[int], ys: list[int]) -> int:
    """Calls that run only under a condition (#57): a branch of `a if c else b`,
    the right side of `and`/`or`, a chained comparison's later operand."""
    if len(xs) == 0:
        return 0
    total = 0
    for y in ys:
        total += conditional_calls(xs[1:], ys) ** 2 if y > 0 else 0
        total += 1 if y > 1 and conditional_calls(xs[1:], ys[:y]) > 2 else 0
        total += 1 if y < 0 or 0 < y < conditional_calls(xs[1:], ys) else 0
        assert total >= 0
    return total


@theorem
def conditional_calls_are_non_negative(xs: list[int], ys: list[int]) -> bool:
    return conditional_calls(xs, ys) >= 0


def countdown_calls(n: int, ys: list[int]) -> int:
    """A conditional call that terminates only on its path: `n - 1` is nearer 0
    only if `n > 0`."""
    total = 0
    for y in ys:
        total += countdown_calls(n - 1, ys) ** 2 if n > 0 else y * y
        assert total >= 0
    return total


@theorem
def countdown_calls_are_non_negative(n: int, ys: list[int]) -> bool:
    return countdown_calls(n, ys) >= 0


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
