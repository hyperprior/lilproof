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
