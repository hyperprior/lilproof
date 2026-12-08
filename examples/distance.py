"""Properties that relate several calls: `abs_diff` is a metric on the integers.
`abs` becomes an `if` in Lean, and `grind` splits the cases."""

from lilproof import implies, prove


def triangle_inequality(a: int, b: int, c: int) -> bool:
    return abs_diff(a, c) <= abs_diff(a, b) + abs_diff(b, c)


def symmetric(a: int, b: int) -> bool:
    return abs_diff(a, b) == abs_diff(b, a)


def zero_exactly_for_equal_points(a: int, b: int) -> bool:
    return implies(a == b, abs_diff(a, b) == 0) and implies(a != b, abs_diff(a, b) > 0)


@prove(triangle_inequality)
@prove(symmetric)
@prove(zero_exactly_for_equal_points)
def abs_diff(a: int, b: int) -> int:
    return abs(a - b)


if __name__ == "__main__":
    print(abs_diff(3, -4))  # 7
