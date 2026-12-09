"""Exact ratios with `Fraction`: a mean and a min-max scaling, proved for all inputs."""

from fractions import Fraction

from lilproof import implies, prove, theorem


@theorem
def stays_between(a: int, b: int) -> bool:
    return implies(a <= b, a <= mean(a, b) <= b)


@prove(stays_between)
def mean(a: int, b: int) -> Fraction:
    return Fraction(a + b, 2)


@theorem
def lands_in_unit_interval(x: int, lo: int, hi: int) -> bool:
    if lo >= hi:
        return True  # `scale` divides by `hi - lo`
    return implies(lo <= x <= hi, 0 <= scale(x, lo, hi) <= 1)


@prove(lands_in_unit_interval)
def scale(x: int, lo: int, hi: int) -> Fraction:
    """Min-max scaling: `lo` maps to 0, `hi` to 1."""
    return Fraction(x - lo, hi - lo)


if __name__ == "__main__":
    print(mean(1, 2), scale(5, 0, 20))  # 3/2 1/4
