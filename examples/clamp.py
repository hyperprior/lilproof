"""The basics: a theorem is a Python predicate, `implies` states a precondition,
and stacked `@prove` decorators prove several theorems about one function."""

from lilproof import implies, prove, theorem


@theorem
def stays_in_range(lo: int, hi: int, x: int) -> bool:
    return implies(lo <= hi, lo <= clamp(lo, hi, x) <= hi)


@theorem
def keeps_values_in_range(lo: int, hi: int, x: int) -> bool:
    return implies(lo <= x <= hi, clamp(lo, hi, x) == x)


@theorem
def is_idempotent(lo: int, hi: int, x: int) -> bool:
    return clamp(lo, hi, clamp(lo, hi, x)) == clamp(lo, hi, x)


@prove(stays_in_range)
@prove(keeps_values_in_range)
@prove(is_idempotent)
def clamp(lo: int, hi: int, x: int) -> int:
    return max(lo, min(hi, x))


if __name__ == "__main__":
    print(clamp(0, 10, 42))  # 10
