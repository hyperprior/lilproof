"""When the default proof is not enough. `grind` knows squares and products of
same-signed numbers are non-negative, but not which square to look at:
`x*x + y*y - 2*x*y` is `(x - y)*(x - y)`. `tactic=` supplies that hint.
Python names keep their spelling in Lean."""

from lilproof import prove, theorem


@theorem
def never_negative(x: int, y: int) -> bool:
    return spread(x, y) >= 0


@prove(
    never_negative,
    tactic="""
        unfold spread
        have h : 0 ≤ (x - y) * (x - y) := by grind
        grind
    """,
)
def spread(x: int, y: int) -> int:
    return x * x + y * y - 2 * x * y


if __name__ == "__main__":
    print(spread(3, -4))  # 49
