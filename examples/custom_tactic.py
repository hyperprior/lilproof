"""When the default proof is not enough. `grind`'s arithmetic is linear, so it
cannot show a square is non-negative; `tactic=` supplies the Lean proof instead.
Python names keep their spelling in Lean."""

from lilproof import prove


def never_negative(x: int) -> bool:
    return square(x) >= 0


@prove(
    never_negative,
    tactic="""
        unfold square
        rcases Int.le_total 0 x with h | h
        · exact Int.mul_nonneg h h
        · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    """,
)
def square(x: int) -> int:
    return x * x


if __name__ == "__main__":
    print(square(-12))  # 144
