"""What failure looks like. Without its precondition the clamp theorem is false,
and lilproof finds an input that shows it by running the theorem in Python."""

from lilproof import ProofError, check, prove, theorem


@theorem
def stays_in_range(lo: int, hi: int, x: int) -> bool:
    return lo <= clamp(lo, hi, x) <= hi  # false when lo > hi


def clamp(lo: int, hi: int, x: int) -> int:
    return max(lo, min(hi, x))


if __name__ == "__main__":
    try:
        check(prove(stays_in_range)(clamp), stays_in_range)
    except ProofError as e:
        print(e)
        print("counterexample:", e.counterexample)  # {'lo': 0, 'hi': -1, 'x': 0}
