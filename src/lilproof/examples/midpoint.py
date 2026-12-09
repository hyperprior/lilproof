"""Floor division by a literal. Python ints never overflow, so the textbook
`(lo + hi) // 2` is as correct as the overflow-safe form, and lilproof proves both
equal."""

from lilproof import implies, prove, theorem


@theorem
def is_between(lo: int, hi: int) -> bool:
    return implies(lo <= hi, lo <= midpoint(lo, hi) <= hi)


@theorem
def matches_textbook_form(lo: int, hi: int) -> bool:
    return midpoint(lo, hi) == (lo + hi) // 2


@theorem
def splits_evenly(lo: int, hi: int) -> bool:
    # The halves differ in length by at most one.
    m = midpoint(lo, hi)
    return implies(lo <= hi, 0 <= (hi - m) - (m - lo) <= 1)


@prove(is_between)
@prove(matches_textbook_form)
@prove(splits_evenly)
def midpoint(lo: int, hi: int) -> int:
    return lo + (hi - lo) // 2


if __name__ == "__main__":
    print(midpoint(4_000_000_000, 4_000_000_002))  # 4000000001
