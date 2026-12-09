"""Lists, comprehensions and aggregates: a preprocessing step that clips
values into a range, proved for every list, not the ones a test tries. The
third theorem needs induction over `xs`, which the default proof tries."""

from lilproof import ProofError, check, implies, prove, theorem


@theorem
def all_in_range(xs: list[int], lo: int, hi: int) -> bool:
    return implies(lo <= hi, all(lo <= y <= hi for y in clip(xs, lo, hi)))


@theorem
def keeps_length(xs: list[int], lo: int, hi: int) -> bool:
    return len(clip(xs, lo, hi)) == len(xs)


@theorem
def keeps_values_already_in_range(xs: list[int], lo: int, hi: int) -> bool:
    return implies(all(lo <= x <= hi for x in xs), clip(xs, lo, hi) == xs)


@prove(all_in_range)
@prove(keeps_length)
@prove(keeps_values_already_in_range)
def clip(xs: list[int], lo: int, hi: int) -> list[int]:
    return [max(lo, min(hi, x)) for x in xs]


def largest(xs: list[int]) -> int:
    return max(xs)  # ValueError on []


@theorem
def largest_is_an_element(xs: list[int]) -> bool:
    return largest(xs) in xs


if __name__ == "__main__":
    print(clip([-5, 3, 12], 0, 10))  # [0, 3, 10]
    try:
        check(prove(largest_is_an_element)(largest), largest_is_an_element)
    except ProofError as e:
        print(e)  # ... largest_is_an_element(xs=[]) raises ValueError
