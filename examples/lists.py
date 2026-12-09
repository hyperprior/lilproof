"""Lists, comprehensions and aggregates: a preprocessing step that clips
values into a range, proved for every list, not the ones a test tries."""

from lilproof import ProofError, implies, prove


def all_in_range(xs: list[int], lo: int, hi: int) -> bool:
    return implies(lo <= hi, all(lo <= y <= hi for y in clip(xs, lo, hi)))


def keeps_length(xs: list[int], lo: int, hi: int) -> bool:
    return len(clip(xs, lo, hi)) == len(xs)


@prove(all_in_range)
@prove(keeps_length)
def clip(xs: list[int], lo: int, hi: int) -> list[int]:
    return [max(lo, min(hi, x)) for x in xs]


def largest(xs: list[int]) -> int:
    return max(xs)  # ValueError on []


def largest_is_an_element(xs: list[int]) -> bool:
    return largest(xs) in xs


if __name__ == "__main__":
    print(clip([-5, 3, 12], 0, 10))  # [0, 3, 10]
    try:
        prove(largest_is_an_element)(largest)
    except ProofError as e:
        print(e)  # ... largest_is_an_element(xs=[]) raises ValueError
