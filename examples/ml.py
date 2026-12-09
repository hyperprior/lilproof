"""ML preprocessing and metrics, with the properties a pipeline relies on proved.

Theorems that would divide by zero for some inputs start by returning True for
those: `implies(p, q)` evaluates `q` even when `p` is false, so it cannot guard
a division.
"""

from dataclasses import dataclass
from fractions import Fraction

from lilproof import implies, prove, theorem

# One-hot encoding: category `k` of `n`.


@theorem
def one_hot_has_length_n(k: int, n: int) -> bool:
    return implies(0 <= n, len(one_hot(k, n)) == n)


@theorem
def one_hot_marks_k(k: int, n: int) -> bool:
    if not 0 <= k < n:
        return True
    return one_hot(k, n)[k] == 1


@theorem
def one_hot_is_zero_elsewhere(k: int, n: int) -> bool:
    if not 0 <= k < n:
        return True
    return all(one_hot(k, n)[i] == 0 for i in range(n) if i != k)


@theorem
def one_hot_sum_counts_k_in_range(k: int, n: int) -> bool:
    """The general fact: induction on `n` needs it, as `n` passes `k`."""
    return sum(one_hot(k, n)) == (1 if 0 <= k < n else 0)


@theorem
def one_hot_sums_to_one(k: int, n: int) -> bool:
    if not 0 <= k < n:
        return True
    return sum(one_hot(k, n)) == 1


@prove(one_hot_has_length_n)
@prove(one_hot_marks_k)
@prove(one_hot_is_zero_elsewhere)
@prove(one_hot_sums_to_one, using=[one_hot_sum_counts_k_in_range])
def one_hot(k: int, n: int) -> list[int]:
    return [1 if i == k else 0 for i in range(n)]


# Bucketing: fixed-width bins.


@theorem
def bucket_contains_value(x: int, width: int) -> bool:
    if width <= 0:
        return True
    return bucket(x, width) * width <= x < (bucket(x, width) + 1) * width


@theorem
def buckets_are_ordered(x: int, y: int, width: int) -> bool:
    if width <= 0:
        return True
    return implies(x <= y, bucket(x, width) <= bucket(y, width))


@prove(bucket_contains_value)
@prove(buckets_are_ordered)
def bucket(x: int, width: int) -> int:
    return x // width


# Train/test split by key: deterministic, disjoint, and covering.


def in_test(key: int) -> bool:
    return key % 10 < 2


@theorem
def split_covers_keys(keys: list[int]) -> bool:
    train, test = split(keys)
    return len(train) + len(test) == len(keys)


@theorem
def split_is_disjoint(keys: list[int]) -> bool:
    train, test = split(keys)
    return all(k not in test for k in train)


@prove(split_covers_keys)
@prove(split_is_disjoint)
def split(keys: list[int]) -> tuple[list[int], list[int]]:
    return [k for k in keys if not in_test(k)], [k for k in keys if in_test(k)]


# Label encoding: a label's position in the vocabulary, and back.


@theorem
def decoding_inverts_encoding(label: int, labels: list[int]) -> bool:
    if label not in labels:
        return True  # `labels.index` raises ValueError
    return decode(encode(label, labels), labels) == label


def encode(label: int, labels: list[int]) -> int:
    return labels.index(label)


@prove(decoding_inverts_encoding)
def decode(code: int, labels: list[int]) -> int:
    return labels[code]


# Min-max scaling of a whole column against its own minimum and maximum.


@theorem
def scaled_values_in_unit_interval(xs: list[int]) -> bool:
    if len(xs) == 0 or min(xs) == max(xs):
        return True  # `min` raises on [], and the scale divides by max - min
    return all(0 <= v <= 1 for v in min_max_scale(xs))


@prove(scaled_values_in_unit_interval)
def min_max_scale(xs: list[int]) -> list[Fraction]:
    lo, hi = min(xs), max(xs)
    return [Fraction(x - lo, hi - lo) for x in xs]


# Metrics from a confusion matrix.


@dataclass(frozen=True)
class Counts:
    tp: int
    fp: int
    tn: int
    fn: int


@theorem
def counts_cover_pairs(pairs: list[tuple[int, int]]) -> bool:
    """Every (predicted, actual) pair of 0/1 labels is counted exactly once."""
    c = confusion(pairs)
    binary = all(p[0] in (0, 1) and p[1] in (0, 1) for p in pairs)
    return implies(binary, c.tp + c.fp + c.tn + c.fn == len(pairs))


@prove(counts_cover_pairs)
def confusion(pairs: list[tuple[int, int]]) -> Counts:
    return Counts(
        tp=len([p for p in pairs if p == (1, 1)]),
        fp=len([p for p in pairs if p == (1, 0)]),
        tn=len([p for p in pairs if p == (0, 0)]),
        fn=len([p for p in pairs if p == (0, 1)]),
    )


def is_valid(c: Counts) -> bool:
    return c.tp >= 0 and c.fp >= 0 and c.tn >= 0 and c.fn >= 0


@theorem
def precision_in_unit_interval(c: Counts) -> bool:
    if not is_valid(c) or c.tp + c.fp == 0:
        return True
    return 0 <= precision(c) <= 1


@theorem
def accuracy_in_unit_interval(c: Counts) -> bool:
    if not is_valid(c) or c.tp + c.fp + c.tn + c.fn == 0:
        return True
    return 0 <= accuracy(c) <= 1


@prove(precision_in_unit_interval)
def precision(c: Counts) -> Fraction:
    return Fraction(c.tp, c.tp + c.fp)


@prove(accuracy_in_unit_interval)
def accuracy(c: Counts) -> Fraction:
    return Fraction(c.tp + c.tn, c.tp + c.fp + c.tn + c.fn)


if __name__ == "__main__":
    pairs = [(1, 1), (1, 0), (0, 0), (0, 0), (0, 1)]
    c = confusion(pairs)
    print(one_hot(2, 4), bucket(17, 5), split([3, 10, 11, 21]))
    print(c, precision(c), accuracy(c))  # ... 1/2 3/5
    print(decode(encode(30, [10, 20, 30]), [10, 20, 30]), min_max_scale([2, 4, 6]))
