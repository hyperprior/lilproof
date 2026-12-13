import inspect
from dataclasses import dataclass
from fractions import Fraction
from typing import Final, Literal, NamedTuple

import loops
import numpy as np
import pytest
from conftest import needs_lean
from loops import positives_minus_count
from numpy.typing import NDArray
from pydantic import BaseModel, ConfigDict, Field

import lilproof._lean
from lilproof import (
    LeanNotFound,
    PreconditionError,
    ProofError,
    _prove,
    check,
    fits,
    implies,
    prove,
    requires,
    theorem,
)

pytestmark = needs_lean


@theorem
def clamp_bounds(lo: int, hi: int, x: int) -> bool:
    return implies(lo <= hi, lo <= clamp(lo, hi, x) <= hi)


@theorem
def clamp_at_most_hi(lo: int, hi: int, x: int) -> bool:
    return clamp(lo, hi, x) <= hi


def clamp(lo: int, hi: int, x: int) -> int:
    return max(lo, min(hi, x))


def test_proves_a_true_theorem_and_returns_the_function_unchanged():
    assert prove(clamp_bounds)(clamp) is clamp
    check(clamp)


@theorem
def literals_are_ints(x: int) -> bool:
    # False at x = 0. Were `3 - 5` read as a Lean `Nat`, it would be 0 and Lean
    # would prove this.
    return 3 - 5 == 0 or clamp(x, x, x) == x + 1


def test_literals_are_ints_not_nats():
    with pytest.raises(ProofError) as e:
        check(prove(literals_are_ints)(clamp), literals_are_ints)
    assert e.value.counterexample is not None


def test_false_theorem_reports_a_counterexample():
    with pytest.raises(ProofError) as e:
        check(prove(clamp_at_most_hi)(clamp), clamp_at_most_hi)
    found = e.value.counterexample
    assert found is not None
    assert clamp_at_most_hi(**found) is False
    assert "clamp_at_most_hi" in str(e.value)


def test_recorded_proof_needs_no_lean(records, monkeypatch):
    check(prove(clamp_bounds)(clamp), clamp_bounds)
    assert len(list(records.glob("*.lean"))) == 1

    def no_lean():
        raise LeanNotFound("no Lean here")

    monkeypatch.setattr(lilproof._lean, "find_lean", no_lean)
    check(prove(clamp_bounds)(clamp), clamp_bounds)
    with pytest.raises(LeanNotFound):
        check(prove(clamp_bounds, tactic="grind [«clamp»]\n  done")(clamp), clamp_bounds)


def test_changed_proof_replaces_its_record(records):
    check(prove(clamp_bounds)(clamp), clamp_bounds)
    check(prove(clamp_bounds, tactic="unfold «clamp»\nomega")(clamp), clamp_bounds)
    [record] = records.glob("*.lean")
    assert "omega" in record.read_text()


def test_tactic_indented_with_the_surrounding_code():
    tactic = """unfold clamp
                omega"""
    check(prove(clamp_bounds, tactic=tactic)(clamp), clamp_bounds)


@pytest.mark.parametrize("tactic", ["sorry", "native_decide"])
def test_unchecked_proofs_are_rejected(tactic):
    @theorem
    def two_plus_two() -> bool:
        return add(2, 2) == 4

    def add(a: int, b: int) -> int:
        return a + b

    with pytest.raises(ProofError, match="axioms"):
        check(prove(two_plus_two, tactic=tactic)(add), two_plus_two)


def test_lean_errors_point_at_the_python_theorem():
    with pytest.raises(ProofError) as e:
        check(prove(clamp_bounds, tactic="omega")(clamp), clamp_bounds)
    assert f"{__file__}:" in str(e.value)
    assert e.value.counterexample is None


# Python and Lean must agree on each of these concrete facts; a translation
# that changed meaning would make Lean reject one Python accepts.


def floor_division(x: int) -> int:
    return x // 2 + x % 3


def power_abs(x: int) -> int:
    return abs(x) ** 3 - max(x, 1, -x)


def branches(x: int) -> int:
    y = x * 2
    y += 1
    if y > 10:
        return y
    elif y < -10:
        return -y
    z: int = y if y > 0 else 0  # noqa: FURB136 (exercises conditional expressions)
    return z


def divide(a: int, b: int) -> int:
    return a // b


def remainder(a: int, b: int) -> int:
    return a % b


@dataclass(frozen=True)
class Order:
    quantity: int
    unit_price: int
    rush: bool
    discount: int | None
    tags: list[int]


class Pt(NamedTuple):
    x: int
    y: int


@dataclass(frozen=True)
class Segment:
    start: Pt
    end: Pt


def order_total(o: Order) -> int:
    total = o.quantity * o.unit_price
    if o.discount is not None:
        total -= o.discount
    return total + (500 if o.rush else 0) + len(o.tags)


def reversed_segment(s: Segment) -> Segment:
    return Segment(end=s.start, start=Pt(s.end.x, y=s.end.y))


class Grade(BaseModel):
    model_config = ConfigDict(frozen=True, strict=True)
    score: int = Field(ge=0, le=10)
    letter: Literal["A", "B"]
    weight: Fraction = Field(gt=0)
    notes: list[int] = Field(max_length=2)


def regrade(g: Grade) -> Grade:
    return Grade(score=10 - g.score, letter="B", weight=g.weight * 2, notes=g.notes[:1])


def revenue(orders: list[Order]) -> int:
    return sum(o.quantity * o.unit_price for o in orders)


def rushed(orders: list[Order]) -> list[Order]:
    return [o for o in orders if o.rush]


def discounts(orders: list[Order]) -> list[int | None]:
    out: list[int | None] = []
    for o in orders:
        out = out + [o.discount]
    return out


def div_mod(a: int, b: int) -> tuple[int, int]:
    return (a // b, a % b)


def sorted_pair(x: int, y: int) -> tuple[int, int]:
    if x > y:
        x, y = y, x
    return x, y


def flagged(xs: list[int]) -> list[tuple[int, bool]]:
    return [(x, x > 0) for x in xs]


def mean(a: int, b: int) -> Fraction:
    return Fraction(a + b, 2)


def average(xs: list[Fraction]) -> Fraction:
    return sum(xs, Fraction(0)) / len(xs)


def fill_age(age: int | None) -> int:
    if age is None:
        return 0
    return max(age, 0)


def first_positive(xs: list[int]) -> int | None:
    if len(xs) > 0 and xs[0] > 0:
        return xs[0]
    return None


def update_then_read(a: int, flag: bool) -> int:
    b = 0
    if flag:
        a += 1
        b = a * 2  # reads the `a` this branch just updated
    return b + a


def triangle(n: int) -> int:
    total = 0
    for i in range(n + 1):
        total += i
    return total


def positives_and_count(xs: list[int]) -> int:
    total = 0
    count = 0
    for x in xs:
        if x > 0:
            total += x
            count += 1
    return total * 10 + count


@theorem
def facts() -> bool:
    return (
        floor_division(-7) == -4 + 2
        and floor_division(7) == 3 + 1
        and power_abs(-2) == 6
        and power_abs(0) == -1
        and branches(6) == 13
        and branches(-6) == 11
        and branches(1) == 3
        and branches(-1) == 0
        and not (0 < branches(-1) <= 1)
        and divide(-7, 2) == -4
        and divide(7, -2) == -4
        and divide(-7, -2) == 3
        and remainder(-7, -2) == -1
        and remainder(7, -2) == -1
        and remainder(-7, 2) == 1
        and 7 // -2 == -4
        and last([1, 2, 3]) == 3
        and [1, 2, 3][-3] == 1
        and [1, 2, 3, 4][1:-1] == [2, 3]
        and [1, 2, 3][-2:] == [2, 3]
        and [1, 2, 3][5:] == []
        and [1, 2, 3][:-5] == []
        and sum(range(5)) == 10
        and len(range(2, 7)) == 5
        and len(range(7, 2)) == 0
        and 3 in range(5)
        and 5 not in range(5)
        and range(3)[-1] == 2
        and max([3, 9, 2]) == 9
        and min(x * x for x in range(-3, 3)) == 0
        and [1, 2] + [3] == [1, 2, 3]
        and [x * 2 for x in range(3) if x != 1] == [0, 4]
        and any(x > 2 for x in [1, 2, 3])
        and not all(x > 2 for x in [1, 2, 3])
        and sum(x for x in [1, -2, 3] if x > 0) == 4
        and update_then_read(1, True) == 6
        and update_then_read(1, False) == 1
        and triangle(4) == 10
        and triangle(-2) == 0
        and positives_and_count([3, -1, 2]) == 52
        and fill_age(None) == 0
        and fill_age(-3) == 0
        and fill_age(5) == 5
        and first_positive([3, 1]) == 3
        and first_positive([-3, 1]) is None
        and first_positive([]) is None
        and first_positive([2]) != None
        and (None if fill_age(1) > 0 else 4) is None
        and order_total(Order(2, 300, False, None, [])) == 600
        and order_total(Order(1, 10, rush=True, discount=5, tags=[7])) == 506
        and Order(1, 2, True, None, [3]) == Order(1, 2, True, None, [3])
        and Order(1, 2, True, None, [3]) != Order(1, 2, True, 0, [3])
        and reversed_segment(Segment(Pt(1, 2), Pt(3, 4))) == Segment(Pt(3, 4), Pt(1, 2))
        and reversed_segment(Segment(Pt(1, 2), Pt(3, 4))).start.y == 4
        and revenue([Order(2, 3, False, None, []), Order(-1, 5, True, 2, [1])]) == 1
        and rushed([Order(2, 3, False, None, []), Order(-1, 5, True, 2, [1])])
        == [Order(-1, 5, True, 2, [1])]
        and rushed([]) == []
        and discounts([Order(2, 3, False, None, []), Order(-1, 5, True, 2, [1])]) == [None, 2]
        and None in discounts([Order(2, 3, False, None, [])])
        and 2 not in discounts([Order(2, 3, False, None, [])])
        and Order(1, 1, True, None, [])
        in [Order(0, 1, True, None, []), Order(1, 1, True, None, [])]
        and [Order(0, 1, True, None, []), Order(1, 1, True, None, [])][-1].quantity == 1
        and [Order(0, 1, True, None, []), Order(1, 1, True, None, [])][1:]
        == [Order(1, 1, True, None, [])]
        and div_mod(7, -2) == (-4, -1)
        and sorted_pair(3, 1) == (1, 3)
        and sorted_pair(3, 1)[-1] == 3
        and (1, None, True)[1] is None
        and regrade(Grade(score=3, letter="A", weight=Fraction(1, 2), notes=[1, 2])).score == 7
        and regrade(Grade(score=3, letter="A", weight=Fraction(1, 2), notes=[1, 2])).notes == [1]
        and Grade(score=3, letter="A", weight=Fraction(1, 2), notes=[]).letter == "A"
        and (np.zeros((2, 3)) @ np.zeros((3, 4))).shape == (2, 4)
        and (np.zeros(3) @ np.zeros((2, 3, 5))).shape == (2, 5)
        and (np.zeros(3) @ np.zeros(3)).shape == ()
        and np.zeros((2, 1, 3)).reshape(2, -1).shape == (2, 3)
        and np.zeros((0, 4)).reshape(-1, 2).shape == (0, 2)
        and (np.zeros((2, 1)) + np.zeros(3)).shape == (2, 3)
        and np.maximum(np.zeros((2, 3)), 0).shape == (2, 3)
        and np.ones((2, 3)).T.shape == (3, 2)
        and len(np.zeros((4, 2))) == 4
        and np.zeros((2, 3)).size == 6
        and np.zeros((2, 3, 4)).ndim == 3
        and np.zeros((2, 3)).shape[-1] == 3
        and (1, None) != (1, 2)
        and (1, 2) == (1, 2)
        and (1, 2) != (1, 2, 3)
        and flagged([1, -1]) == [(1, True), (-1, False)]
        and flagged([1, -1])[1][1] == False
        and 3 in (1, 2, 3)
        and 4 not in (1, None, 3)
        and mean(1, 2) == Fraction(3, 2)
        and Fraction(7, 2) // 1 == 3
        and Fraction(-7, 2) // 1 == -4
        and Fraction(-7, 2) % 2 == Fraction(1, 2)
        and Fraction(6, -4).numerator == -3
        and Fraction(6, -4).denominator == 2
        and abs(Fraction(-1, 3)) == Fraction(1, 3)
        and max(Fraction(1, 2), Fraction(1, 3)) == Fraction(1, 2)
        and Fraction(7, 2) ** 2 == Fraction(49, 4)
        and 3 < Fraction(7, 2) != 3
        and Fraction(6, 2) == 3
        and average([Fraction(1), Fraction(2)]) == Fraction(3, 2)
        and min([Fraction(1), Fraction(-1, 3)]) == Fraction(-1, 3)
        and [3, 1, 3].index(3) == 0
        and [3, 1, 3].index(1) == 1
        and [3, 1, 3].count(3) == 2
        and [None, 1].index(1) == 1
        and [Pt(1, 2), Pt(0, 0)].index(Pt(0, 0)) == 1
        and positives_minus_count([3, -1, 2]) == 3
        and positives_minus_count([]) == 0
        and strip_prefix("SKU-12", "SKU-") == "12"
        and strip_prefix("12", "SKU-") == "12"
        and "ab" in "cabd"  # noqa: PLR0133 (facts compare constants by design)
        and "" in ""  # noqa: PLR0133
        and "x" not in "abc"  # noqa: PLR0133
        and "abc" < "abd" < "b"  # noqa: PLR0133
        and "é" != "e"  # noqa: PLR0133
        and len("héllo") == 5
        and "hello"[-1] == "o"
        and "hello"[1:3] == "el"
        and [c for c in "abc"] == ["a", "b", "c"]
        and "abc".endswith("bc")
        and ["a", "b"].index("b") == 1
        # A generator stops at the first deciding element: the 0 is never divided by.
        and not all(10 // d > 50 for d in [1, 0])
        and any(10 // d > 5 for d in [1, 0])
        and not all(10 // d > 50 for d in [3, 1, 0] if d != 3)
        and "a,,b".split(",") == ["a", "", "b"]  # noqa: SIM905 (facts exercise split)
        and "".split(",") == [""]  # noqa: SIM905
        and "ababa".split("ab") == ["", "", "a"]  # noqa: SIM905
        and "  x y ".strip(" ") == "x y"
        and "xxay".lstrip("x") == "ay"
        and "ayxx".rstrip("x") == "ay"
        and ",".join(["a", "b"]) == "a,b"  # noqa: FLY002 (facts exercise join)
        and "-".join("ab") == "a-b"
    )


def test_translation_agrees_with_python():
    assert facts()
    # One theorem of ~100 facts (#31); `Rat`'s gcd needs the kernel.
    check(prove(facts, tactic="decide +kernel")(branches), facts)


@theorem
def quotient_times_divisor_at_most(a: int, b: int) -> bool:
    return divide(a, b) * b <= a  # raises when b == 0


@theorem
def guarded_quotient_times_divisor_at_most(a: int, b: int) -> bool:
    return b <= 0 or divide(a, b) * b <= a


def test_a_theorem_that_can_raise_is_false():
    with pytest.raises(ProofError, match="raises ZeroDivisionError") as e:
        check(prove(quotient_times_divisor_at_most)(divide), quotient_times_divisor_at_most)
    assert e.value.counterexample["b"] == 0


def test_a_guarded_division_proves():
    check(
        prove(guarded_quotient_times_divisor_at_most)(divide),
        guarded_quotient_times_divisor_at_most,
    )


def last(xs: list[int]) -> int:
    return xs[-1]


@theorem
def last_is_an_element(xs: list[int]) -> bool:
    return last(xs) in xs  # raises IndexError on []


def test_indexing_an_empty_list_is_a_counterexample():
    with pytest.raises(ProofError, match="raises IndexError") as e:
        check(prove(last_is_an_element)(last), last_is_an_element)
    assert e.value.counterexample["xs"] == []


def clip_all(xs: list[int], lo: int, hi: int) -> list[int]:
    return [max(lo, min(hi, x)) for x in xs]


@theorem
def clipped_values_are_in_range(xs: list[int], lo: int, hi: int) -> bool:
    return implies(lo <= hi, all(lo <= y <= hi for y in clip_all(xs, lo, hi)))


@theorem
def clipping_keeps_the_length(xs: list[int], lo: int, hi: int) -> bool:
    return len(clip_all(xs, lo, hi)) == len(xs)


def test_list_comprehension_proofs():
    check(prove(clipped_values_are_in_range)(clip_all), clipped_values_are_in_range)
    check(prove(clipping_keeps_the_length)(clip_all), clipping_keeps_the_length)


def positives_total(xs: list[int]) -> int:
    return sum(x for x in xs if x > 0)


@theorem
def positives_total_is_non_negative(xs: list[int]) -> bool:
    return positives_total(xs) >= 0


def test_facts_that_need_induction_prove_by_default():
    check(prove(positives_total_is_non_negative)(positives_total), positives_total_is_non_negative)


def strip_prefix(code: str, prefix: str) -> str:
    if code.startswith(prefix):
        return code[len(prefix) :]
    return code


@theorem
def never_longer(code: str, prefix: str) -> bool:
    return len(strip_prefix(code, prefix)) <= len(code)


def first_char(s: str) -> str:
    return s[0]


@theorem
def first_char_is_one_char(s: str) -> bool:
    return len(first_char(s)) == 1


def fields(line: str, sep: str) -> list[str]:
    return line.split(sep)


@theorem
def split_then_join(line: str, sep: str) -> bool:
    return sep.join(fields(line, sep)) == line


def test_strs():
    check(prove(never_longer)(strip_prefix), never_longer)
    with pytest.raises(ProofError, match=r"first_char_is_one_char\(s=''\) raises IndexError"):
        check(prove(first_char_is_one_char)(first_char), first_char_is_one_char)
    with pytest.raises(ProofError, match=r"sep=''\) raises ValueError"):
        check(prove(split_then_join)(fields), split_then_join)


def triangular(n: int) -> int:
    if n <= 0:
        return 0
    return n + triangular(n - 1)


@theorem
def triangle_formula(n: int) -> bool:
    return n < 0 or 2 * triangular(n) == n * (n + 1)


def factorial(n: int) -> int:
    if n <= 1:
        return 1
    return n * factorial(n - 1)


@theorem
def factorial_positive(n: int) -> bool:
    return factorial(n) >= 1


def total(xs: list[int]) -> int:
    if len(xs) == 0:
        return 0
    return xs[0] + total(xs[1:])


@theorem
def total_of_two(a: int, b: int) -> bool:
    return total([a, b]) == a + b


def per_step(n: int, d: int) -> int:
    if n <= 0:
        return 0
    return n // d + per_step(n - 1, d)


@theorem
def per_step_needs_a_divisor(n: int, d: int) -> bool:
    return per_step(n, d) >= 0 or d < 0


def forever(n: int) -> int:
    return forever(n)


@theorem
def forever_is_zero(n: int) -> bool:
    return forever(n) == 0


def gcd(a: int, b: int) -> int:
    if b == 0:
        return a
    return gcd(b, a % b)  # terminates, but `b` shrinks only in absolute value, past -1


@theorem
def gcd_of_zero(a: int) -> bool:
    return gcd(a, 0) == a


def digits(n: int) -> int:
    if n < 10:
        return 1
    return 1 + digits(n // 10)


@theorem
def at_least_one_digit(n: int) -> bool:
    return digits(n) >= 1


def without_last(xs: list[int]) -> int:
    if len(xs) == 0:
        return 0
    last = xs[-1]
    return last * last + without_last(xs[:-1])


@theorem
def squares_sum_non_negative(xs: list[int]) -> bool:
    return without_last(xs) >= 0


def thirds(n: int) -> tuple[list[int], list[int]]:
    return [i for i in range(n) if i % 3 != 0], [i for i in range(n) if i % 3 == 0]


@theorem
def thirds_partition_the_range(n: int) -> bool:
    rest, every_third = thirds(n)
    return all((i in rest) != (i in every_third) for i in range(n))


@theorem
def thirds_sizes_add_up(n: int) -> bool:
    rest, every_third = thirds(n)
    return len(rest) + len(every_third) == max(n, 0)


def mean_of(xs: list[Fraction]) -> Fraction:
    return sum(xs, Fraction(0)) / len(xs)


@theorem
def a_mean_is_between_min_and_max(xs: list[Fraction]) -> bool:
    if len(xs) == 0:
        return True
    return min(xs) <= mean_of(xs) <= max(xs)


def indicator(k: int, n: int) -> list[int]:
    return [1 if i == k else 0 for i in range(n)]


@theorem
def indicator_sum(k: int, n: int) -> bool:
    return sum(indicator(k, n)) == (1 if 0 <= k < n else 0)


@theorem
def indicator_sums_to_one(k: int, n: int) -> bool:
    if not 0 <= k < n:
        return True
    return sum(indicator(k, n)) == 1


@theorem
def indicator_is_never_negative(k: int, n: int) -> bool:
    return sum(indicator(k, n)) > 0  # false for k outside range(n)


def test_facts_about_ranges_by_induction_on_their_bound():
    check(prove(thirds_partition_the_range)(thirds), thirds_partition_the_range)
    check(prove(thirds_sizes_add_up)(thirds), thirds_sizes_add_up)


def test_mean_between_min_and_max():
    check(prove(a_mean_is_between_min_and_max)(mean_of), a_mean_is_between_min_and_max)


def test_lemmas_proved_first_and_used():
    # Induction needs the general statement; the specific one follows from it.
    check(prove(indicator_sums_to_one, using=[indicator_sum])(indicator), indicator_sums_to_one)
    with pytest.raises(ProofError, match=r"indicator_is_never_negative\(k=0, n=0\) returns False"):
        check(
            prove(indicator_sums_to_one, using=[indicator_is_never_negative])(indicator),
            indicator_sums_to_one,
        )


def bumped(x: int) -> int:
    return x + 1


def bump_twice(x: int) -> int:
    return bumped(bumped(x))


@theorem
def bump_twice_is_monotone(x: int) -> bool:
    return bump_twice(x) > x


@theorem
def bump_twice_adds_two(x: int) -> bool:
    # Reaches `bumped` only through `bump_twice`, which the lemma translated first,
    # and calls the lemma as a function as well.
    return bump_twice_is_monotone(x) and bump_twice(x) == x + 2


def test_lemmas_share_helpers_and_may_be_called():
    check(prove(bump_twice_adds_two, using=[bump_twice_is_monotone])(bumped), bump_twice_adds_two)


class Reading(BaseModel):
    model_config = ConfigDict(frozen=True, strict=True)
    value: int = Field(ge=0, le=100)
    unit: Literal["C", "F"]


def doubled(r: Reading) -> int:
    return r.value * 2


@theorem
def doubled_readings_stay_in_range(r: Reading) -> bool:
    return 0 <= doubled(r) <= 200  # needs ge=0 and le=100


@theorem
def doubled_readings_stay_below_200(r: Reading) -> bool:
    return doubled(r) < 200  # false at value=100, the bound


def readings_total(rs: list[Reading]) -> int:
    return sum(r.value for r in rs)


@theorem
def readings_total_is_bounded(rs: list[Reading]) -> bool:
    return 0 <= readings_total(rs) <= 100 * len(rs)


def shifted(v: int) -> Reading:
    return Reading(value=v - 10, unit="C")


@theorem
def shifted_readings_are_celsius(v: int) -> bool:
    if not 10 <= v <= 110:
        return True
    return shifted(v).unit == "C"


@theorem
def shifting_never_fails(v: int) -> bool:
    return shifted(v).unit == "C"  # ValidationError for v < 10


def test_model_constraints_hold_for_inputs_and_are_checked_on_outputs():
    check(prove(doubled_readings_stay_in_range)(doubled), doubled_readings_stay_in_range)
    check(prove(readings_total_is_bounded)(readings_total), readings_total_is_bounded)
    check(prove(shifted_readings_are_celsius)(shifted), shifted_readings_are_celsius)
    with pytest.raises(ProofError, match=r"Reading\(value=100, unit='[CF]'\)\) returns False"):
        check(prove(doubled_readings_stay_below_200)(doubled), doubled_readings_stay_below_200)
    with pytest.raises(ProofError, match=r"shifting_never_fails\(v=0\) raises ValidationError"):
        check(prove(shifting_never_fails)(shifted), shifting_never_fails)


def classify(b: int, h: int, w: int) -> NDArray[np.float64]:
    images = np.zeros((b, 3, h, w))
    weights = np.zeros((3 * h * w, 10))
    return np.maximum(images.reshape(b, -1) @ weights, 0)


@theorem
def classify_maps_images_to_logits(b: int, h: int, w: int) -> bool:
    if b <= 0 or h <= 0 or w <= 0:
        return True
    if not (fits((b, 3, h, w)) and fits((3 * h * w, 10)) and fits((b, 10))):
        return True  # NumPy raises ValueError for arrays it cannot make
    return classify(b, h, w).shape == (b, 10)


@theorem
def classify_any_batch(b: int, h: int, w: int) -> bool:
    if b < 0 or h < 0 or w < 0:
        return True
    if not (fits((b, 3, h, w)) and fits((3 * h * w, 10)) and fits((b, 10))):
        return True
    return classify(b, h, w).shape == (b, 10)  # `reshape(0, -1)` raises


def add_bias(x: NDArray[np.float64], bias: NDArray[np.float64]) -> NDArray[np.float64]:
    return x + bias


@theorem
def a_row_bias_keeps_the_shape(x: NDArray[np.float64], bias: NDArray[np.float64]) -> bool:
    if x.ndim != 2 or bias.shape != (x.shape[1],) or not fits(x.shape):
        return True
    return add_bias(x, bias).shape == x.shape


@theorem
def any_bias_keeps_the_shape(x: NDArray[np.float64], bias: NDArray[np.float64]) -> bool:
    return add_bias(x, bias).shape == x.shape  # broadcasting can grow it, or raise


def test_array_shapes():
    check(prove(classify_maps_images_to_logits)(classify), classify_maps_images_to_logits)
    check(prove(a_row_bias_keeps_the_shape)(add_bias), a_row_bias_keeps_the_shape)
    with pytest.raises(ProofError, match=r"classify_any_batch\(b=0, .*\) raises ValueError"):
        check(prove(classify_any_batch)(classify), classify_any_batch)
    with pytest.raises(
        ProofError, match="any_bias_keeps_the_shape.* (returns False|raises ValueError)"
    ):
        check(prove(any_bias_keeps_the_shape)(add_bias), any_bias_keeps_the_shape)


def test_recursion():
    check(prove(triangle_formula)(triangular), triangle_formula)
    check(prove(factorial_positive)(factorial), factorial_positive)
    check(prove(total_of_two)(total), total_of_two)
    # measured by `n` (`n // 10`), and by `len(xs)` (`xs[:-1]`)
    check(prove(at_least_one_digit)(digits), at_least_one_digit)
    check(prove(squares_sum_non_negative)(without_last), squares_sum_non_negative)
    with pytest.raises(ProofError, match=r"per_step_needs_a_divisor\(n=1, d=0\) raises Zero"):
        check(prove(per_step_needs_a_divisor)(per_step), per_step_needs_a_divisor)
    with pytest.raises(ProofError, match=r"forever: Lean could not prove that it terminates"):
        check(prove(forever_is_zero)(forever), forever_is_zero)
    with pytest.raises(ProofError, match=r"gcd: Lean could not prove that it terminates"):
        check(prove(gcd_of_zero)(gcd), gcd_of_zero)


def test_loop_invariants():
    check(
        prove(loops.positives_minus_count_is_non_negative)(loops.positives_minus_count),
        loops.positives_minus_count_is_non_negative,
    )
    check(
        prove(loops.squares_of_calls_are_non_negative)(loops.squares_of_calls),
        loops.squares_of_calls_are_non_negative,
    )
    with pytest.raises(ProofError, match="raises AssertionError"):
        check(
            prove(loops.running_total_is_non_negative)(loops.running_total),
            loops.running_total_is_non_negative,
        )


@theorem
def filled_age_is_never_negative(age: int | None) -> bool:
    return fill_age(age) >= 0


def next_age(age: int | None) -> int:
    return age + 1  # TypeError on None


@theorem
def next_age_is_bigger(age: int | None) -> bool:
    return next_age(age) > 0 or True


def test_optional_ints():
    check(prove(filled_age_is_never_negative)(fill_age), filled_age_is_never_negative)
    with pytest.raises(ProofError, match="raises TypeError") as e:
        check(prove(next_age_is_bigger)(next_age), next_age_is_bigger)
    assert e.value.counterexample == {"age": None}


@theorem
def reversing_twice_is_identity(s: Segment) -> bool:
    return reversed_segment(reversed_segment(s)) == s


@theorem
def total_is_non_negative(o: Order) -> bool:
    return order_total(o) >= 0


def test_records():
    check(prove(reversing_twice_is_identity)(reversed_segment), reversing_twice_is_identity)
    with pytest.raises(ProofError, match="returns False") as e:
        check(prove(total_is_non_negative)(order_total), total_is_non_negative)
    assert order_total(e.value.counterexample["o"]) < 0


@theorem
def only_rushed_kept(orders: list[Order]) -> bool:
    return all(o.rush for o in rushed(orders))


@theorem
def revenue_is_non_negative(orders: list[Order]) -> bool:
    return revenue(orders) >= 0


def test_lists_of_records():
    check(prove(only_rushed_kept)(rushed), only_rushed_kept)
    with pytest.raises(ProofError, match="returns False") as e:
        check(prove(revenue_is_non_negative)(revenue), revenue_is_non_negative)
    assert revenue(e.value.counterexample["orders"]) < 0


@theorem
def recombines(a: int, b: int) -> bool:
    if b == 0:
        return True
    q, r = div_mod(a, b)
    return q * b + r == a


@theorem
def recombines_without_guard(a: int, b: int) -> bool:
    q, r = div_mod(a, b)
    return q * b + r == a


@theorem
def sorted_pair_is_ordered(x: int, y: int) -> bool:
    lo, hi = sorted_pair(x, y)
    return lo <= hi and (lo, hi) in [(x, y), (y, x)]


def test_tuples():
    check(prove(recombines)(div_mod), recombines)
    check(prove(sorted_pair_is_ordered)(sorted_pair), sorted_pair_is_ordered)
    with pytest.raises(ProofError, match="raises ZeroDivisionError"):
        check(prove(recombines_without_guard)(div_mod), recombines_without_guard)


@theorem
def mean_is_between(a: int, b: int) -> bool:
    return implies(a <= b, a <= mean(a, b) <= b)


@theorem
def average_is_non_negative(xs: list[Fraction]) -> bool:
    if len(xs) == 0:
        return True  # `implies` would still call `average`, which divides by 0
    return average(xs) >= 0


def test_fractions():
    check(prove(mean_is_between)(mean), mean_is_between)
    with pytest.raises(ProofError, match="returns False") as e:
        check(prove(average_is_non_negative)(average), average_is_non_negative)
    assert average(e.value.counterexample["xs"]) < 0


def position(x: int, xs: list[int]) -> int:
    return xs.index(x)


@theorem
def position_is_valid(x: int, xs: list[int]) -> bool:
    return 0 <= position(x, xs) < len(xs)


def test_list_index():
    with pytest.raises(ProofError, match="raises ValueError") as e:
        check(prove(position_is_valid)(position), position_is_valid)
    assert e.value.counterexample["x"] not in e.value.counterexample["xs"]


def is_sane(o: Order) -> bool:
    return o.quantity >= 0 and o.unit_price >= 0


@requires(is_sane)
def subtotal(o: Order) -> int:
    return o.quantity * o.unit_price


def batch(orders: list[Order]) -> int:
    return sum(subtotal(o) for o in orders)


@theorem
def batch_is_non_negative(orders: list[Order]) -> bool:
    return batch(orders) >= 0


@theorem
def sane_batch_is_non_negative(orders: list[Order]) -> bool:
    if not all(is_sane(o) for o in orders):
        return True  # `subtotal` would raise PreconditionError
    return batch(orders) >= 0


@theorem
def subtotal_doubled_is_even(o: Order) -> bool:
    return subtotal(o) * 2 % 2 == 0  # true of every product, but the call can raise


def test_requires():
    assert subtotal(Order(2, 3, False, None, [])) == 6
    with pytest.raises(PreconditionError, match="does not satisfy is_sane"):
        subtotal(Order(-1, 3, False, None, []))
    # A caller's proof accounts for the check: unguarded, it raises.
    with pytest.raises(ProofError, match="raises PreconditionError"):
        check(prove(batch_is_non_negative)(batch), batch_is_non_negative)
    check(prove(sane_batch_is_non_negative)(batch), sane_batch_is_non_negative)
    # So does a proof of the checked function itself, though the body never raises.
    with pytest.raises(ProofError, match="raises PreconditionError"):
        check(prove(subtotal_doubled_is_even)(subtotal), subtotal_doubled_is_even)


def is_even(x: int) -> bool:
    return x % 2 == 0


@theorem
def halving_never_overshoots(x: int) -> bool:
    return halve(x) * 2 <= x  # true of `//`, but odd `x` raises PreconditionError


@requires(is_even)
@prove(halving_never_overshoots)  # registers the raw function; the module binds the wrapper
def halve(x: int) -> int:
    return x // 2


def test_requires_above_prove_keeps_the_precondition():
    proof = _prove.Proof(inspect.unwrap(halve), halving_never_overshoots, None)
    with pytest.raises(ProofError, match=r"halving_never_overshoots\(x=.*\) raises Precondition"):
        _prove.run(proof, frozen=False)


LIMIT: Final = 10


def capped(x: int, enabled: bool) -> int:
    if enabled:
        return min(x, LIMIT)
    return x


@theorem
def capped_bounds(x: int, enabled: bool) -> bool:
    return implies(enabled, capped(x, enabled) <= LIMIT) and implies(
        not enabled, capped(x, enabled) == x
    )


@theorem
def capped_always_at_most_limit(x: int, enabled: bool) -> bool:
    return capped(x, enabled) <= LIMIT


def test_bool_parameters_and_final_constants():
    check(prove(capped_bounds)(capped), capped_bounds)


def test_counterexample_with_a_bool_parameter():
    with pytest.raises(ProofError) as e:
        check(prove(capped_always_at_most_limit)(capped), capped_always_at_most_limit)
    found = e.value.counterexample
    assert found is not None and found["enabled"] is False
    assert capped_always_at_most_limit(**found) is False


def square(x: int) -> int:
    return x * x


@theorem
def squares_are_non_negative(x: int, y: int) -> bool:
    return square(x) >= 0 and square(x - y) + x * y * (x * y) >= 0


def test_non_linear_facts_need_no_tactic():
    check(prove(squares_are_non_negative)(square), squares_are_non_negative)


def test_helpers_and_nested_functions():
    def is_between(lo: int, x: int, hi: int) -> bool:
        return lo <= x and x <= hi  # noqa: PLR1716 (exercises `and`)

    def sign(x: int) -> int:
        if x > 0:
            return 1
        if x < 0:
            return -1
        return 0

    @theorem
    def sign_times_self(x: int) -> bool:
        return is_between(0, sign_magnitude(x), abs(x))

    @prove(sign_times_self)
    def sign_magnitude(x: int) -> int:
        return sign(x) * x

    check(sign_magnitude)
    assert sign_magnitude(-5) == 5


def test_counterexample_before_the_target_is_bound():
    @theorem
    def bounded(a: int, b: int, c: int, d: int) -> bool:
        return add_four(a, b, c, d) < 0

    # During decoration the theorem's closure still has an empty cell.
    def check_now(func):
        check(prove(bounded)(func))
        return func

    with pytest.raises(ProofError) as error:

        @check_now
        def add_four(a: int, b: int, c: int, d: int) -> int:
            return a + b + c + d

    assert sum(error.value.counterexample.values()) >= 0


def test_counterexample_preserves_tuple_and_shape_types():
    def first(pair: tuple[int]) -> int:
        return pair[0]

    @theorem
    def fits_shape(pair: tuple[int], shape: tuple[int, ...]) -> bool:
        return 0 <= first(pair) < len(shape)

    with pytest.raises(ProofError) as error:
        check(prove(fits_shape)(first))
    assert error.value.counterexample == {"pair": (0,), "shape": ()}


class Price(BaseModel):
    """A strict fractional bound outside the ordinary counterexample probes."""

    model_config = ConfigDict(frozen=True, strict=True)
    value: Fraction = Field(gt=Fraction(101, 2), strict=True)


def discounted(p: Price) -> Fraction:
    return p.value / 2


@theorem
def cheap(p: Price) -> bool:
    return discounted(p) < 25


def test_counterexample_uses_model_boundaries():
    with pytest.raises(ProofError) as error:
        check(prove(cheap)(discounted))
    p = error.value.counterexample["p"]
    assert isinstance(p, Price)
    assert not cheap(p)
