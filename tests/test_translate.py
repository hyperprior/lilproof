"""Python outside the translatable subset is rejected, never translated loosely."""

import functools
import runpy
from dataclasses import dataclass
from fractions import Fraction
from typing import Final, Literal, NamedTuple

import loops
import numpy as np
import pytest
from numpy.typing import NDArray
from pydantic import BaseModel, ConfigDict, Field, field_validator

from lilproof import Unsupported, fits, prove, requires, theorem, to_lean

LIMIT = 10
SCALE: Final = 3


def true_div(x: int) -> int:
    return x / 2


def while_loop(x: int) -> int:
    while x > 0:
        x -= 1
    return x


def loop_with_break(x: int) -> int:
    total = 0
    for i in range(x):
        if i > 3:
            break
        total += i
    return total


def loop_with_else(x: int) -> int:
    for _ in range(3):
        x += 1
    else:  # noqa: PLW0120 (exercises the rejection)
        x = 0
    return x


def ping(x: int) -> int:
    if x <= 0:
        return 0
    return pong(x - 1)


def pong(x: int) -> int:
    return ping(x)


def uses_global(x: int) -> int:
    return x + LIMIT


def maybe_unassigned(x: int) -> int:
    if x > 0:
        y = 1
    return y


def falls_off_the_end(x: int) -> int:
    if x > 0:
        return 1


def float_param(x: float) -> int:
    return 0


def keyword_call(x: int) -> int:
    return max(x, 0, key=None)


def truthiness(x: int) -> int:
    if x:
        return 1
    return 0


def bool_arithmetic(x: int) -> int:
    return (x > 0) + 1


def negative_power(x: int) -> int:
    return x**-1


def passthrough(f):
    @functools.wraps(f)
    def inner(*args):
        return f(*args)

    return inner


@passthrough
def wrapped(x: int) -> int:
    return x


class Pair(NamedTuple):
    a: int
    b: int


@dataclass
class Mutable:
    a: int


@dataclass(frozen=True)
class WithMethod:
    a: int

    def double(self) -> int:
        return 2 * self.a


@dataclass(frozen=True)
class WithDefault:
    a: int = 0


@dataclass(frozen=True)
class Base:
    a: int


@dataclass(frozen=True)
class Child(Base):
    b: int


class Lax(BaseModel):
    model_config = ConfigDict(frozen=True)
    a: int = Field(ge=0)


class Validated(BaseModel):
    model_config = ConfigDict(frozen=True, strict=True)
    a: int

    @field_validator("a")
    @classmethod
    def positive(cls, v: int) -> int:
        return abs(v)


class Aliased(BaseModel):
    model_config = ConfigDict(frozen=True, strict=True)
    a: int = Field(alias="b")


class Defaulted(BaseModel):
    model_config = ConfigDict(frozen=True, strict=True)
    a: int = Field(default=0, ge=0)


class Even(BaseModel):
    model_config = ConfigDict(frozen=True, strict=True)
    a: int = Field(multiple_of=2)


class Lowered(BaseModel):
    model_config = ConfigDict(frozen=True, strict=True, str_to_lower=True)
    s: str


class Mixed(BaseModel):
    model_config = ConfigDict(frozen=True, strict=True)
    a: Literal[1, "one"]


class Holder(BaseModel):
    model_config = ConfigDict(frozen=True, strict=True)
    pair: Pair


class Share(BaseModel):
    model_config = ConfigDict(frozen=True, strict=True)
    q: Fraction = Field(ge=0)


def lax_model(x: int) -> int:
    return Lax(a=x).a


def validated_model(x: int) -> int:
    return Validated(a=x).a


def aliased_model(x: int) -> int:
    return Aliased(b=x).a


def defaulted_model(x: int) -> int:
    return Defaulted(a=x).a


def multiple_of(x: int) -> int:
    return Even(a=x).a


def lowered_model(x: int) -> int:
    return len(Lowered(s="A").s) + x


def mixed_literal(x: int) -> int:
    return Mixed(a=x).a


def record_in_model(x: int) -> int:
    return Holder(pair=Pair(x, x)).pair.a


def int_for_fraction_field(x: int) -> int:
    return Share(q=x).q.numerator


def positional_model(x: int) -> int:
    return Share(Fraction(x)).q.numerator


def int_array(x: int) -> int:
    return int_array_shape(np.zeros((x, 2)))


def int_array_shape(a: NDArray[np.int64]) -> int:
    return a.ndim


def array_element(x: int) -> int:
    return np.zeros((x, 2))[0]


def array_huge_scalar(x: int) -> int:
    return (np.zeros((x, 2)) + 10**30).ndim


def array_float_scalar(x: int) -> int:
    return (np.zeros((x, 2)) + x).ndim


def array_dtype(x: int) -> int:
    return np.zeros((x, 2)).dtype


def array_sum(x: int) -> int:
    return np.sum(np.zeros((x, 2))).ndim


def array_keyword(x: int) -> int:
    return np.zeros((x, 2), dtype=np.float32).ndim


def shape_is_no_list(x: int) -> bool:
    return np.zeros((x, 2)).shape == [x, 2]


def shape_from_list(x: int) -> int:
    return np.zeros([x, 2]).ndim


def shape_is_no_empty_list(x: int) -> bool:
    return np.zeros(x).shape[1:] == []


def numpy_shadowed(x: int) -> int:
    y = np.zeros(x)  # noqa: F823 (`np` is local throughout: UnboundLocalError here)
    np = 1  # noqa: F841
    return y.ndim


def maximum_of_ints(x: int) -> int:
    return np.maximum(2, 3).ndim + x


def array_in_place(x: int) -> int:
    a = np.zeros((x, 1))
    a += np.zeros((x, 3))  # NumPy raises: in place, `a` cannot grow
    return a.ndim


def len_shadowed(x: int) -> int:
    n = len([x])  # noqa: F823 (`len` is local throughout: UnboundLocalError here)
    len = 1  # noqa: F841
    return n


def fits_of_int(x: int) -> bool:
    return fits(x)


def mutable_record(x: int) -> int:
    return Mutable(x).a


def record_with_method(x: int) -> int:
    return WithMethod(x).a


def record_with_default(x: int) -> int:
    return WithDefault(x).a


def record_with_base(x: int) -> int:
    return Child(x, x).b


def unknown_field(x: int) -> int:
    return Pair(x, x).c


def int_attribute(x: int) -> int:
    return x.real


def ordered_records(x: int) -> int:
    return 1 if Pair(x, 0) < Pair(x, 1) else 0


def missing_field(x: int) -> int:
    return Pair(x).a


def tuple_index_not_literal(x: int) -> int:
    return (x, x)[x]


def tuple_index_out_of_range(x: int) -> int:
    return (x, x)[2]  # noqa: PLE0643 (exercises the rejection)


def unpack_wrong_arity(x: int) -> int:
    a, b = (x, x, x)
    return a + b


def variable_length_tuple(xs: tuple[str, ...]) -> int:
    return 0


def ordered_tuples(x: int) -> int:
    return 1 if (x, 0) < (x, 1) else 0


def int_where_fraction(x: int) -> int:
    return half(x).numerator


def half(q: Fraction) -> Fraction:
    return q / 2


def mixed_max(x: int) -> int:
    return (max(x, Fraction(1, 2)) * 2).numerator


def fraction_sum(x: int) -> int:
    return sum([Fraction(x)]).numerator


def wrong_precondition(x: int, y: int) -> bool:
    return x > y


@requires(wrong_precondition)
def checked(x: int) -> int:
    return x


def calls_checked(x: int) -> int:
    return checked(x)


def str_case(x: int) -> int:
    return len("Ab".upper()) + x


def str_times(x: int) -> int:
    return len("ab" * x)


def surrogate(x: int) -> int:
    return len("\ud800") + x


# The theorems call `TARGET`, which each test points at the function under test.
@theorem
def one_arg(x: int) -> bool:
    return TARGET(x) == TARGET(x)


TARGET = None


@pytest.mark.parametrize(
    ("func", "reason"),
    [
        (true_div, "float"),
        (while_loop, "`while` loops"),
        (loop_with_break, "`break`"),
        (loop_with_else, "without `else`"),
        (pong, "recursion through other functions"),
        (uses_global, "`Final` module constants"),
        (maybe_unassigned, "may be unassigned"),
        (falls_off_the_end, "not every path returns"),
        (float_param, "must be annotated `int`"),
        (keyword_call, "keyword arguments"),
        (mutable_record, "frozen dataclass"),
        (lax_model, r"ConfigDict\(frozen=True, strict=True\)"),
        (int_array, "must be annotated"),
        (array_element, "only a list, a str or a range can be indexed"),
        (array_huge_scalar, "a small int literal"),
        (array_float_scalar, "a small int literal"),
        (array_dtype, "`shape`, `ndim`, `size` and `T`"),
        (array_sum, "`np.zeros`, `np.ones`, `np.matmul`"),
        (array_keyword, "takes no keyword arguments"),
        (shape_is_no_list, "compare ints"),
        (shape_from_list, "a shape is a tuple of ints"),
        (shape_is_no_empty_list, "compare ints"),
        (numpy_shadowed, "unsupported expression"),
        (maximum_of_ints, "needs an array operand"),
        (fits_of_int, "expected a tuple"),
        (len_shadowed, "may be unassigned here"),
        (array_in_place, "not updated in place"),
        (validated_model, "no validators"),
        (aliased_model, "a default or an alias"),
        (defaulted_model, "a default or an alias"),
        (multiple_of, "MultipleOf.* is not supported"),
        (lowered_model, r"ConfigDict\(frozen=True, strict=True\)"),
        (mixed_literal, "a `Literal` of strs or of ints"),
        (record_in_model, "a `Literal` of strs or of ints, a list of those, or a model"),
        (int_for_fraction_field, "Fraction field `q` takes a Fraction"),
        (positional_model, "does not match Share's fields"),
        (record_with_method, "only declare fields"),
        (record_with_default, "only declare fields"),
        (record_with_base, "no base class"),
        (unknown_field, "only a record's fields"),
        (int_attribute, "only a record's fields"),
        (ordered_records, "compare ints"),
        (missing_field, "does not match Pair's fields"),
        (tuple_index_not_literal, "with a literal"),
        (tuple_index_out_of_range, "with a literal"),
        (unpack_wrong_arity, "can unpack only a tuple of 2"),
        (variable_length_tuple, "must be annotated"),
        (ordered_tuples, "compare ints"),
        (int_where_fraction, "expected a Fraction, not an int"),
        (mixed_max, "ints and Fractions mixed"),
        (fraction_sum, "with a start"),
        (calls_checked, "must take checked's parameters"),
        (str_case, "unsupported expression"),
        (str_times, "expected an int, not a str"),
        (surrogate, "lone surrogate"),
        (truthiness, "expected a bool"),
        (bool_arithmetic, "expected an int"),
        (negative_power, "non-negative integer literal"),
        (wrapped, "wrapped by another decorator"),
    ],
)
def test_rejects(func, reason, monkeypatch):
    monkeypatch.setitem(globals(), "TARGET", func)

    with pytest.raises(Unsupported, match=reason) as e:
        to_lean(func, one_arg)
    assert __file__ in str(e.value)


@pytest.mark.parametrize(
    ("func", "theorem", "reason"),
    [
        (loops.raising_invariant, loops.calls_raising_invariant, "invariant must not be able"),
        (loops.stray_assert, loops.calls_stray_assert, "unsupported statement"),
    ],
)
def test_rejects_asserts(func, theorem, reason):
    with pytest.raises(Unsupported, match=reason) as e:
        to_lean(func, theorem)
    assert loops.__file__ in str(e.value)


def test_rejects_source_edited_after_import(tmp_path, monkeypatch):
    path = tmp_path / "edited.py"
    path.write_text(
        "from __future__ import annotations\n\nfrom lilproof import theorem\n\n"
        "@theorem\ndef claim(x: int) -> bool:\n    return f(x) >= x\n\n"
        "def f(x: int) -> int:\n    return x + 1\n"
    )
    monkeypatch.syspath_prepend(str(tmp_path))
    import edited

    assert "«x» + (1 : Int)" in to_lean(edited.f, edited.claim)
    path.write_text(path.read_text().replace("x + 1", "x + 10"))
    with pytest.raises(Unsupported, match="source file has changed"):
        to_lean(edited.f, edited.claim)


def unmarked(x: int) -> bool:
    return x >= 0


def no_return_annotation(x: int):
    return x >= 0


def with_default(x: int = 0) -> bool:
    return x >= 0


def unannotated(x) -> bool:
    return x >= 0


def star_args(*xs: int) -> bool:
    return len(xs) >= 0


def test_prove_takes_only_theorems():
    with pytest.raises(TypeError, match="`unmarked` is not a theorem: decorate it with @theorem"):
        prove(unmarked)
    with pytest.raises(TypeError, match="`unmarked` is not a theorem"):
        to_lean(unmarked, unmarked)
    with pytest.raises(TypeError, match="`unmarked` is not a theorem"):
        prove(one_arg, using=[unmarked])


@pytest.mark.parametrize(
    ("func", "reason"),
    [
        (no_return_annotation, "annotated `-> bool`"),
        (with_default, "`x: int = 0` must be a plain positional one"),
        (unannotated, "`x` must be annotated"),
        (star_args, r"`\*xs: int` must be a plain positional one"),
    ],
)
def test_theorem_rejects(func, reason):
    with pytest.raises(TypeError, match=reason) as e:
        theorem(func)
    assert __file__ in str(e.value)
    assert not hasattr(func, "__lilproof_theorem__")


def test_theorem_rejects_lambdas():
    with pytest.raises(TypeError, match="defined with `def`"):
        theorem(lambda x: x >= 0)


def scaled(x: int) -> int:
    return x * SCALE


def test_final_constant_is_its_value_and_must_not_change(monkeypatch):
    monkeypatch.setitem(globals(), "TARGET", scaled)
    assert "(«x» * (3 : Int))" in to_lean(scaled, one_arg)
    monkeypatch.setitem(globals(), "SCALE", 4)
    with pytest.raises(Unsupported, match="reassigned"):
        to_lean(scaled, one_arg)


async def coroutine(x: int) -> bool:
    return x > 0


def generator(x: int) -> bool:
    yield x > 0


@pytest.mark.parametrize("func", [coroutine, generator])
def test_theorem_rejects_async_and_generator_functions(func):
    with pytest.raises(TypeError, match="coroutine or generator"):
        theorem(func)


def test_theorem_must_reach_the_target():
    @theorem
    def non_negative_square(x: int) -> bool:
        return x * x >= 0

    with pytest.raises(Unsupported, match="the theorem never calls unmarked"):
        to_lean(unmarked, non_negative_square)


@pytest.mark.parametrize(
    ("expression", "reason"),
    [
        ("[x, True]", "a list's items"),
        ("[[i] for i in range(x)]", r"a list of list\[int\]s"),
        ("(range(x), x)", "a tuple's items"),
        ("(x, x)[:1]", "only a list or a str can be sliced"),
        ("[x, x][::-1]", "slices with a step"),
        ("x if x > 0 else False", "expected an int"),
        ("''.join([x])", "join needs strs"),
        ("(x,).count(x)", "only a list's"),
        ("x()", "cannot call a local"),
        ("Fraction('1')", "built from ints and Fractions"),
        ("sum([x], Fraction(0))", "the start must be"),
        ("sum(['1'])", "expected ints or Fractions"),
        ("len(i for i in range(x))", "a generator has no len"),
        ("len(x)", "only a list, a range or a generator"),
        ("any([True])", "needs a comprehension"),
        ("min()", "needs an iterable"),
        ("abs(x, x)", "abs takes one argument"),
        ("fits((x,), (x,))", "fits takes one shape"),
        ("implies(x > 0)", "implies takes two arguments"),
        ("round(x)", "not a function lilproof can translate"),
        ("helper(x, x)", "helper takes 1 arguments"),
    ],
)
def test_rejects_unsupported_expressions(expression, reason, tmp_path):
    # Give each expression a real file so the diagnostic can point to the offending line.
    path = tmp_path / "invalid.py"
    path.write_text(
        "from fractions import Fraction\n"
        "from lilproof import fits, implies, theorem\n"
        "def helper(x: int) -> int: return x\n"
        "@theorem\ndef claim(x: int) -> bool: return target(x) == 0\n"
        f"def target(x: int) -> int:\n    return {expression}\n"
    )
    namespace = runpy.run_path(str(path))
    with pytest.raises(Unsupported, match=reason) as exc:
        to_lean(namespace["target"], namespace["claim"])
    assert f"{path}:7" in str(exc.value)
