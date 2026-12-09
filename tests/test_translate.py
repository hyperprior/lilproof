"""Python outside the translatable subset is rejected, never translated loosely."""

import functools
from typing import Final

import pytest

from lilproof import Unsupported, to_lean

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


def recursive(x: int) -> int:
    if x <= 0:
        return 0
    return recursive(x - 1)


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


# The theorems call `TARGET`, which each test points at the function under test.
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
        (recursive, "recursion"),
        (uses_global, "`Final` module constants"),
        (maybe_unassigned, "may be unassigned"),
        (falls_off_the_end, "not every path returns"),
        (float_param, "must be annotated `int`"),
        (keyword_call, "unsupported expression"),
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


def test_rejects_source_edited_after_import(tmp_path, monkeypatch):
    path = tmp_path / "edited.py"
    path.write_text(
        "from __future__ import annotations\n\n"
        "def theorem(x: int) -> bool:\n    return f(x) >= x\n\n"
        "def f(x: int) -> int:\n    return x + 1\n"
    )
    monkeypatch.syspath_prepend(str(tmp_path))
    import edited

    assert "«x» + (1 : Int)" in to_lean(edited.f, edited.theorem)
    path.write_text(path.read_text().replace("x + 1", "x + 10"))
    with pytest.raises(Unsupported, match="source file has changed"):
        to_lean(edited.f, edited.theorem)


def scaled(x: int) -> int:
    return x * SCALE


def test_final_constant_is_its_value_and_must_not_change(monkeypatch):
    monkeypatch.setitem(globals(), "TARGET", scaled)
    assert "(«x» * (3 : Int))" in to_lean(scaled, one_arg)
    monkeypatch.setitem(globals(), "SCALE", 4)
    with pytest.raises(Unsupported, match="reassigned"):
        to_lean(scaled, one_arg)
