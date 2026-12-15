"""Translate a pure, integer-only subset of Python into Lean 4.

Python `int` and Lean `Int` are both unbounded, so every construct accepted
here means the same thing on both sides. Anything else raises `Unsupported`
rather than being translated approximately.
"""

from __future__ import annotations
import __future__

import ast
import builtins
import contextlib
import dataclasses
import fractions
import functools
import hashlib
import inspect
import itertools
import linecache
import sys
import textwrap
import types
import typing
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, field


class _ListOf(str):
    """A list type: its Lean type, `List T`, which also carries `T`."""

    elem: str


def _list(elem: str | None) -> _ListOf | None:
    """`list[elem]`, for elements lilproof can hold in a list: ints, `int | None`s,
    Fractions, strs, records and tuples. None for others (bools, nested lists)."""
    if elem not in (INT, OPT, FRAC, STR) and not isinstance(elem, (_Record, _TupleOf)):
        return None
    lean = _lean_type(elem)
    typ = _ListOf(f"List ({lean})" if " " in lean else f"List {lean}")
    typ.elem = elem
    return typ


class _TupleOf(str):
    """A fixed-size tuple type: its Lean type, `(A × B × ...)` (nested to the
    right, as `_tuple` builds values), which also carries its item types."""

    items: tuple[str, ...]


def _tuple_type(items: list[str | None]) -> _TupleOf | None:
    """`tuple[A, B, ...]` of at least one item lilproof can translate."""
    if not items or any(t is None or t == RANGE for t in items):
        return None
    typ = _TupleOf("(" + " × ".join(map(_lean_type, items)) + ")")
    typ.items = tuple(items)
    return typ


INT, PROP = "Int", "Prop"
RANGE = "range"  # range(...): iterated like a list of ints, but no list operations
OPT = "Option Int"  # int | None
FRAC = "Rat"  # fractions.Fraction
# A Python str is a sequence of code points: a list of Lean `Char`s (Unicode
# scalar values; a str with a lone surrogate has no Lean counterpart).
STR = "str"
# A NumPy float array is translated as its shape: no element can be read, so
# nothing proved depends on its values (see `_Translator.array_op`).
ARRAY = "NDArray"
# A shape (`x.shape`, `tuple[int, ...]`): a tuple of ints of any length. Lean's
# `List Int` written apart from `list[int]`'s, which a tuple never equals.
SHAPE = _ListOf("(List Int)")
SHAPE.elem = INT
NAMESPACE = "LilProof"

_TYPES = {"int": INT, "bool": PROP, "str": STR}
_PYTHON = {
    INT: "int",
    PROP: "bool",
    RANGE: "range",
    OPT: "int | None",
    FRAC: "Fraction",
    STR: "str",
    ARRAY: "NDArray",
}
_LEAN_TYPES = {
    INT: "Int",
    PROP: "Bool",
    RANGE: "List Int",
    OPT: "Option Int",
    FRAC: "Rat",
    ARRAY: "List Int",
    STR: "List Char",
}
_NONE = "(none : Option Int)"


class _Record(str):
    """A frozen dataclass, NamedTuple or pydantic model, as a type: the name of
    its Lean `structure`, which also carries its class and `(field, type)`s, and
    a model's field constraints `(field, kind, value)` (kind `ge`, `gt`, `le`,
    `lt`, `min_len`, `max_len`, or `in` for a `Literal`'s values)."""

    cls: type
    fields: tuple[tuple[str, str], ...]
    origin: Origin
    constraints: tuple[tuple[str, str, object], ...] = ()


def _lean_type(typ: str) -> str:
    return _LEAN_TYPES.get(typ, typ)  # a list's or record's type is its Lean type


def _python(typ: str) -> str:
    if typ == SHAPE:
        return "tuple[int, ...]"
    if isinstance(typ, _ListOf):
        return f"list[{_python(typ.elem)}]"
    if isinstance(typ, _TupleOf):
        return f"tuple[{', '.join(map(_python, typ.items))}]"
    return _PYTHON.get(typ) or typ.cls.__name__


def _a(typ: str) -> str:
    """`typ`'s Python name with its article: "an int", "a Fraction"."""
    name = _python(typ)
    return f"{'an' if name[0] in 'aeiou' else 'a'} {name}"


LIST = _list(INT)  # list[int]


def _as_value(code: str, typ: str) -> str:
    """`code` as a Lean value: `bool`s are `Prop`s in expressions, `Bool`s as values."""
    return f"(decide {code})" if typ == PROP else code


def _from_value(var: str, typ: str) -> tuple[str, str]:
    """What a Python name bound to the Lean value `var` translates to."""
    return (f"({var} = true)", PROP) if typ == PROP else (var, typ)


_ARITH = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}
_COMPARE = {
    ast.Lt: "<",
    ast.LtE: "≤",
    ast.Gt: ">",
    ast.GtE: "≥",
    ast.Eq: "=",
    ast.NotEq: "≠",
}


class Unsupported(Exception):
    """A function uses Python outside the subset lilproof can translate."""


def implies(p: bool, q: bool) -> bool:
    """`p → q`. Use it in a theorem to state a precondition."""
    return (not p) or q


def fits(shape: tuple[int, ...]) -> bool:
    """Whether NumPy (2, on a 64-bit platform) can make a float64 array of `shape`
    without raising ValueError: at most 64 dimensions, each in [0, 2**63 - 1], and 8
    bytes times the product of the nonzero ones at most 2**63 - 1. Guard a theorem
    about arrays sized by its parameters with it: NumPy raises for larger ones."""
    size = 8
    for d in shape:
        if not 0 <= d <= 2**63 - 1:
            return False
        size *= d or 1
    return len(shape) <= 64 and size <= 2**63 - 1


def lean_name(name: str) -> str:
    # «» quotes any identifier, so Python names never clash with Lean keywords.
    return f"«{name}»"


@dataclass(frozen=True)
class Origin:
    """Where a generated Lean declaration came from in Python."""

    file: str
    line: int
    name: str

    def __str__(self) -> str:
        return f"{self.file}:{self.line}: {self.name}"


@dataclass(frozen=True)
class _Function:
    obj: types.FunctionType
    name: str
    params: tuple[tuple[str, str], ...]  # (name, INT or PROP)
    returns: str
    body: list[ast.stmt]
    assigned: frozenset[str]
    origin: Origin
    requires: types.FunctionType | None = None  # checked on each call (`lilproof.requires`)


@dataclass
class _ArrayOp:
    """A NumPy operation on shapes: its Lean value and type, what NumPy needs of
    the shapes to raise nothing, and the operands Python evaluates first."""

    code: str
    typ: str
    checks: list[str]
    operands: list[ast.expr]


@dataclass
class Declaration:
    origin: Origin
    text: str


@dataclass
class Program:
    """A generated Lean file proving one theorem about one function."""

    theorem: str
    origin: Origin
    declarations: list[Declaration] = field(default_factory=list)
    params: tuple[tuple[str, str], ...] = ()  # the theorem's (name, INT or PROP)
    # Each lemma proved first: its function, its params, and its declaration.
    lemmas: list[tuple[types.FunctionType, tuple[tuple[str, str], ...], Declaration]] = field(
        default_factory=list
    )

    @property
    def source(self) -> str:
        """The program, importing the header (`HEADER_MODULE`, compiled once)."""
        return self._with(_PREAMBLE)

    @property
    def standalone(self) -> str:
        """The program with the header inlined: one file Lean checks as it is."""
        return self._with(_HEADER_BODY)

    def _with(self, header: str) -> str:
        parts = [header]
        parts += [d.text for d in self.declarations]
        parts.append(f"end {NAMESPACE}\n")
        parts.append(f"#print axioms {NAMESPACE}.{lean_name(self.theorem)}\n")
        return "\n".join(parts)

    def origin_of_line(self, line: int) -> Origin:
        """The Python origin of a 1-based line of `source`."""
        d = self.declaration_of_line(line)
        return self.origin if d is None else d.origin

    def declaration_of_line(self, line: int) -> Declaration | None:
        """The declaration a 1-based line of `source` is in, if any."""
        start = _PREAMBLE.count("\n") + 2  # the first line after the preamble's blank line
        for d in self.declarations:
            size = d.text.count("\n") + 1  # the declaration and the blank line after it
            if line < start + size:
                return d
            start += size
        return None


# Locals the Python assigns but never reads would each draw a warning;
# `decide` on a long statement needs a `Decidable` instance as large as it,
# and elaborating a long `and` chain recurses as deep as it is long.
# Options apply per file, so programs set them too.
_OPTIONS = """\
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
"""

# The lemmas give `grind` facts it cannot derive itself (its arithmetic is
# linear): the signs of products and squares, and how `/` and `%` relate for
# any divisor. `grind_pattern` makes it apply them to every matching term.
# Their names contain `'`, so no Python name can clash.
_HEADER = f"""\
{_OPTIONS}namespace {NAMESPACE}

theorem «lilproof'mul_self_nonneg» (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
grind_pattern «lilproof'mul_self_nonneg» => a * a
theorem «lilproof'mul_nonneg» (a b : Int) : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := Int.mul_nonneg
grind_pattern «lilproof'mul_nonneg» => a * b
theorem «lilproof'mul_pos» (a b : Int) : 0 < a → 0 < b → 0 < a * b := Int.mul_pos
grind_pattern «lilproof'mul_pos» => a * b
theorem «lilproof'mul_nonpos» (a b : Int) : 0 ≤ a → b ≤ 0 → a * b ≤ 0 :=
  Int.mul_nonpos_of_nonneg_of_nonpos
grind_pattern «lilproof'mul_nonpos» => a * b
theorem «lilproof'pow_two» (a : Int) : a ^ 2 = a * a := by simp [Int.pow_succ, Int.pow_zero]
grind_pattern «lilproof'pow_two» => a ^ 2
theorem «lilproof'rat_mul_self_nonneg» (a : Rat) : 0 ≤ a * a := by
  rcases (Rat.le_total : (0 : Rat) ≤ a ∨ a ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have := Rat.mul_nonneg h' h'
    grind
grind_pattern «lilproof'rat_mul_self_nonneg» => a * a
theorem «lilproof'rat_pow_two» (a : Rat) : a ^ 2 = a * a := by grind
grind_pattern «lilproof'rat_pow_two» => a ^ 2
theorem «lilproof'ediv_add_emod» (a b : Int) : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
grind_pattern «lilproof'ediv_add_emod» => a / b
grind_pattern «lilproof'ediv_add_emod» => a % b
theorem «lilproof'emod_nonneg» (a b : Int) : b ≠ 0 → 0 ≤ a % b := Int.emod_nonneg a
grind_pattern «lilproof'emod_nonneg» => a % b
theorem «lilproof'emod_lt» (a b : Int) : b ≠ 0 → a % b < b.natAbs := fun h => Int.emod_lt a h
grind_pattern «lilproof'emod_lt» => a % b
theorem «lilproof'ediv_le_self» (a b : Int) : 0 ≤ a → a / b ≤ a := Int.ediv_le_self b
grind_pattern «lilproof'ediv_le_self» => a / b
theorem «lilproof'ediv_nonneg» (a b : Int) : 0 ≤ a → 0 ≤ b → 0 ≤ a / b := Int.ediv_nonneg
grind_pattern «lilproof'ediv_nonneg» => a / b
-- Dividing by the same positive number keeps order (`x // w <= y // w`).
theorem «lilproof'ediv_mono» (a c b : Int) : 0 < b → a ≤ c → a / b ≤ c / b :=
  Int.ediv_le_ediv
grind_pattern «lilproof'ediv_mono» => a / b, c / b
theorem «lilproof'fdiv_mono» (a c b : Int) : 0 < b → a ≤ c → Int.fdiv a b ≤ Int.fdiv c b := by
  intro hb h
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hb), Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hb)]
  exact Int.ediv_le_ediv hb h
grind_pattern «lilproof'fdiv_mono» => Int.fdiv a b, Int.fdiv c b
-- `min(xs)` and `max(xs)` bound every element (`getD`'s default is unreachable:
-- they raise on `[]`).
theorem «lilproof'min_le» (xs : List Int) (x : Int) : x ∈ xs → (xs.min?).getD 0 ≤ x := by
  intro h
  cases hm : xs.min? with
  | none => simp_all
  | some a => exact (List.le_min?_iff hm).mp (Int.le_refl a) x h
grind_pattern «lilproof'min_le» => x ∈ xs, xs.min?
theorem «lilproof'le_max» (xs : List Int) (x : Int) : x ∈ xs → x ≤ (xs.max?).getD 0 := by
  intro h
  cases hm : xs.max? with
  | none => simp_all
  | some a => exact (List.max?_le_iff hm).mp (Int.le_refl a) x h
grind_pattern «lilproof'le_max» => x ∈ xs, xs.max?
theorem «lilproof'rat_min_le» (xs : List Rat) (x : Rat) : x ∈ xs → (xs.min?).getD 0 ≤ x := by
  intro h
  cases hm : xs.min? with
  | none => simp_all
  | some a => exact (List.le_min?_iff hm).mp Rat.le_refl x h
grind_pattern «lilproof'rat_min_le» => x ∈ xs, xs.min?
theorem «lilproof'rat_le_max» (xs : List Rat) (x : Rat) : x ∈ xs → x ≤ (xs.max?).getD 0 := by
  intro h
  cases hm : xs.max? with
  | none => simp_all
  | some a => exact (List.max?_le_iff hm).mp Rat.le_refl x h
grind_pattern «lilproof'rat_le_max» => x ∈ xs, xs.max?
-- `min(xs)` / `max(xs)` of a non-empty list is one of its elements.
theorem «lilproof'min_mem» (xs : List Int) : xs ≠ [] → (xs.min?).getD 0 ∈ xs := by
  intro h; cases hm : xs.min? with
  | none => simp_all
  | some a => exact List.min?_mem hm
grind_pattern «lilproof'min_mem» => (xs.min?).getD 0
theorem «lilproof'max_mem» (xs : List Int) : xs ≠ [] → (xs.max?).getD 0 ∈ xs := by
  intro h; cases hm : xs.max? with
  | none => simp_all
  | some a => exact List.max?_mem hm
grind_pattern «lilproof'max_mem» => (xs.max?).getD 0
theorem «lilproof'rat_min_mem» (xs : List Rat) : xs ≠ [] → (xs.min?).getD 0 ∈ xs := by
  intro h; cases hm : xs.min? with
  | none => simp_all
  | some a => exact List.min?_mem hm
grind_pattern «lilproof'rat_min_mem» => (xs.min?).getD 0
theorem «lilproof'rat_max_mem» (xs : List Rat) : xs ≠ [] → (xs.max?).getD 0 ∈ xs := by
  intro h; cases hm : xs.max? with
  | none => simp_all
  | some a => exact List.max?_mem hm
grind_pattern «lilproof'rat_max_mem» => (xs.max?).getD 0
-- For induction over a list: `min`, `max`, `sum` and `len` of `x :: t` in terms of `t`'s.
-- (`grind` treats a product as an atom, so `len(x :: t) * m` is expanded explicitly.)
theorem «lilproof'max_cons» (x : Int) (t : List Int) :
    (x :: t).max?.getD 0 = if t = [] then x else max x (t.max?.getD 0) := by
  cases t <;> simp [List.max?_cons]
grind_pattern «lilproof'max_cons» => (x :: t).max?.getD 0
theorem «lilproof'min_cons» (x : Int) (t : List Int) :
    (x :: t).min?.getD 0 = if t = [] then x else min x (t.min?.getD 0) := by
  cases t <;> simp [List.min?_cons]
grind_pattern «lilproof'min_cons» => (x :: t).min?.getD 0
theorem «lilproof'rat_max_cons» (x : Rat) (t : List Rat) :
    (x :: t).max?.getD 0 = if t = [] then x else max x (t.max?.getD 0) := by
  cases t <;> simp [List.max?_cons]
grind_pattern «lilproof'rat_max_cons» => (x :: t).max?.getD 0
theorem «lilproof'rat_min_cons» (x : Rat) (t : List Rat) :
    (x :: t).min?.getD 0 = if t = [] then x else min x (t.min?.getD 0) := by
  cases t <;> simp [List.min?_cons]
grind_pattern «lilproof'rat_min_cons» => (x :: t).min?.getD 0
theorem «lilproof'sum_cons» (x : Int) (t : List Int) : (x :: t).sum = x + t.sum := List.sum_cons
grind_pattern «lilproof'sum_cons» => (x :: t).sum
theorem «lilproof'rat_sum_cons» (x : Rat) (t : List Rat) : (x :: t).sum = x + t.sum :=
  List.sum_cons
grind_pattern «lilproof'rat_sum_cons» => (x :: t).sum
theorem «lilproof'len_cons» {{α : Type}} (x : α) (t : List α) :
    (((x :: t).length : Nat) : Int) = (t.length : Int) + 1 := by simp
grind_pattern «lilproof'len_cons» => (((x :: t).length : Nat) : Int)
theorem «lilproof'len_cons_mul» {{α : Type}} (x : α) (t : List α) (m : Int) :
    (((x :: t).length : Nat) : Int) * m = (t.length : Int) * m + m := by simp; grind
grind_pattern «lilproof'len_cons_mul» => (((x :: t).length : Nat) : Int) * m
theorem «lilproof'rat_len_cons_mul» {{α : Type}} (x : α) (t : List α) (m : Rat) :
    ((((x :: t).length : Nat) : Int) : Rat) * m = (((t.length : Nat) : Int) : Rat) * m + m := by
  simp; grind
grind_pattern «lilproof'rat_len_cons_mul» => ((((x :: t).length : Nat) : Int) : Rat) * m
-- A non-empty list's sum is between `len * min` and `len * max` (so a mean is between
-- `min` and `max`); `a / n` against `m` for `n > 0`.
theorem «lilproof'sum_le» (xs : List Int) :
    xs ≠ [] → xs.sum ≤ ((xs.length : Nat) : Int) * xs.max?.getD 0 := by
  induction xs with
  | nil => intro h; contradiction
  | cons x t ih =>
    intro _
    by_cases ht : t = []
    · subst ht; simp
    · have h1 := ih ht
      have hx : x ≤ (x :: t).max?.getD 0 := «lilproof'le_max» _ _ (by simp)
      have hm : t.max?.getD 0 ≤ (x :: t).max?.getD 0 := by
        rw [«lilproof'max_cons»]; simp only [ht, ite_false]; grind
      have h2 := Int.mul_le_mul_of_nonneg_left hm (Int.natCast_nonneg t.length)
      rw [List.sum_cons, «lilproof'len_cons_mul»]
      grind
grind_pattern «lilproof'sum_le» => xs.sum, xs.max?
theorem «lilproof'sum_ge» (xs : List Int) :
    xs ≠ [] → ((xs.length : Nat) : Int) * xs.min?.getD 0 ≤ xs.sum := by
  induction xs with
  | nil => intro h; contradiction
  | cons x t ih =>
    intro _
    by_cases ht : t = []
    · subst ht; simp
    · have h1 := ih ht
      have hx : (x :: t).min?.getD 0 ≤ x := «lilproof'min_le» _ _ (by simp)
      have hm : (x :: t).min?.getD 0 ≤ t.min?.getD 0 := by
        rw [«lilproof'min_cons»]; simp only [ht, ite_false]; grind
      have h2 := Int.mul_le_mul_of_nonneg_left hm (Int.natCast_nonneg t.length)
      rw [List.sum_cons, «lilproof'len_cons_mul»]
      grind
grind_pattern «lilproof'sum_ge» => xs.sum, xs.min?
theorem «lilproof'rat_sum_le» (xs : List Rat) :
    xs ≠ [] → xs.sum ≤ (((xs.length : Nat) : Int) : Rat) * xs.max?.getD 0 := by
  induction xs with
  | nil => intro h; contradiction
  | cons x t ih =>
    intro _
    by_cases ht : t = []
    · subst ht; simp; grind
    · have h1 := ih ht
      have hx : x ≤ (x :: t).max?.getD 0 := «lilproof'rat_le_max» _ _ (by simp)
      have hm : t.max?.getD 0 ≤ (x :: t).max?.getD 0 := by
        rw [«lilproof'rat_max_cons»]; simp only [ht, ite_false]; grind
      have hn : (0 : Rat) ≤ (((t.length : Nat) : Int) : Rat) := by
        exact_mod_cast Int.natCast_nonneg _
      have h2 := Rat.mul_le_mul_of_nonneg_left hm hn
      rw [List.sum_cons, «lilproof'rat_len_cons_mul»]
      grind
grind_pattern «lilproof'rat_sum_le» => xs.sum, xs.max?
theorem «lilproof'rat_sum_ge» (xs : List Rat) :
    xs ≠ [] → (((xs.length : Nat) : Int) : Rat) * xs.min?.getD 0 ≤ xs.sum := by
  induction xs with
  | nil => intro h; contradiction
  | cons x t ih =>
    intro _
    by_cases ht : t = []
    · subst ht; simp; grind
    · have h1 := ih ht
      have hx : (x :: t).min?.getD 0 ≤ x := «lilproof'rat_min_le» _ _ (by simp)
      have hm : (x :: t).min?.getD 0 ≤ t.min?.getD 0 := by
        rw [«lilproof'rat_min_cons»]; simp only [ht, ite_false]; grind
      have hn : (0 : Rat) ≤ (((t.length : Nat) : Int) : Rat) := by
        exact_mod_cast Int.natCast_nonneg _
      have h2 := Rat.mul_le_mul_of_nonneg_left hm hn
      rw [List.sum_cons, «lilproof'rat_len_cons_mul»]
      grind
grind_pattern «lilproof'rat_sum_ge» => xs.sum, xs.min?
theorem «lilproof'rat_div_le» (a n m : Rat) : 0 < n → a ≤ n * m → a / n ≤ m := by
  intro h1 h2
  have e : a / n * n = a := Rat.div_mul_cancel (by grind)
  apply Rat.le_of_mul_le_mul_right (c := n) _ h1
  rw [e]; grind
grind_pattern «lilproof'rat_div_le» => a / n, n * m
theorem «lilproof'rat_le_div» (a n m : Rat) : 0 < n → n * m ≤ a → m ≤ a / n := by
  intro h1 h2
  have e : a / n * n = a := Rat.div_mul_cancel (by grind)
  apply Rat.le_of_mul_le_mul_right (c := n) _ h1
  rw [e]; grind
grind_pattern «lilproof'rat_le_div» => a / n, n * m
-- `Fraction(a, b)` of ints against an int `c`, from `a <= c * b` (`grind` does not carry
-- an int inequality over to the casts).
theorem «lilproof'int_div_le» (a b c : Int) :
    0 < b → a ≤ c * b → ((a : Int) : Rat) / ((b : Int) : Rat) ≤ ((c : Int) : Rat) := by
  intro h1 h2
  have hb : (0 : Rat) < ((b : Int) : Rat) := by exact_mod_cast h1
  have h3 : ((a : Int) : Rat) ≤ ((c : Int) : Rat) * ((b : Int) : Rat) := by exact_mod_cast h2
  exact «lilproof'rat_div_le» _ _ _ hb (by grind)
grind_pattern «lilproof'int_div_le» => ((a : Int) : Rat) / ((b : Int) : Rat), c * b
theorem «lilproof'int_le_div» (a b c : Int) :
    0 < b → c * b ≤ a → ((c : Int) : Rat) ≤ ((a : Int) : Rat) / ((b : Int) : Rat) := by
  intro h1 h2
  have hb : (0 : Rat) < ((b : Int) : Rat) := by exact_mod_cast h1
  have h3 : ((c : Int) : Rat) * ((b : Int) : Rat) ≤ ((a : Int) : Rat) := by exact_mod_cast h2
  exact «lilproof'rat_le_div» _ _ _ hb (by grind)
grind_pattern «lilproof'int_le_div» => ((a : Int) : Rat) / ((b : Int) : Rat), c * b
-- An `int | None` used as an int is `x.getD 0`, once `ok` has ruled out None.
theorem «lilproof'some_getD» (x : Option Int) : x ≠ none → some (x.getD 0) = x := by
  cases x <;> simp
grind_pattern «lilproof'some_getD» => x.getD 0
-- A loop with an invariant folds over `{{s // invariant}}`: its result satisfies it.
theorem «lilproof'invariant» {{α : Type}} {{p : α → Prop}} (x : Subtype p) : p x.val :=
  x.property
grind_pattern «lilproof'invariant» => x.val
-- A `Fraction` is a `Rat`; ints mixed in are cast. `grind`'s int and rational
-- arithmetic are separate, so these relate an int's order and equalities to its
-- cast's (against another cast or a numeral), and `Rat.floor` (`//`).
theorem «lilproof'cast_le» (a b : Int) : a ≤ b ↔ (a : Rat) ≤ (b : Rat) :=
  Rat.intCast_le_intCast.symm
grind_pattern «lilproof'cast_le» => (a : Rat), (b : Rat)
theorem «lilproof'cast_eq» (a b : Int) : a = b ↔ (a : Rat) = (b : Rat) :=
  Rat.intCast_inj.symm
grind_pattern «lilproof'cast_eq» => (a : Rat), (b : Rat)
theorem «lilproof'lit» (n : Nat) : (OfNat.ofNat n : Rat) = (((n : Int)) : Rat) :=
  (Rat.intCast_ofNat (a := n)).symm
theorem «lilproof'neg_lit» (n : Nat) : -(OfNat.ofNat n : Rat) = ((-(n : Int) : Int) : Rat) := by
  rw [«lilproof'lit»]; exact (Rat.intCast_neg _).symm
theorem «lilproof'cast_le_lit» (a : Int) (n : Nat) :
    (a ≤ n ↔ (a : Rat) ≤ (OfNat.ofNat n : Rat)) ∧ ((n : Int) ≤ a ↔ (OfNat.ofNat n : Rat) ≤ a) ∧
      (a = n ↔ (a : Rat) = (OfNat.ofNat n : Rat)) := by
  rw [«lilproof'lit»]
  exact ⟨Rat.intCast_le_intCast.symm, Rat.intCast_le_intCast.symm, Rat.intCast_inj.symm⟩
grind_pattern «lilproof'cast_le_lit» => (a : Rat), (OfNat.ofNat n : Rat)
theorem «lilproof'cast_le_neg_lit» (a : Int) (n : Nat) :
    (a ≤ -(n : Int) ↔ (a : Rat) ≤ -(OfNat.ofNat n : Rat)) ∧
      (-(n : Int) ≤ a ↔ -(OfNat.ofNat n : Rat) ≤ a) ∧
      (a = -(n : Int) ↔ (a : Rat) = -(OfNat.ofNat n : Rat)) := by
  rw [«lilproof'neg_lit»]
  exact ⟨Rat.intCast_le_intCast.symm, Rat.intCast_le_intCast.symm, Rat.intCast_inj.symm⟩
grind_pattern «lilproof'cast_le_neg_lit» => (a : Rat), -(OfNat.ofNat n : Rat)
theorem «lilproof'cast_add» (a b : Int) : ((a + b : Int) : Rat) = (a : Rat) + (b : Rat) :=
  Rat.intCast_add a b
grind_pattern «lilproof'cast_add» => ((a + b : Int) : Rat)
theorem «lilproof'cast_mul» (a b : Int) : ((a * b : Int) : Rat) = (a : Rat) * (b : Rat) :=
  Rat.intCast_mul a b
grind_pattern «lilproof'cast_mul» => ((a * b : Int) : Rat)
theorem «lilproof'floor» (x : Rat) : (x.floor : Rat) ≤ x ∧ x < (x.floor : Rat) + 1 := by
  refine ⟨Rat.floor_le x, ?_⟩
  have := Rat.lt_floor_add_one x
  simpa [Rat.intCast_add] using this
grind_pattern «lilproof'floor» => x.floor
-- Dividing by a positive rational: its sign, and whether it is at most 1.
theorem «lilproof'div_sign» (a b : Rat) : 0 < b → (0 ≤ a / b ↔ 0 ≤ a) ∧ (a / b ≤ 1 ↔ a ≤ b) := by
  intro hb
  constructor
  · have := Rat.div_lt_iff (a := a) (c := 0) hb
    constructor
    · intro h; apply Classical.byContradiction; intro hn
      have : a / b < 0 := this.mpr (by rw [Rat.zero_mul]; exact Rat.not_le.mp hn)
      exact absurd h (Rat.not_le.mpr this)
    · intro h; apply Classical.byContradiction; intro hn
      have := this.mp (Rat.not_le.mp hn)
      rw [Rat.zero_mul] at this
      exact absurd h (Rat.not_le.mpr this)
  · have := Rat.lt_div_iff (a := 1) (b := a) hb
    constructor
    · intro h; apply Classical.byContradiction; intro hn
      have := this.mpr (by rw [Rat.one_mul]; exact Rat.not_le.mp hn)
      exact absurd h (Rat.not_le.mpr this)
    · intro h; apply Classical.byContradiction; intro hn
      have := this.mp (Rat.not_le.mp hn)
      rw [Rat.one_mul] at this
      exact absurd h (Rat.not_le.mpr this)
grind_pattern «lilproof'div_sign» => a / b

-- Python's list indexing and slicing (negative indices count from the end;
-- slice bounds clamp) and `range`.
def «lilproof'index» {{α : Type}} (xs : List α) (i : Int) : Nat :=
  (if i < 0 then i + (xs.length : Int) else i).toNat
def «lilproof'get» {{α : Type}} [Inhabited α] (xs : List α) (i : Int) : α :=
  xs.getD («lilproof'index» xs i) default
def «lilproof'clamp» {{α : Type}} (xs : List α) (i : Int) : Nat :=
  (max 0 (min (xs.length : Int) (if i < 0 then i + (xs.length : Int) else i))).toNat
def «lilproof'slice» {{α : Type}} (xs : List α) (a b : Int) : List α :=
  (xs.take («lilproof'clamp» xs b)).drop («lilproof'clamp» xs a)
def «lilproof'drop» {{α : Type}} (xs : List α) (a : Int) : List α :=
  xs.drop («lilproof'clamp» xs a)
def «lilproof'range» (a b : Int) : List Int :=
  (List.range (b - a).toNat).map (fun (i : Nat) => a + (i : Int))
-- `a in b` for strs: `a` occurs in `b` (`"" in s` always holds).
def «lilproof'infix» (a b : List Char) : Bool :=
  match b with
  | [] => a.isEmpty
  | c :: t => a.isPrefixOf (c :: t) || «lilproof'infix» a t
-- `s.split(sep)` for a non-empty `sep` (Python raises on an empty one): the
-- pieces between non-overlapping occurrences, left to right. Each step eats a
-- character, so `s.length + 1` steps suffice.
def «lilproof'split» (s sep : List Char) : List (List Char) :=
  go (s.length + 1) s []
where
  go : Nat → List Char → List Char → List (List Char)
  | 0, _, acc => [acc.reverse]
  | fuel + 1, s, acc =>
    if sep ≠ [] ∧ sep.isPrefixOf s then acc.reverse :: go fuel (s.drop sep.length) []
    else match s with
      | [] => [acc.reverse]
      | c :: t => go fuel t (c :: acc)
-- `s.lstrip(chars)` / `s.rstrip(chars)`: drop the characters in `chars` from one end.
def «lilproof'lstrip» (s chars : List Char) : List Char := s.dropWhile (fun c => chars.contains c)
def «lilproof'rstrip» (s chars : List Char) : List Char :=
  (s.reverse.dropWhile (fun c => chars.contains c)).reverse
-- `xs[xs.index(x)] == x`, once `ok` has made sure `x in xs`.
theorem «lilproof'get_idxOf» {{α : Type}} [BEq α] [LawfulBEq α] [Inhabited α] (xs : List α)
    (x : α) : x ∈ xs → «lilproof'get» xs ((List.idxOf x xs : Nat) : Int) = x := by
  intro h
  have hlt := List.idxOf_lt_length_of_mem h
  have hn : ¬ (((List.idxOf x xs : Nat) : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
  have ht : (((List.idxOf x xs : Nat) : Int)).toNat = List.idxOf x xs := rfl
  simp only [«lilproof'get», «lilproof'index», hn, ite_false, ht]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact List.getElem_idxOf hlt
grind_pattern «lilproof'get_idxOf» => «lilproof'get» xs ((List.idxOf x xs : Nat) : Int)
-- The head of a list is in it: what makes a fact about every member (a model's
-- constraints, say) apply to the head in an induction step.
theorem «lilproof'mem_cons_self» {{α : Type}} (a : α) (t : List α) : a ∈ a :: t :=
  List.mem_cons_self
grind_pattern «lilproof'mem_cons_self» => a :: t
-- `xs[i]` in range is an element of `xs`; `[f(x) for x in xs][i]` is `f(xs[i])`;
-- `xs.index(x)` of a member is in range.
theorem «lilproof'get_mem» {{α : Type}} [Inhabited α] (xs : List α) (i : Int) :
    0 ≤ i → i < (xs.length : Int) → «lilproof'get» xs i ∈ xs := by
  intro h0 h1
  have : i.toNat < xs.length := by omega
  simp only [«lilproof'get», «lilproof'index», show ¬ i < 0 by omega, ite_false]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  exact List.getElem_mem this
grind_pattern «lilproof'get_mem» => «lilproof'get» xs i
theorem «lilproof'get_map» {{α β : Type}} [Inhabited α] [Inhabited β] (f : α → β) (xs : List α)
    (i : Int) : 0 ≤ i → i < (xs.length : Int) →
      «lilproof'get» (xs.map f) i = f («lilproof'get» xs i) := by
  intro h0 h1
  have : i.toNat < xs.length := by omega
  simp only [«lilproof'get», «lilproof'index», show ¬ i < 0 by omega, ite_false, List.length_map]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem this]
  rfl
grind_pattern «lilproof'get_map» => «lilproof'get» (xs.map f) i
grind_pattern «lilproof'get_map» => «lilproof'get» xs i, xs.map f
theorem «lilproof'idxOf_lt» {{α : Type}} [BEq α] [LawfulBEq α] (xs : List α) (x : α) :
    x ∈ xs → List.idxOf x xs < xs.length := List.idxOf_lt_length_of_mem
grind_pattern «lilproof'idxOf_lt» => List.idxOf x xs
theorem «lilproof'mem_map» {{α β : Type}} (f : α → β) (xs : List α) (a : α) :
    a ∈ xs → f a ∈ xs.map f := List.mem_map_of_mem
grind_pattern «lilproof'mem_map» => a ∈ xs, xs.map f
theorem «lilproof'mem_range» (a b i : Int) : i ∈ «lilproof'range» a b ↔ a ≤ i ∧ i < b := by
  simp only [«lilproof'range», List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩; omega
  · intro h; exact ⟨(i - a).toNat, by omega, by omega⟩
grind_pattern «lilproof'mem_range» => i ∈ «lilproof'range» a b
-- `range(a, b + 1)` is `range(a, b)` and then `b`; `range(a, b)` is empty when `b <= a`.
-- With `«lilproof'int_induction»`, facts about `range(n)` follow by induction on `n`.
theorem «lilproof'range_succ» (a b : Int) :
    a ≤ b → «lilproof'range» a (b + 1) = «lilproof'range» a b ++ [b] := by
  intro h
  simp only [«lilproof'range»]
  have : (b + 1 - a).toNat = (b - a).toNat + 1 := by omega
  rw [this, List.range_succ, List.map_append]
  simp; omega
grind_pattern «lilproof'range_succ» => «lilproof'range» a (b + 1)
theorem «lilproof'range_empty» (a b : Int) : b ≤ a → «lilproof'range» a b = [] := by
  intro h; simp only [«lilproof'range»]; have : (b - a).toNat = 0 := by omega
  simp [this]
grind_pattern «lilproof'range_empty» => «lilproof'range» a b
-- Induction on an int: from 0 up through the naturals, and down through the negatives.
theorem «lilproof'int_induction» {{P : Int → Prop}} (z : Int) (zero : P 0)
    (up : ∀ i : Int, 0 ≤ i → P i → P (i + 1))
    (down : ∀ i : Int, i ≤ 0 → P i → P (i - 1)) : P z := by
  cases z with
  | ofNat n =>
    induction n with
    | zero => exact zero
    | succ k ih => have := up k (by omega) ih; simpa using this
  | negSucc n =>
    induction n with
    | zero => have h := down 0 (by omega) zero; exact h
    | succ k ih =>
      have h := down (Int.negSucc k) (by omega) ih
      have e : Int.negSucc k - 1 = Int.negSucc (k + 1) := by omega
      rw [e] at h; exact h
-- Termination of recursive functions: Lean measures each argument by `sizeOf`.
-- For an `Int` that is about its absolute value; a sublist is no larger than
-- its list, and smaller when it is shorter.
theorem «lilproof'sizeOf_int» (x : Int) :
    sizeOf x = if 0 ≤ x then x.toNat + 1 else x.natAbs := by
  cases x with
  | ofNat n => simp only [Int.ofNat.sizeOf_spec, sizeOf_nat]; simp; omega
  | negSucc n => simp only [Int.negSucc.sizeOf_spec, sizeOf_nat]; simp; omega
grind_pattern «lilproof'sizeOf_int» => sizeOf x
theorem «lilproof'sizeOf_sublist» {{α : Type}} [SizeOf α] {{l xs : List α}} (h : l.Sublist xs) :
    sizeOf l ≤ sizeOf xs ∧ (l.length < xs.length → sizeOf l < sizeOf xs) := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.cons.sizeOf_spec]; constructor <;> intros <;> omega
  | cons_cons a _ ih =>
    simp only [List.cons.sizeOf_spec, List.length_cons]
    constructor
    · omega
    · intro h; have := ih.2 (by omega); omega
theorem «lilproof'sizeOf_slice» {{α : Type}} [SizeOf α] (xs : List α) (a b : Int) :
    («lilproof'slice» xs a b).length < xs.length → sizeOf («lilproof'slice» xs a b) < sizeOf xs :=
  («lilproof'sizeOf_sublist» ((List.drop_sublist _ _).trans (List.take_sublist _ _))).2
grind_pattern «lilproof'sizeOf_slice» => sizeOf («lilproof'slice» xs a b)
theorem «lilproof'sizeOf_drop» {{α : Type}} [SizeOf α] (xs : List α) (a : Int) :
    («lilproof'drop» xs a).length < xs.length → sizeOf («lilproof'drop» xs a) < sizeOf xs :=
  («lilproof'sizeOf_sublist» (List.drop_sublist _ _)).2
grind_pattern «lilproof'sizeOf_drop» => sizeOf («lilproof'drop» xs a)
"""

# NumPy's shape rules, each `none` where NumPy raises: arrays are translated as
# their shapes (see `_Translator.array_op`). Checked against NumPy itself by
# tests/test_arrays.py.
_SHAPES = """\
def «lilproof'prod» : List Int → Int
  | [] => 1
  | d :: ds => d * «lilproof'prod» ds
-- Whether NumPy (2, 64-bit) can make a float64 array of shape `dims`, else ValueError:
-- at most 64 dimensions, each in [0, 2^63 - 1], and 8 bytes times the product of the
-- nonzero ones at most 2^63 - 1 (a float32 array needs half: 8 is never too lenient).
-- `lilproof.fits` is the same test in Python.
-- 2^63 - 1, irreducible: proofs compare sizes with it, never compute it.
@[irreducible] def «lilproof'maxSize» : Int := 9223372036854775807
def «lilproof'inRange» : List Int → Bool
  | [] => true
  | d :: ds => decide (0 ≤ d ∧ d ≤ «lilproof'maxSize») && «lilproof'inRange» ds
def «lilproof'prodNZ» : List Int → Int
  | [] => 1
  | d :: ds => (if d = 0 then 1 else d) * «lilproof'prodNZ» ds
def «lilproof'fits» (dims : List Int) : Bool :=
  «lilproof'inRange» dims && decide (dims.length ≤ 64) &&
    decide (8 * «lilproof'prodNZ» dims ≤ «lilproof'maxSize»)
-- `np.zeros(dims)`, and an operation's new array: ValueError unless NumPy can make it.
def «lilproof'zeros» (dims : List Int) : Option (List Int) :=
  if «lilproof'fits» dims then some dims else none
def «lilproof'alloc» (shape : Option (List Int)) : Option (List Int) :=
  shape.bind «lilproof'zeros»
-- Each rule is a total shape and a test that NumPy raises nothing (`…Ok`); the
-- translation uses the two apart, so a proof meets no `Option`s.
-- Broadcasting, aligned at the right: equal dimensions, or one of them 1.
def «lilproof'bdims» : List Int → List Int → List Int
  | x :: xs, y :: ys => (if x = y ∨ y = 1 then x else y) :: «lilproof'bdims» xs ys
  | _, _ => []
def «lilproof'bok» : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x = y ∨ y = 1 ∨ x = 1) && «lilproof'bok» xs ys
  | _, _ => false
def «lilproof'pad» (n : Nat) (a : List Int) : List Int := List.replicate (n - a.length) 1 ++ a
def «lilproof'bcastShape» (a b : List Int) : List Int :=
  let n := max a.length b.length
  «lilproof'bdims» («lilproof'pad» n a) («lilproof'pad» n b)
def «lilproof'bcastOk» (a b : List Int) : Bool :=
  let n := max a.length b.length
  «lilproof'bok» («lilproof'pad» n a) («lilproof'pad» n b)
def «lilproof'broadcast» (a b : List Int) : Option (List Int) :=
  if «lilproof'bcastOk» a b then some («lilproof'bcastShape» a b) else none
-- `a @ b`: a 1-D operand is a row (or column) whose new axis is dropped again; the
-- dimensions before the last two broadcast; 0-D operands raise.
def «lilproof'row» (a : List Int) : List Int := if a.length = 1 then 1 :: a else a
def «lilproof'col» (b : List Int) : List Int := if b.length = 1 then b ++ [1] else b
def «lilproof'init2» (l : List Int) : List Int := l.take (l.length - 2)
def «lilproof'mmShape» (a b : List Int) : List Int :=
  let a2 := «lilproof'row» a
  let b2 := «lilproof'col» b
  «lilproof'bcastShape» («lilproof'init2» a2) («lilproof'init2» b2) ++
    (if a.length = 1 then [] else [a2.getD (a2.length - 2) 0]) ++
    (if b.length = 1 then [] else [b2.getD (b2.length - 1) 0])
def «lilproof'mmOk» (a b : List Int) : Bool :=
  let a2 := «lilproof'row» a
  let b2 := «lilproof'col» b
  decide (a ≠ [] ∧ b ≠ [] ∧ a2.getD (a2.length - 1) 0 = b2.getD (b2.length - 2) 0) &&
    «lilproof'bcastOk» («lilproof'init2» a2) («lilproof'init2» b2)
def «lilproof'matmul» (a b : List Int) : Option (List Int) :=
  if «lilproof'mmOk» a b then some («lilproof'mmShape» a b) else none
-- `x.reshape(dims)`: a negative entry (at most one) is inferred from the size, which
-- the other entries' product must divide (and be nonzero); without one the products
-- must agree.
def «lilproof'unknowns» : List Int → Nat
  | [] => 0
  | d :: ds => (if d < 0 then 1 else 0) + «lilproof'unknowns» ds
def «lilproof'knownProd» : List Int → Int
  | [] => 1
  | d :: ds => (if d < 0 then 1 else d) * «lilproof'knownProd» ds
def «lilproof'fill» (v : Int) : List Int → List Int
  | [] => []
  | d :: ds => (if d < 0 then v else d) :: «lilproof'fill» v ds
def «lilproof'rsShape» (shape dims : List Int) : List Int :=
  if «lilproof'unknowns» dims = 1 then
    «lilproof'fill» («lilproof'prod» shape / «lilproof'knownProd» dims) dims
  else dims
-- Each entry must be an int64 (ValueError otherwise), even one to infer.
def «lilproof'int64» : List Int → Bool
  | [] => true
  | d :: ds => decide (-«lilproof'maxSize» - 1 ≤ d ∧ d ≤ «lilproof'maxSize») && «lilproof'int64» ds
def «lilproof'rsOk» (shape dims : List Int) : Bool :=
  «lilproof'int64» dims &&
  decide ((«lilproof'unknowns» dims = 0 ∧ «lilproof'knownProd» dims = «lilproof'prod» shape) ∨
    («lilproof'unknowns» dims = 1 ∧ «lilproof'knownProd» dims ≠ 0 ∧
      «lilproof'prod» shape % «lilproof'knownProd» dims = 0))
def «lilproof'reshape» (shape dims : List Int) : Option (List Int) :=
  if «lilproof'rsOk» shape dims then some («lilproof'rsShape» shape dims) else none
-- `(a * b) % a` and `(a * b) / a`, for a flattened size divided by its known part.
theorem «lilproof'mul_emod_self» (a b : Int) : (a * b) % a = 0 := Int.mul_emod_right a b
grind_pattern «lilproof'mul_emod_self» => (a * b) % a
theorem «lilproof'mul_ediv_self» (a b : Int) : a ≠ 0 → (a * b) / a = b :=
  fun h => Int.mul_ediv_cancel_left b h
grind_pattern «lilproof'mul_ediv_self» => (a * b) / a
"""


# What `grind` unfolds to decide whether NumPy can make an array.
_FITS = ("«lilproof'fits»", "«lilproof'inRange»", "«lilproof'prodNZ»")


def _shape_lemmas(rank: int = 4) -> str:
    """`broadcast`, `matmul` and `reverse` (`x.T`) of shapes of each rank up to
    `rank`, in closed form: `grind` rewrites with these instead of unfolding the
    general definitions."""

    def dims(prefix: str, n: int) -> list[str]:
        return [f"{prefix}{i}" for i in range(n)]

    def bcast(a: list[str], b: list[str]) -> tuple[list[str], list[str]]:
        n = max(len(a), len(b))
        a2: list[str | None] = [None] * (n - len(a)) + a
        b2: list[str | None] = [None] * (n - len(b)) + b
        conds, out = [], []
        for x, y in zip(a2, b2):
            if x is None or y is None:
                out.append(y if x is None else x)
            else:
                conds.append(f"({x} = {y} ∨ {y} = 1 ∨ {x} = 1)")
                out.append(f"(if {x} = {y} ∨ {y} = 1 then {x} else {y})")
        return conds, out

    def lemma(name: str, binders: list[str], lhs: str, rhs: str, unfold: str) -> str:
        return (
            f"set_option linter.unusedSimpArgs false in\n"
            f"theorem {name} {' '.join(f'({x} : Int)' for x in binders)} :\n"
            f"    {lhs} = {rhs} := by\n"
            f"  simp [{unfold}] <;> (repeat' split) <;> (try simp_all) <;> grind\n"
            f"grind_pattern {name} => {lhs}\n"
        )

    def test(conds: list[str]) -> str:
        return f"decide ({' ∧ '.join(conds)})" if conds else "true"

    bunfold = "«lilproof'bcastShape», «lilproof'bcastOk», «lilproof'bdims», «lilproof'bok», «lilproof'pad»"
    munfold = f"«lilproof'mmShape», «lilproof'mmOk», «lilproof'row», «lilproof'col», «lilproof'init2», {bunfold}"
    out = []
    for p, q in itertools.product(range(rank + 1), repeat=2):
        a, b = dims("a", p), dims("b", q)
        args = f"[{', '.join(a)}] [{', '.join(b)}]"
        conds, result = bcast(a, b)
        shape = f"[{', '.join(result)}]"
        out.append(
            lemma(
                f"«lilproof'bshape_{p}_{q}»", a + b, f"«lilproof'bcastShape» {args}", shape, bunfold
            )
        )
        out.append(
            lemma(
                f"«lilproof'bok_{p}_{q}»", a + b, f"«lilproof'bcastOk» {args}", test(conds), bunfold
            )
        )
    for p, q in itertools.product(range(1, rank + 1), repeat=2):
        a, b = dims("a", p), dims("b", q)
        args = f"[{', '.join(a)}] [{', '.join(b)}]"
        a2, b2 = (["1", *a] if p == 1 else a), ([*b, "1"] if q == 1 else b)
        conds, batch = bcast(a2[:-2], b2[:-2])
        result = batch + ([] if p == 1 else [a2[-2]]) + ([] if q == 1 else [b2[-1]])
        shape = f"[{', '.join(result)}]"
        conds = [f"{a2[-1]} = {b2[-2]}", *conds]
        out.append(
            lemma(
                f"«lilproof'mmshape_{p}_{q}»", a + b, f"«lilproof'mmShape» {args}", shape, munfold
            )
        )
        out.append(
            lemma(
                f"«lilproof'mmok_{p}_{q}»", a + b, f"«lilproof'mmOk» {args}", test(conds), munfold
            )
        )
    for p in range(2, rank + 1):
        a = dims("a", p)
        name = f"«lilproof'reverse_{p}»"
        out.append(
            f"theorem {name} {' '.join(f'({x} : Int)' for x in a)} :\n"
            f"    List.reverse [{', '.join(a)}] = [{', '.join(reversed(a))}] := by simp\n"
            f"grind_pattern {name} => List.reverse [{', '.join(a)}]\n"
        )
    return "".join(out)


# The header as a Lean module, compiled once per Lean release (see
# `_lean.run`); its name carries a hash of its text, so a changed header is a
# different module, and every program importing it is a new program.
_HEADER_BODY = f"{_HEADER}{_SHAPES}{_shape_lemmas()}"
HEADER_SOURCE = f"{_HEADER_BODY}end {NAMESPACE}\n"
HEADER_MODULE = f"LilProofHeader{hashlib.sha256(HEADER_SOURCE.encode()).hexdigest()[:16]}"
_PREAMBLE = f"import {HEADER_MODULE}\n{_OPTIONS}namespace {NAMESPACE}\n"


def _origin(fn: types.FunctionType, node: ast.AST | None = None) -> Origin:
    code = fn.__code__
    # `getsource` starts at the first decorator; `co_firstlineno` does too.
    line = code.co_firstlineno + (node.lineno - 1 if node is not None else 0)
    return Origin(code.co_filename, line, fn.__qualname__)


def _parse(fn: object) -> _Function:
    if not isinstance(fn, types.FunctionType):
        raise Unsupported(f"{fn!r} is not a plain Python function")
    if inspect.unwrap(fn) is not fn:
        raise Unsupported(
            f"{_origin(fn)} is wrapped by another decorator; put @prove directly above `def`"
        )
    try:
        source = textwrap.dedent(inspect.getsource(fn))
    except (OSError, TypeError) as e:
        raise Unsupported(f"{fn.__qualname__}: cannot read its source ({e})") from None
    node = ast.parse(source).body[0]
    origin = _origin(fn)
    if not isinstance(node, ast.FunctionDef) or node.name != fn.__name__:
        raise Unsupported(f"{origin}: only `def` functions can be translated")
    if not _same_code(_compile(fn, source), fn.__code__):
        raise Unsupported(
            f"{origin}: the source file has changed since {fn.__name__} was compiled; "
            "reload the module"
        )
    a = node.args
    if a.vararg or a.kwarg or a.kwonlyargs or a.defaults:
        raise Unsupported(f"{origin}: only plain positional parameters are supported")
    params = []
    kinds = "`int`, `bool`, `list[int]`, `int | None` or a frozen dataclass or NamedTuple"
    for arg in [*a.posonlyargs, *a.args]:
        typ = _type(arg.annotation, fn.__globals__)
        if typ is None:
            raise Unsupported(f"{origin}: parameter `{arg.arg}` must be annotated {kinds}")
        params.append((arg.arg, typ))
    returns = _type(node.returns, fn.__globals__)
    if returns is None:
        raise Unsupported(f"{origin}: return type must be annotated {kinds}")
    body = node.body
    if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant):
        body = body[1:]  # docstring
    assigned = frozenset(
        n.id for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
    )
    return _Function(fn, fn.__name__, tuple(params), returns, body, assigned, origin)


_FUTURE_FLAGS = 0
for _feature in __future__.all_feature_names:
    _FUTURE_FLAGS |= getattr(__future__, _feature).compiler_flag


def _compile(fn: types.FunctionType, source: str) -> types.CodeType | None:
    """The code object `source` compiles to for `fn`, compiled as `fn` was."""
    free = fn.__code__.co_freevars
    if free:
        # Inside a function that binds the free variables, so they compile as
        # closure reads rather than globals.
        cells = "".join(f"    {name} = None\n" for name in free)
        source = f"def _lilproof_scope():\n{cells}{textwrap.indent(source, '    ')}"
    # After the module's imports: Python 3.14 compiles a call through a module bound
    # by `import` (`np.zeros(...)`) apart from one through any other name.
    source = _module_imports("".join(linecache.getlines(fn.__code__.co_filename))) + source
    flags = fn.__code__.co_flags & _FUTURE_FLAGS
    module = compile(source, fn.__code__.co_filename, "exec", flags=flags, dont_inherit=True)
    pending = [module]
    while pending:
        for const in pending.pop().co_consts:
            if isinstance(const, types.CodeType):
                if const.co_name == fn.__name__:
                    return const
                pending.append(const)
    return None


@functools.lru_cache(maxsize=64)
def _module_imports(source: str) -> str:
    """A module's top-level `import` statements (not `__future__`'s: those are flags)."""
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return ""
    return "".join(
        ast.unparse(s) + "\n"
        for s in tree.body
        if isinstance(s, ast.Import) or (isinstance(s, ast.ImportFrom) and s.module != "__future__")
    )


def _same_code(a: types.CodeType | None, b: types.CodeType) -> bool:
    """Equal bytecode, constants and names; positions and nesting may differ."""
    if a is None:
        return False
    fields = (
        "co_code",
        "co_names",
        "co_varnames",
        "co_freevars",
        "co_cellvars",
        "co_argcount",
        "co_posonlyargcount",
        "co_kwonlyargcount",
    )
    if any(getattr(a, f) != getattr(b, f) for f in fields):
        return False
    if a.co_flags & ~inspect.CO_NESTED != b.co_flags & ~inspect.CO_NESTED:
        return False
    if len(a.co_consts) != len(b.co_consts):
        return False
    return all(
        _same_code(x, y)
        if isinstance(x, types.CodeType) and isinstance(y, types.CodeType)
        else type(x) is type(y) and x == y
        for x, y in zip(a.co_consts, b.co_consts)
    )


def _lookup(node: ast.expr, scope: dict[str, object]) -> object:
    """What a dotted name (`np.float64`) refers to in `scope`; None if anything else."""
    match node:
        case ast.Name(id=name):
            return scope.get(name)
        case ast.Attribute(value=v, attr=attr):
            return getattr(_lookup(v, scope), attr, None)
    return None


def _numpy_array(alias: object, dtype: object) -> bool:
    """Whether `alias[dtype]` is `numpy.typing.NDArray` of float64s or float32s:
    float arrays, so arithmetic on them never raises for a Python int literal or
    an integer dtype's overflow (NumPy is looked up, never imported)."""
    np, npt = sys.modules.get("numpy"), sys.modules.get("numpy.typing")
    if np is None or npt is None or alias is not npt.NDArray:
        return False
    return dtype is np.float64 or dtype is np.float32


def _type(annotation: ast.expr | None, scope: dict[str, object]) -> str | None:
    """The type an annotation names; `scope` (module globals) holds records' classes."""
    match annotation:
        case ast.Name(id=name) if name in _TYPES:
            return _TYPES[name]
        case ast.Subscript(
            value=ast.Name(id="tuple"),
            slice=ast.Tuple(elts=[ast.Name(id="int"), ast.Constant(value=builtins.Ellipsis)]),
        ):
            return SHAPE
        case ast.Subscript(value=alias, slice=dtype) if _numpy_array(
            _lookup(alias, scope), _lookup(dtype, scope)
        ):
            return ARRAY
        case ast.Name(id=name) if isinstance(scope.get(name), type):
            return _runtime_type(scope[name])
        case ast.Subscript(value=ast.Name(id="list"), slice=elem):
            return _list(_type(elem, scope))
        case ast.Subscript(value=ast.Name(id="tuple"), slice=ast.Tuple(elts=elts)):
            return _tuple_type([_type(e, scope) for e in elts])  # `...` is not a type here
        case ast.Subscript(value=ast.Name(id="tuple"), slice=elem):
            return _tuple_type([_type(elem, scope)])
        case ast.Attribute(value=ast.Name(id=module), attr="Fraction") if (
            scope.get(module) is fractions
        ):
            return FRAC
        case (
            ast.BinOp(left=ast.Name(id="int"), op=ast.BitOr(), right=ast.Constant(value=None))
            | ast.BinOp(left=ast.Constant(value=None), op=ast.BitOr(), right=ast.Name(id="int"))
            | ast.Subscript(
                value=ast.Name(id="Optional") | ast.Attribute(attr="Optional"),
                slice=ast.Name(id="int"),
            )
        ):
            return OPT
    return None


def _runtime_type(t: object) -> str | None:
    """The type a runtime annotation (a record's field type) stands for."""
    if t is int or t is bool:
        return INT if t is int else PROP
    if t is fractions.Fraction or t is str:
        return FRAC if t is fractions.Fraction else STR
    origin, args = typing.get_origin(t), typing.get_args(t)
    if origin is list and len(args) == 1:
        return _list(_runtime_type(args[0]))
    if origin is tuple:
        return _tuple_type([_runtime_type(a) for a in args])
    if origin in (typing.Union, types.UnionType) and set(args) == {int, type(None)}:
        return OPT
    if isinstance(t, type) and (
        dataclasses.is_dataclass(t) or _is_named_tuple(t) or _pydantic_model(t)
    ):
        return _record(t)
    return None


def _is_named_tuple(cls: type) -> bool:
    return cls.__bases__ == (tuple,) and hasattr(cls, "_fields")


def _pydantic_model(t: object) -> bool:
    """Whether `t` is a pydantic model class (pydantic is looked up, never imported)."""
    base = getattr(sys.modules.get("pydantic"), "BaseModel", None)
    return base is not None and isinstance(t, type) and issubclass(t, base) and t is not base


def _constrained(callee: object) -> bool:
    """Whether calling `callee` builds a pydantic model whose constraints may fail
    (a model's fields that are models are not validated again)."""
    return _pydantic_model(callee) and bool(_record(callee).constraints)


_BUILDING: set[type] = set()  # records whose fields are being read, to reject recursion


@functools.cache
def _record(cls: type) -> _Record:
    """`cls` as a record type, if Python's meaning of it is plain data: a
    frozen dataclass or a NamedTuple, whose body only declares fields (no
    defaults, methods or properties), with no base class but its own kind's;
    or a pydantic model (`_model`)."""
    try:
        lines, first = inspect.getsourcelines(cls)
        file = inspect.getsourcefile(cls) or "<unknown>"
    except (OSError, TypeError) as e:
        raise Unsupported(f"{cls.__qualname__}: cannot read its source ({e})") from None
    origin = Origin(file, first, cls.__qualname__)
    if _pydantic_model(cls):
        return _model(cls, origin, ast.parse(textwrap.dedent("".join(lines))).body[0])
    params = getattr(cls, "__dataclass_params__", None)
    if dataclasses.is_dataclass(cls):
        if not (params.frozen and params.eq) or cls.__bases__ != (object,):
            raise Unsupported(
                f"{origin}: only a frozen dataclass, with the generated `==` and no base "
                "class, can be used as a record"
            )
        names = [f.name for f in dataclasses.fields(cls)]
    elif _is_named_tuple(cls):
        names = list(cls._fields)
    else:
        raise Unsupported(
            f"{origin}: only frozen dataclasses, NamedTuples and pydantic models can be records"
        )
    node = ast.parse(textwrap.dedent("".join(lines))).body[0]
    body = node.body
    if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant):
        body = body[1:]  # docstring
    declared = [
        s.target.id
        for s in body
        if isinstance(s, ast.AnnAssign) and isinstance(s.target, ast.Name) and s.value is None
    ]
    if len(declared) != len(body) or declared != names or hasattr(cls, "__post_init__"):
        raise Unsupported(
            f"{origin}: a record's body may only declare fields (`name: type`, "
            "no defaults, methods or properties)"
        )
    if cls in _BUILDING:
        raise Unsupported(f"{origin}: a record cannot contain itself")
    _BUILDING.add(cls)
    try:
        hints = typing.get_type_hints(cls)
    except Exception as e:  # noqa: BLE001 (any error evaluating the annotations)
        raise Unsupported(f"{origin}: cannot evaluate its field types ({e})") from None
    else:
        fields = tuple((n, _runtime_type(hints[n])) for n in names)
    finally:
        _BUILDING.discard(cls)
    for n, t in fields:
        if t is None:
            raise Unsupported(
                f"{origin}: field `{n}` must be `int`, `bool`, `list[int]`, `int | None` "
                "or another record"
            )
    rec = _Record(lean_name(cls.__name__))
    rec.cls, rec.fields, rec.origin = cls, fields, origin
    return rec


_MODEL_CONFIG = {"frozen", "strict", "extra", "title"}
_BOUNDS = {"Ge": "ge", "Gt": "gt", "Le": "le", "Lt": "lt"}
_LENGTHS = {"MinLen": ("min_len", "min_length"), "MaxLen": ("max_len", "max_length")}


def _model(cls: type, origin: Origin, node: ast.ClassDef) -> _Record:
    """A pydantic model as a record whose fields' constraints hold for every
    validated instance. Frozen, so they keep holding; strict, so a field holds
    exactly its annotated type (no coercion: an int is no Fraction); no
    validators or other config, which could change or reject values in ways
    the constraints do not say. Its body only declares fields (with `Field(...)`
    constraints, no defaults or aliases) and `model_config`."""
    config = cls.model_config
    found = cls.__pydantic_decorators__
    validators = (found.validators, found.field_validators, found.root_validators)
    if (
        cls.__bases__ != (sys.modules["pydantic"].BaseModel,)
        or not set(config) <= _MODEL_CONFIG
        or config.get("frozen") is not True
        or config.get("strict") is not True
        or config.get("extra", "ignore") not in ("ignore", "forbid")
        or any(validators)
        or found.model_validators
    ):
        raise Unsupported(
            f"{origin}: a pydantic model is a record only with "
            "`model_config = ConfigDict(frozen=True, strict=True)`, `BaseModel` as its only "
            "base, and no validators"
        )
    body = node.body
    if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant):
        body = body[1:]  # docstring
    declared = []
    for s in body:
        match s:
            case ast.Assign(targets=[ast.Name(id="model_config")]):
                continue
            case ast.AnnAssign(target=ast.Name(id=n), value=None | ast.Call()):
                declared.append(n)
            case _:
                declared.append(None)
    if declared != list(cls.model_fields):
        raise Unsupported(
            f"{origin}: a model's body may only declare fields (`name: type` or "
            "`name: type = Field(...)`) and `model_config`"
        )
    if cls in _BUILDING:
        raise Unsupported(f"{origin}: a record cannot contain itself")
    _BUILDING.add(cls)
    try:
        fields, constraints = [], []
        for n, info in cls.model_fields.items():
            if not info.is_required() or info.alias or info.validation_alias:
                raise Unsupported(f"{origin}: field `{n}`: a default or an alias is not supported")
            typ, values = _model_field_type(info.annotation)
            if typ is None:
                raise Unsupported(
                    f"{origin}: field `{n}` must be `int`, `bool`, `str`, `Fraction`, "
                    "`int | None`, a `Literal` of strs or of ints, a list of those, or a model"
                )
            if values:
                constraints.append((n, "in", values))
            constraints += [c for m in info.metadata if (c := _constraint(origin, n, typ, m))]
            fields.append((n, typ))
    finally:
        _BUILDING.discard(cls)
    rec = _Record(lean_name(cls.__name__))
    rec.cls, rec.fields, rec.origin = cls, tuple(fields), origin
    rec.constraints = tuple(constraints)
    return rec


def _model_field_type(t: object) -> tuple[str | None, tuple[object, ...]]:
    """A model field's type, and the values a `Literal` allows (else empty)."""
    if typing.get_origin(t) is typing.Literal:
        values = typing.get_args(t)
        for typ, kind in ((STR, str), (INT, int)):
            if values and all(type(v) is kind for v in values):
                return typ, values
        return None, ()
    typ = _runtime_type(t)
    elem = typ.elem if isinstance(typ, _ListOf) else typ
    plain = elem in (INT, PROP, STR, FRAC) or typ == OPT
    if plain or (isinstance(elem, _Record) and _pydantic_model(elem.cls)):
        return typ, ()
    return None, ()


def _constraint(origin: Origin, name: str, typ: str, m: object) -> tuple[str, str, object] | None:
    """A field's constraint (`Field(ge=0)` and the like) as `(field, kind, value)`;
    None for `strict=True`, which the model's config already says."""
    kind, module = type(m).__name__, type(m).__module__
    if module == "annotated_types" and kind in _BOUNDS and typ in (INT, FRAC):
        value = getattr(m, _BOUNDS[kind])
        if type(value) is int or (typ == FRAC and type(value) is fractions.Fraction):
            return name, _BOUNDS[kind], value
    elif (
        module == "annotated_types"
        and kind in _LENGTHS
        and (typ == STR or isinstance(typ, _ListOf))
    ):
        short, attr = _LENGTHS[kind]
        return name, short, getattr(m, attr)
    elif module == "pydantic.types" and kind == "Strict" and m.strict is True:
        return None
    raise Unsupported(f"{origin}: field `{name}`: the constraint {m!r} is not supported")


_Env = dict[str, tuple[str, str]]  # Python name -> (Lean expression, type)


class _Unbound(Exception):
    """A local is unassigned on some path (see `_Translator.value_after`)."""


def _returns(stmts: list[ast.stmt]) -> bool:
    return any(isinstance(n, ast.Return) for s in stmts for n in ast.walk(s))


def _str_literal(fn: _Function, node: ast.AST, s: str) -> str:
    """A str literal as a Lean `List Char`."""
    return _lean_str(_origin(fn.obj, node), s)


def _lean_str(where: object, s: str) -> str:
    """`s` as a Lean `List Char`: printable ASCII as `'c'`, the rest by code point,
    as `Char.ofNat (nat_lit n)`: the term a Lean char literal elaborates to. With
    `Char.ofNat n` instead, `grind` refutes `Char.ofNat n = 'c'` for the same char
    when the char is in a `let` in scope, and the kernel rejects that proof."""
    chars = []
    for c in s:
        if 0xD800 <= ord(c) <= 0xDFFF:
            raise Unsupported(f"{where}: a lone surrogate is not a Lean `Char`")
        printable = " " <= c <= "~" and c not in "'\\"
        chars.append(f"'{c}'" if printable else f"(Char.ofNat (nat_lit {ord(c)}))")
    return f"([{', '.join(chars)}] : List Char)"


def _literal_int(node: ast.expr) -> int | None:
    """`node`'s value if it is an int literal, possibly negated."""
    match node:
        case ast.Constant(value=int() as k) if not isinstance(k, bool):
            return k
        case ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=int() as k)) if not isinstance(
            k, bool
        ):
            return -k
    return None


def _shrinks_int(arg: ast.expr, param: str) -> bool:
    """`param - k` or `param // k` for a literal `k` (at least 1, or 2): nearer 0 for
    a positive `param`, the case a base case guarding `param <= 0` leaves."""
    match arg:
        case ast.BinOp(left=ast.Name(id=name), op=ast.Sub(), right=right) if name == param:
            k = _literal_int(right)
            return k is not None and k >= 1
        case ast.BinOp(left=ast.Name(id=name), op=ast.FloorDiv(), right=right) if name == param:
            k = _literal_int(right)
            return k is not None and k >= 2
    return False


def _shrinks_list(arg: ast.expr, param: str) -> bool:
    """`param[k:]` or `param[:-k]` for a literal `k` of at least 1: shorter unless
    `param` is empty, the case a base case guarding `len(param) == 0` leaves."""
    match arg:
        case ast.Subscript(value=ast.Name(id=name), slice=ast.Slice(lower=lo, upper=hi, step=None)):
            if name != param:
                return False
            low, high = (None if b is None else _literal_int(b) for b in (lo, hi))
            from_start = lo is not None and hi is None and low is not None and low >= 1
            from_end = lo is None and hi is not None and high is not None and high <= -1
            return from_start or from_end
    return False


def _partial_op(node: ast.AST) -> bool:
    """`a / b`, `a // b` or `a % b` where `b` is not a positive literal: raises
    when `b` is 0. (`/` is translated only for `Fraction`s.)"""
    match node:
        case ast.BinOp(
            op=ast.Div() | ast.FloorDiv() | ast.Mod(), right=ast.Constant(value=int() as k)
        ) if not isinstance(k, bool) and k > 0:
            return False
        case ast.BinOp(op=ast.Div() | ast.FloorDiv() | ast.Mod()):
            return True
    return False


def _conj(*parts: str | None) -> str | None:
    """The conjunction of the parts that are not None; None if there are none."""
    present = [p for p in parts if p is not None]
    if not present:
        return None
    return present[0] if len(present) == 1 else "(" + " ∧ ".join(present) + ")"


def _band(*parts: str | None) -> str | None:
    """`_conj` for `Bool`s: `&&` of the parts that are not None."""
    present = [p for p in parts if p is not None]
    if not present:
        return None
    return present[0] if len(present) == 1 else "(" + " && ".join(present) + ")"


def _guard(ok: str | None, term: str) -> str:
    """In ok mode, whose terms are `Bool`s: `ok` (a Prop) holds, and then `term`.
    `Bool` rather than `Prop`, so `decide` never needs an instance for a whole
    body of `let`s and local functions, only for each small condition."""
    return term if ok is None else f"(decide {ok} && {term})"


def _outside(node: ast.expr) -> list[ast.expr]:
    """`node`'s subexpressions, in evaluation order, but not those in a
    comprehension's body (its first iterable is evaluated outside it) or a lambda."""
    match node:
        case ast.ListComp() | ast.SetComp() | ast.DictComp() | ast.GeneratorExp():
            return [node.generators[0].iter]
        case ast.Lambda():
            return []
    children = (c.value if isinstance(c, ast.keyword) else c for c in ast.iter_child_nodes(node))
    return [c for c in children if isinstance(c, ast.expr)]


def _after(haves: str, term: str) -> str:
    """`term` with the `have`s of `_Translator.hoist` before it."""
    return f"({haves} {term})" if haves else term


def _mapped(var: str, code: str, source: str) -> str:
    """`[code for var in source]`: `source` itself when `code` is just `var` (an
    identity map hides from `grind` that the list's members are `source`'s)."""
    return source if code == var else f"(List.map (fun {var} => {code}) {source})"


def _tuple(parts: list[str]) -> str:
    """A Lean value of `A × B × ...` (right-nested pairs); `()` for none."""
    if not parts:
        return "()"
    return parts[0] if len(parts) == 1 else f"({', '.join(parts)})"


def _project(state: str, i: int, n: int) -> str:
    """Part `i` of an `n`-part tuple `state` built by `_tuple`."""
    if n == 1:
        return state
    path = ".2" * i
    return f"{state}{path}" if i == n - 1 else f"{state}{path}.1"


class _Translator:
    def __init__(self, target: types.FunctionType):
        # `target` is being decorated, so its module-level name is not bound yet.
        self.target = target
        self.parsed: dict[types.FunctionType, _Function] = {}
        self.defs: dict[object, Declaration] = {}  # by function, or (function, "ok")
        self.def_names: list[str] = []  # Lean names of `defs`, for the default proof
        self.valid: dict[type, str | None] = {}  # a record's `«R'valid»` (None: nothing to say)
        self.array_users: dict[types.FunctionType, bool] = {}  # see `arrays`
        self.array_returns: dict[types.FunctionType, bool] = {}  # see `returns_array`
        self.lean_names: dict[str, types.FunctionType] = {}
        self.stack: list[types.FunctionType] = []
        self.called_target = False
        self.counters: list[Iterator[int]] = []
        self.partials: dict[types.FunctionType, bool] = {}
        # In "ok" mode a body translates to when running it raises no exception
        # (a Prop), rather than to what it returns.
        self.ok_mode = False
        self.helpers: set[str] = set()  # header defs the generated code uses
        self.conditions = 0  # how many `ok` conditions have been produced
        self.hoisted: dict[ast.expr, tuple[str, str]] = {}  # recursive calls bound by `hoist`
        self.guards: dict[ast.expr, str] = {}  # conditions binding a hypothesis, by `hoist`
        self.defining: set[types.FunctionType] = set()  # functions `define` is emitting
        self.recursed: set[types.FunctionType] = set()  # of those, the ones calling themselves
        self.recursive: list[str] = []  # Lean names of recursive defs, for the default proof

    def function(self, fn: object) -> _Function:
        # A function wrapped by `requires` is translated as itself, with its
        # precondition: a call raises PreconditionError when it is False.
        pre = getattr(fn, "__lilproof_requires__", None)
        raw = fn.__wrapped__ if pre is not None else fn
        if raw not in self.parsed:
            f = _parse(raw)
            other = self.lean_names.setdefault(f.name, f.obj)
            if other is not f.obj:
                raise Unsupported(f"{f.origin}: two different functions are both named `{f.name}`")
            self.parsed[f.obj] = f
            for _, t in [*f.params, ("", f.returns)]:
                self.declare(t)
        if pre is not None and self.parsed[raw].requires is None:
            self.parsed[raw] = dataclasses.replace(self.parsed[raw], requires=pre)
        return self.parsed[raw]

    def declare(self, typ: str) -> None:
        """Emit the `structure`s that `typ` mentions."""
        if isinstance(typ, _ListOf):
            self.declare(typ.elem)
        elif isinstance(typ, _TupleOf):
            for t in typ.items:
                self.declare(t)
        elif isinstance(typ, _Record):
            self.structure(typ)

    def structure(self, rec: _Record) -> None:
        """Emit `rec` as a Lean `structure`, after the records in its fields.
        Derived `DecidableEq` compares field by field, as a dataclass's or
        NamedTuple's `==` does for two values of the same class; `grind ext`
        lets `grind` prove two values equal by their fields."""
        if rec.cls in self.defs:
            return
        for _, t in rec.fields:
            self.declare(t)
        other = self.lean_names.setdefault(rec.cls.__name__, rec.cls)
        if other is not rec.cls:
            raise Unsupported(f"{rec.origin}: two different things are both named `{rec}`")
        fields = "".join(f"\n  {lean_name(n)} : {_lean_type(t)}" for n, t in rec.fields)
        self.defs[rec.cls] = Declaration(
            rec.origin,
            f"@[ext, grind ext] structure {rec} where{fields}\nderiving DecidableEq, Inhabited\n",
        )

    def constraints(self, rec: _Record, value: Callable[[str], str]) -> list[str]:
        """`rec`'s own field constraints (a pydantic model's), as Lean Props
        about `value(field)`, each field's Lean value."""
        types = dict(rec.fields)
        out = []
        for name, kind, v in rec.constraints:
            x = value(name)
            if kind == "in":
                if types[name] == STR:
                    items = ", ".join(_lean_str(rec.origin, s) for s in v)
                    out.append(f"({x} ∈ ([{items}] : List (List Char)))")
                else:
                    out.append(f"({x} ∈ ([{', '.join(f'({i} : Int)' for i in v)}] : List Int))")
                continue
            if kind in ("min_len", "max_len"):
                n, size = f"({v} : Int)", f"((List.length {x} : Nat) : Int)"
                out.append(f"({n} ≤ {size})" if kind == "min_len" else f"({size} ≤ {n})")
                continue
            if types[name] == FRAC and v.denominator != 1:
                bound = f"(({v.numerator} : Rat) / ({v.denominator} : Rat))"
            else:
                bound = f"({v} : {'Rat' if types[name] == FRAC else 'Int'})"
            out.append(
                {
                    "ge": f"({bound} ≤ {x})",
                    "gt": f"({bound} < {x})",
                    "le": f"({x} ≤ {bound})",
                    "lt": f"({x} < {bound})",
                }[kind]
            )
        return out

    def validity(self, typ: str, term: str) -> str | None:
        """What every value `term` of `typ` satisfies beyond its Lean type: the
        constraints of the pydantic models in it, checked when each was built.
        None when there is nothing (a tuple's items are not looked into)."""
        if typ == ARRAY:  # a shape's dimensions
            return f"(∀ «d'valid» ∈ {term}, 0 ≤ «d'valid»)"
        if isinstance(typ, _ListOf):
            inner = self.validity(typ.elem, "«x'valid»")
            return None if inner is None else f"(∀ «x'valid» ∈ {term}, {inner})"
        if not isinstance(typ, _Record):
            return None
        if typ.cls not in self.valid:
            self.structure(typ)

            def field(n: str) -> str:
                return f"({typ}.{lean_name(n)} «r»)"

            parts = self.constraints(typ, field)
            parts += [p for n, t in typ.fields if (p := self.validity(t, field(n)))]
            name = lean_name(f"{typ.cls.__name__}'valid") if parts else None
            if name:
                body = " ∧ ".join(parts)
                self.defs[(typ.cls, "valid")] = Declaration(
                    typ.origin, f"def {name} («r» : {typ}) : Prop :=\n  {body}\n"
                )
                self.def_names.append(name)
            self.valid[typ.cls] = name
        name = self.valid[typ.cls]
        return f"({name} {term})" if name else None

    def fail(self, fn: _Function, node: ast.AST, message: str) -> Unsupported:
        return Unsupported(f"{_origin(fn.obj, node)}: `{ast.unparse(node)}`: {message}")

    def translate(self, fn: _Function, env: _Env, wrap: Callable[[str], str] = str) -> str:
        """`fn`'s body as one Lean term; `wrap` is applied to each returned value."""
        if fn.obj in self.stack:
            raise Unsupported(f"{fn.origin}: recursion through other functions is not supported")
        self.stack.append(fn.obj)
        # Fresh names are numbered per declaration, so a function's Lean text
        # does not depend on what else is being translated.
        self.counters.append(itertools.count(1))
        try:
            return self.block(fn, fn.body, env, wrap)
        finally:
            self.stack.pop()
            self.counters.pop()

    def define(self, fn: _Function) -> None:
        """Emit `fn` as a Lean `def`, after the functions it calls.

        A `bool` function returns a Lean `Bool`, the `decide` of its statement,
        so a call to it can stand in an `if` condition. A function that can
        raise (see `partial`) also gets `«f'ok»`: whether a call returns.

        A function that calls itself is a recursive `def`: Lean must prove each
        call's arguments smaller (by `sizeOf`, see the header) on the path to it."""
        if fn.obj in self.defs:
            return
        env = _param_env(fn.params)
        self.defining.add(fn.obj)
        self.recursed.discard(fn.obj)
        if fn.returns == PROP:
            body = self.translate(fn, env, lambda p: f"(decide {p})")
        else:
            body = self.translate(fn, env)
        typ = _lean_type(fn.returns)
        binders = f" {_binders(fn.params)}" if fn.params else ""
        name = lean_name(fn.name)
        self.defs[fn.obj] = Declaration(
            fn.origin, f"def {name}{binders} : {typ} :=\n  {body}\n{self.termination(fn)}"
        )
        self.def_names.append(name)
        if fn.obj in self.recursed:
            self.recursive.append(name)
        if self.partial(fn):
            self.recursed.discard(fn.obj)
            with self.mode(ok=True):
                ok = self.translate(fn, env)
            if fn.requires is not None:
                ok = _band(self.precondition(fn), ok)
            name = lean_name(f"{fn.name}'ok")
            self.defs[fn.obj, "ok"] = Declaration(
                fn.origin, f"def {name}{binders} : Bool :=\n  {ok}\n{self.termination(fn)}"
            )
            self.def_names.append(name)
        self.defining.discard(fn.obj)

    def unfolding(self, fn: _Function, stmts: list[ast.stmt]) -> str:
        """`grind` told to unfold the functions `stmts` (already translated) call,
        for proofs inside `fn`'s definition such as loop invariants. Only those, so
        the Lean text does not depend on what else is being translated."""
        names = set()
        for node in (n for s in stmts for n in ast.walk(s)):
            if not (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)):
                continue
            try:
                callee = self.resolve(fn, node, node.func.id)
            except Unsupported:
                continue
            if not isinstance(callee, types.FunctionType) or callee is implies:
                continue
            f = self.function(callee)
            if f.obj is fn.obj:
                continue
            names.add(lean_name(f.name))
            if self.partial(f):
                names.add(lean_name(f"{f.name}'ok"))
        return f"grind [{', '.join(sorted(names))}]" if names else "grind"

    def termination(self, fn: _Function) -> str:
        """The termination proof of `fn`'s def just translated, if it calls itself.

        When every call passes one parameter shrunk the same visible way (`n - 1`,
        `n // 2`, `xs[1:]`, `xs[:-1]`), that parameter's size is the measure and the
        proof is arithmetic on it; else Lean guesses a measure from all arguments'
        `sizeOf`, each step proved by `grind`. Either way Lean checks the proof."""
        if fn.obj not in self.recursed:
            return ""
        helpers = "«lilproof'drop», «lilproof'slice», «lilproof'clamp»"
        measure = self.measure(fn)
        if measure is None:
            return f"decreasing_by all_goals grind [{helpers}]\n"
        lengths = f"{helpers}, List.length_drop, List.length_take, Int.reduceLT, ↓reduceIte"
        return (
            f"termination_by {measure}\n"
            f"decreasing_by all_goals first | omega | (simp only [{lengths}]; omega)"
            f" | grind [{helpers}]\n"
        )

    def measure(self, fn: _Function) -> str | None:
        """A parameter's size that every call `fn` makes to itself shrinks, if the
        call's argument shows it syntactically."""
        calls = [
            n
            for s in fn.body
            for n in ast.walk(s)
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == fn.name
        ]
        for i, (param, typ) in enumerate(fn.params):
            if typ == INT and all(_shrinks_int(c.args[i], param) for c in calls):
                return f"{lean_name(param)}.toNat"
            if (isinstance(typ, _ListOf) or typ == STR) and all(
                _shrinks_list(c.args[i], param) for c in calls
            ):
                return f"{lean_name(param)}.length"
        return None

    def precondition(self, fn: _Function) -> str:
        """`fn`'s `requires` predicate applied to its parameters, as a `Bool`
        (and, first, that evaluating it raises nothing)."""
        pre = self.function(fn.requires)
        if [t for _, t in pre.params] != [t for _, t in fn.params] or pre.returns != PROP:
            raise Unsupported(
                f"{pre.origin}: a precondition must take {fn.name}'s parameters and return bool"
            )
        self.define(pre)
        args = "".join(f" {lean_name(p)}" for p, _ in fn.params)
        ok_name = lean_name(f"{pre.name}'ok")
        ok = f"({ok_name}{args})" if self.partial(pre) else None
        return _band(ok, f"({lean_name(pre.name)}{args})")

    @contextlib.contextmanager
    def mode(self, *, ok: bool) -> Iterator[None]:
        saved, self.ok_mode = self.ok_mode, ok
        try:
            yield
        finally:
            self.ok_mode = saved

    def partial(self, fn: _Function) -> bool:
        """Whether calling `fn` can raise: it divides by something other than a
        positive literal, or calls a function that can raise."""
        if fn.obj not in self.partials:
            # An `int | None` may be used as an int, which raises on None.
            # (A recursive call finds this entry: it raises only if the rest can.)
            # NumPy raises on mismatched shapes: any function with arrays may raise.
            self.partials[fn.obj] = (
                fn.requires is not None or any(t == OPT for _, t in fn.params) or self.arrays(fn)
            )
            for node in (n for s in fn.body for n in ast.walk(s)):
                if self.partials[fn.obj]:
                    break
                if (
                    _partial_op(node)
                    or (isinstance(node, ast.Subscript) and not isinstance(node.slice, ast.Slice))
                    or (isinstance(node, ast.Constant) and node.value is None)
                ):
                    self.partials[fn.obj] = True  # a zero divisor, an IndexError, a None
                    break
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                    if node.func.attr in ("index", "split"):
                        self.partials[fn.obj] = True  # ValueError: absent, or an empty separator
                        break
                    continue
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    try:
                        callee = self.resolve(fn, node, node.func.id)
                    except Unsupported:
                        continue  # reported when the call is translated
                    if callee in (builtins.min, builtins.max) and len(node.args) == 1:
                        self.partials[fn.obj] = True  # ValueError on an empty list
                    elif callee is fractions.Fraction and len(node.args) == 2:
                        self.partials[fn.obj] = True  # ZeroDivisionError
                    elif _constrained(callee):
                        self.partials[fn.obj] = True  # pydantic's ValidationError
                    elif isinstance(callee, types.FunctionType) and callee not in (implies, fits):
                        f = self.function(callee)
                        self.partials[fn.obj] = f.returns == OPT or self.partial(f)
        return self.partials[fn.obj]

    def fresh(self, name: str) -> str:
        # Python names cannot contain `'`, so these never clash with them.
        return lean_name(f"{name}'{next(self.counters[-1])}")

    def let(self, name: str, code: str, typ: str) -> tuple[str, tuple[str, str]]:
        """A `let` binding `code` once, and what later uses of `name` refer to."""
        var, kw = self.fresh(name), self.binder(code)
        if typ == INT:
            return f"{kw} {var} := {code};", (var, INT)
        if typ == PROP:
            return f"{kw} {var} : Bool := decide {code};", (f"({var} = true)", PROP)
        return f"{kw} {var} : {_lean_type(typ)} := {code};", (var, typ)  # list, optional, record...

    def binder(self, code: str) -> str:
        """`let`, or `have` if `code` calls the function being defined (one
        `hoist` could not bind first: in a comprehension's body, in ok mode under
        a condition, or in a loop's fold).

        Inside its own definition a recursive call's value is unknown anyway; a
        `let` would show it to the proofs in scope (loop invariants), and Lean's
        well-founded recursion then fails on the calls inside those proofs (#42)."""
        name = self.parsed[self.stack[-1]].name
        calls = [f"({lean_name(n)} " for n in (name, name + "'ok")]
        return "have" if any(c in code for c in calls) else "let"

    @contextlib.contextmanager
    def hoist(self, fn: _Function, value: ast.expr, env: _Env) -> Iterator[str]:
        """`have`s binding each call `fn` makes to itself in `value` (not in a
        comprehension's body or a lambda, see `_outside`); while open, those calls
        translate to their locals. So a `let` of the rest of `value` shows proofs
        in scope what it does with the results, but not the calls (see `binder`).

        A call Python makes only under conditions (a branch of `a if c else b`, a
        later operand of `and`/`or` or of a chained comparison) is bound as a
        function of proofs of them, which each condition's `if h : c` in `expr`
        passes (`guards`): its termination proof may need them. In ok mode, where
        no proof sees the locals, only the calls Python always makes are bound."""
        haves: list[str] = []
        calls: list[ast.expr] = []
        guarded: list[ast.expr] = []

        def calls_itself(node: ast.expr) -> bool:
            if not (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)):
                return False
            if node.func.id in env:
                return False
            try:
                callee = self.resolve(fn, node, node.func.id)
            except Unsupported:
                return False
            return inspect.unwrap(callee) is fn.obj

        def conditional(node: ast.expr) -> bool:
            """Whether a call to bind runs only if `node`, a later operand, runs."""
            if self.ok_mode:
                return False
            todo = [node]
            while todo:
                n = todo.pop()
                if calls_itself(n):
                    return True
                todo += _outside(n)
            return False

        def guard(node: ast.expr, path: list[tuple[str, str]], cond: str) -> list[tuple[str, str]]:
            """`path` extended by `cond`, proved by the hypothesis that the
            condition `node` binds."""
            h = self.guards[node] = self.fresh("h")
            guarded.append(node)
            return [*path, (h, cond)]

        def visit(node: ast.expr, path: list[tuple[str, str]]) -> None:
            """Binds the calls in `node`, innermost first, which Python makes
            only if the conditions on `path` hold."""
            match node:
                case ast.IfExp(test=test, body=body, orelse=orelse):
                    visit(test, path)
                    if conditional(body) or conditional(orelse):
                        cond = self.expect(fn, test, env, PROP)
                        visit(body, guard(test, path, cond))
                        visit(orelse, [*path, (self.guards[test], f"(¬{cond})")])
                    return
                case ast.BoolOp(op=op, values=[first, *later]):
                    visit(first, path)
                    for i, (before, v) in enumerate(zip([first, *later], later)):
                        if not any(map(conditional, later[i:])):
                            break
                        cond = self.expect(fn, before, env, PROP)
                        cond = cond if isinstance(op, ast.And) else f"(¬{cond})"
                        path = guard(before, path, cond)
                        visit(v, path)
                    return
                case ast.Compare(left=left, ops=ops, comparators=[first, *later]):
                    visit(left, path)
                    visit(first, path)
                    values = [left, first, *later]
                    for i, v in enumerate(later):
                        if not any(map(conditional, later[i:])):
                            break
                        # `values[i+2]` runs if `values[i] <op> values[i+1]` holds.
                        operands = self.operands(fn, values, env)
                        cond = self.compare(fn, node, ops[i], operands[i], operands[i + 1])
                        path = guard(values[i + 1], path, f"({cond})")
                        visit(v, path)
                    return
            for child in _outside(node):
                visit(child, path)
            if not calls_itself(node):
                return
            code, typ = self.expr(fn, node, env)
            var, value = self.fresh("call"), _as_value(code, typ)
            if path:
                hyps = " ".join(f"({h} : {c})" for h, c in path)
                names = " ".join(h for h, _ in path)
                haves.append(f"have {var} : ∀ {hyps}, {_lean_type(typ)} := fun {names} => {value};")
                self.hoisted[node] = _from_value(f"({var} {names})", typ)
            else:
                haves.append(f"have {var} : {_lean_type(typ)} := {value};")
                self.hoisted[node] = _from_value(var, typ)
            calls.append(node)

        try:
            visit(value, [])
            yield " ".join(haves)
        finally:
            for node in calls:
                del self.hoisted[node]
            for node in guarded:
                del self.guards[node]

    def block(
        self,
        fn: _Function,
        stmts: list[ast.stmt],
        env: _Env,
        wrap: Callable[[str], str],
        end: Callable[[_Env], str] | None = None,
    ) -> str:
        """`stmts` as a Lean term. Running off the end calls `end`, or is an error.

        Each local is bound by a `let` once, and each `if` whose branches only
        assign merges their results, so the term grows linearly with the code."""
        for i, s in enumerate(stmts):
            rest = stmts[i + 1 :]
            match s:
                case ast.Return(value=None):
                    raise self.fail(fn, s, "must return a value")
                case ast.Return(value=value):
                    if fn.returns == OPT or isinstance(fn.returns, (_ListOf, _TupleOf)):
                        # `int` becomes `some`; `[]` takes the declared type
                        code, typ = self.expect(fn, value, env, fn.returns), fn.returns
                    else:
                        code, typ = self.expr(fn, value, env)
                    if typ != fn.returns:
                        raise self.fail(
                            fn,
                            s,
                            f"returns {_python(typ)}, but {fn.name} returns {_python(fn.returns)}",
                        )
                    if self.ok_mode:
                        ok = self.ok_bool(fn, value, env)
                        return "true" if ok is None else ok
                    return wrap(code)
                case ast.If(test=test, body=body, orelse=orelse):
                    cond = self.expect(fn, test, env, PROP)
                    guard = self.ok(fn, test, env) if self.ok_mode else None
                    if not _returns(body) and not _returns(orelse):
                        return _guard(guard, self.merge(fn, s, cond, env, rest, wrap, end))
                    if rest:
                        exits = (self.exits(fn, body, env), self.exits(fn, orelse, env))
                        if all(exits):
                            joined = self.join(fn, s, cond, env, exits, rest, wrap, end)
                            return _guard(guard, joined)
                    # A branch that returns never reaches `rest`; at most one
                    # branch continues with it.
                    yes = self.block(fn, body + rest, env, wrap, end)
                    no = self.block(fn, orelse + rest, env, wrap, end)
                    return _guard(guard, f"(if {cond} then {yes} else {no})")
                case ast.Assign(targets=[ast.Name(id=name)], value=value):
                    with self.hoist(fn, value, env) as haves:
                        guard = self.ok(fn, value, env) if self.ok_mode else None
                        value = self.expr(fn, value, env)
                        term = _guard(guard, self.bind(fn, name, value, env, rest, wrap, end))
                    return _after(haves, term)
                case ast.Assign(targets=[ast.Tuple(elts=targets)], value=value) if all(
                    isinstance(t, ast.Name) for t in targets
                ):
                    # `a, b = ...`: the whole value first, then each name.
                    with self.hoist(fn, value, env) as haves:
                        guard = self.ok(fn, value, env) if self.ok_mode else None
                        code, typ = self.expr(fn, value, env)
                        if not isinstance(typ, _TupleOf) or len(typ.items) != len(targets):
                            raise self.fail(
                                fn,
                                s,
                                f"can unpack only a tuple of {len(targets)}, not {_a(typ)}",
                            )
                        decl, (whole, _) = self.let("tuple", code, typ)
                        decls, inner = [decl], dict(env)
                        for i, (t, item) in enumerate(zip(targets, typ.items)):
                            part = _from_value(_project(whole, i, len(targets)), item)[0]
                            decl, inner[t.id] = self.let(t.id, part, item)
                            decls.append(decl)
                        body = self.block(fn, rest, inner, wrap, end)
                    return _after(haves, _guard(guard, f"({' '.join(decls)} {body})"))
                case ast.AnnAssign(target=ast.Name(id=name), annotation=ann, value=value) if (
                    value is not None
                ):
                    typ = _type(ann, fn.obj.__globals__)
                    if typ is None:
                        raise self.fail(fn, s, "unsupported type for a local")
                    self.declare(typ)
                    with self.hoist(fn, value, env) as haves:
                        guard = self.ok(fn, value, env) if self.ok_mode else None
                        value = (self.expect(fn, value, env, typ), typ)
                        term = _guard(guard, self.bind(fn, name, value, env, rest, wrap, end))
                    return _after(haves, term)
                case ast.AugAssign(target=ast.Name(id=name), op=op, value=value):
                    if name in env and env[name][1] == ARRAY:
                        # In place: raises where `a + b` would grow `a`, or for a
                        # read-only array, and changes every other name for it.
                        raise self.fail(
                            fn, s, "an array is not updated in place; write `a = a + b`"
                        )
                    target = ast.copy_location(ast.Name(name, ast.Load()), s)
                    update = ast.copy_location(ast.BinOp(target, op, value), s)
                    with self.hoist(fn, update, env) as haves:
                        guard = self.ok(fn, update, env) if self.ok_mode else None
                        value = self.expr(fn, update, env)
                        term = _guard(guard, self.bind(fn, name, value, env, rest, wrap, end))
                    return _after(haves, term)
                case ast.Pass():
                    pass
                case ast.For(target=ast.Name(id=name), iter=it, body=body, orelse=[]):
                    return self.loop(fn, s, name, it, body, env, rest, wrap, end)
                case ast.For():
                    raise self.fail(fn, s, "only `for <name> in ...:` without `else` is supported")
                case ast.While():
                    raise self.fail(fn, s, "`while` loops are not supported")
                case _:
                    raise self.fail(fn, s, "unsupported statement")
        if end is not None:
            return end(env)
        raise Unsupported(f"{fn.origin}: not every path returns a value")

    def loop(
        self,
        fn: _Function,
        node: ast.For,
        name: str,
        iterable: ast.expr,
        body: list[ast.stmt],
        env: _Env,
        rest: list[ast.stmt],
        wrap: Callable[[str], str],
        end: Callable[[_Env], str] | None,
    ) -> str:
        """`for x in xs: <body>` as `List.foldl` over the locals the body changes
        (a tuple of them), then the rest of the function. In ok mode the fold
        also carries whether every iteration so far raised nothing.

        An `assert` ending the body is a loop invariant about those locals: the
        state becomes a subtype `{s // invariant}`, so Lean proves (`grind`)
        that it holds before the loop and after every iteration, and proofs
        about the function can use it after the loop. Proved, it never fails."""
        invariant = None
        if body and isinstance(body[-1], ast.Assert):
            invariant, body = body[-1].test, body[:-1]
        if _returns(body) or any(
            isinstance(n, (ast.Break, ast.Continue)) for s in body for n in ast.walk(s)
        ):
            raise self.fail(fn, node, "`return`, `break` and `continue` in loops are not supported")
        changed = {
            n.id
            for s in body
            for n in ast.walk(s)
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
        } - {name}
        # Only locals bound before the loop are carried through it; one first
        # assigned inside is unbound after it (the loop may not run), as is `x`.
        carried = [(v, env[v][1]) for v in sorted(changed) if v in env]
        if any(t == RANGE for _, t in carried):
            raise self.fail(fn, node, "a range cannot be reassigned in a loop")
        items, elem = self.items(fn, iterable, env)
        state_type = " × ".join(_lean_type(t) for _, t in carried) or "Unit"
        init = _tuple([_as_value(env[v][0], t) for v, t in carried])
        subtype = None
        if invariant is not None:
            st = self.fresh("st")
            inv_env = {k: v for k, v in env.items() if k not in changed}
            for i, (v, t) in enumerate(carried):
                inv_env[v] = _from_value(_project(st, i, len(carried)), t)
            if self.ok(fn, invariant, inv_env) is not None:
                raise self.fail(fn, invariant, "a loop invariant must not be able to raise")
            cond = self.expect(fn, invariant, inv_env, PROP)
            subtype = f"{{{st} : {state_type} // {cond}}}"

        def unpack(state: str, inner: _Env) -> str:
            """`let`s binding each carried local to its part of `state`."""
            lets = []
            for i, (v, t) in enumerate(carried):
                var = self.fresh(v)
                lets.append(f"let {var} : {_lean_type(t)} := {_project(state, i, len(carried))};")
                inner[v] = _from_value(var, t)
            return " ".join(lets)

        def repack(after: _Env) -> str:
            parts = []
            for v, t in carried:
                if v not in after or after[v][1] != t:
                    raise self.fail(fn, node, f"`{v}` must keep its type through the loop")
                parts.append(_as_value(after[v][0], t))
            return _tuple(parts)

        def step(ok: bool) -> str:
            """The fold's function; with `ok`, the state is paired with a Bool."""
            s, x = self.fresh("state"), self.fresh(name)
            inner = {k: v for k, v in env.items() if k not in changed}
            whole = f"{s}.1" if ok else f"{s}.val" if subtype else s
            lets = unpack(whole, inner)
            inner[name] = (x, elem)

            def pack(after: _Env) -> str:
                """The new state. Its invariant's proof sits inside the body's
                bindings, so it sees them as locals, not as terms in its goal."""
                value = repack(after)
                if ok or not subtype:
                    return value
                return f"⟨{value}, by have := {s}.property; {self.unfolding(fn, body)}⟩"

            with self.mode(ok=False):
                value = self.block(fn, body, inner, str, pack)
            if ok:
                body_ok = self.block(fn, body, inner, str, lambda _: "true")
                value = f"({value}, {s}.2 && {body_ok})"
                typ = f"({state_type}) × Bool"
            else:
                typ = subtype or state_type
            return f"(fun ({s} : {typ}) ({x} : {_lean_type(elem)}) => {lets} {value})"

        def iterations_ok() -> str | None:
            """Whether every iteration raises nothing: None if none can; if that
            depends only on the item, not on the locals the loop changes, a
            `List.all` over the items (which proofs handle without induction);
            else a fold carrying it with the locals."""
            x, inner = self.fresh(name), {k: v for k, v in env.items() if k not in changed}
            names = [self.fresh(v) for v, _ in carried]
            for (v, t), var in zip(carried, names):
                inner[v] = _from_value(var, t)
            inner[name] = (x, elem)
            before = self.conditions
            body_ok = self.block(fn, body, inner, str, lambda _: "true")
            if self.conditions == before:  # no statement can raise
                return None
            if not any(var in body_ok for var in names):
                return f"(List.all {items} (fun ({x} : {_lean_type(elem)}) => {body_ok}))"
            return f"(List.foldl {step(True)} ({init}, true) {items}).2"

        after = {k: v for k, v in env.items() if k not in changed and k != name}
        ok_iterations = iterations_ok() if self.ok_mode else None
        fold = self.fresh("loop")
        lets = unpack(f"{fold}.val" if subtype else fold, after)
        start = f"⟨{init}, by {self.unfolding(fn, body)}⟩" if subtype else init
        step_fn = step(False)
        term = (
            f"({self.binder(step_fn)} {fold} : {subtype or state_type} := "
            f"List.foldl {step_fn} {start} {items}; "
        )
        term += f"{lets} "
        term += f"{self.block(fn, rest, after, wrap, end)})"
        if self.ok_mode:
            if ok_iterations is not None:
                term = f"({ok_iterations} && {term})"
            term = _guard(self.ok(fn, iterable, env), term)
        return term

    def bind(
        self,
        fn: _Function,
        name: str,
        value: tuple[str, str],
        env: _Env,
        rest: list[ast.stmt],
        wrap: Callable[[str], str],
        end: Callable[[_Env], str] | None,
    ) -> str:
        decl, ref = self.let(name, *value)
        body = self.block(fn, rest, {**env, name: ref}, wrap, end)
        return f"({decl} {body})"

    def merge(
        self,
        fn: _Function,
        node: ast.If,
        cond: str,
        env: _Env,
        rest: list[ast.stmt],
        wrap: Callable[[str], str],
        end: Callable[[_Env], str] | None,
    ) -> str:
        """An `if` whose branches only assign: bind each changed local to
        `if cond then <its value after body> else <its value after orelse>`."""
        changed = sorted(
            {
                n.id
                for st in node.body + node.orelse
                for n in ast.walk(st)
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
            }
        )
        decl, (test, _) = self.let("if", cond, PROP)
        # Every branch value is computed from the locals as they were before the
        # `if`; `env` collects the merged ones for the code after it.
        before, env = env, dict(env)
        decls = []
        branches_ok = None
        if self.ok_mode:
            # Whether the branch taken raises, before the values it leaves.
            yes = self.block(fn, node.body, before, str, lambda _: "true")
            no = self.block(fn, node.orelse, before, str, lambda _: "true")
            branches_ok = f"(if {test} then {yes} else {no})"
        for name in changed:
            yes = self.value_after(fn, node.body, before, name)
            no = self.value_after(fn, node.orelse, before, name)
            if yes is None or no is None:
                env.pop(name, None)  # assigned on one branch only: unbound after
                continue
            if len(yes[1] | no[1]) != 1:
                raise self.fail(fn, node, f"`{name}` is an int on one path, a bool on another")
            (typ,) = yes[1]
            let, env[name] = self.let(name, f"(if {test} then {yes[0]} else {no[0]})", typ)
            decls.append(let)
        rest_term = self.block(fn, rest, env, wrap, end)
        if branches_ok is None:
            return f"({' '.join([decl, *decls])} {rest_term})"
        if decls:
            rest_term = f"({' '.join(decls)} {rest_term})"
        return f"({decl} ({branches_ok} && {rest_term}))"

    def exits(self, fn: _Function, stmts: list[ast.stmt], env: _Env) -> list[_Env]:
        """The environments on each path through `stmts` that falls off the end."""
        found: list[_Env] = []

        def end(after: _Env) -> str:
            found.append(after)
            return "_"

        with self.mode(ok=False):
            self.block(fn, stmts, env, str, end)
        return found

    def join(
        self,
        fn: _Function,
        node: ast.If,
        cond: str,
        env: _Env,
        exits: tuple[list[_Env], list[_Env]],
        rest: list[ast.stmt],
        wrap: Callable[[str], str],
        end: Callable[[_Env], str] | None,
    ) -> str:
        """An `if` both of whose branches may continue: `rest` becomes one
        local function of the locals the branches change, called at each exit."""
        changed = sorted(
            {
                n.id
                for st in node.body + node.orelse
                for n in ast.walk(st)
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
            }
        )
        every_exit = [*exits[0], *exits[1]]
        params: list[tuple[str, str]] = []
        rest_env = dict(env)
        for name in changed:
            rest_env.pop(name, None)  # differs per path; unbound unless a parameter
            types_seen = {e[name][1] for e in every_exit if name in e}
            if all(name in e for e in every_exit) and len(types_seen) == 1:
                params.append((name, types_seen.pop()))
        k = self.fresh("k")
        binders = []
        for name, typ in params:
            var = self.fresh(name)
            binders.append(f"({var} : {_lean_type(typ)})")
            rest_env[name] = _from_value(var, typ)
        body = self.block(fn, rest, rest_env, wrap, end)
        k_def = (
            f"let {k} := fun {' '.join(binders)} => {body};" if params else f"let {k} := {body};"
        )

        def call_k(after: _Env) -> str:
            args = [_as_value(after[n][0], t) for n, t in params]
            return f"({k} {' '.join(args)})" if args else k

        yes = self.block(fn, node.body, env, wrap, call_k)
        no = self.block(fn, node.orelse, env, wrap, call_k)
        return f"({k_def} (if {cond} then {yes} else {no}))"

    def value_after(
        self, fn: _Function, stmts: list[ast.stmt], env: _Env, name: str
    ) -> tuple[str, set[str]] | None:
        """The value of `name` after `stmts`, which do not return, and its types
        on each path; None if some path leaves it unbound."""
        types_seen: set[str] = set()

        def end(after: _Env) -> str:
            if name not in after:
                raise _Unbound
            code, typ = after[name]
            types_seen.add(typ)
            return code

        try:
            with self.mode(ok=False):
                code = self.block(fn, stmts, env, str, end)
        except _Unbound:
            return None
        return code, types_seen

    def expect(self, fn: _Function, node: ast.expr, env: _Env, typ: str) -> str:
        """`node`, which must have type `typ`. An `int` is accepted as an
        `int | None`: that never raises. The reverse is `as_int`'s job. `[]`
        is a list of any type."""
        if (
            isinstance(node, ast.List)
            and not node.elts
            and isinstance(typ, _ListOf)
            and typ != SHAPE
        ):
            return f"([] : {typ})"
        if isinstance(node, ast.Tuple) and typ == SHAPE:
            return f"([{', '.join(self.expect(fn, e, env, INT) for e in node.elts)}] : List Int)"
        if (
            isinstance(node, ast.Tuple)
            and isinstance(typ, _TupleOf)
            and len(node.elts) == len(typ.items)
        ):
            return _tuple(
                [_as_value(self.expect(fn, e, env, t), t) for e, t in zip(node.elts, typ.items)]
            )
        code, actual = self.expr(fn, node, env)
        if actual == INT and typ == OPT:
            return f"(some {code})"
        if actual != typ:
            raise self.fail(fn, node, f"expected {_a(typ)}, not {_a(actual)}")
        return code

    def as_int(self, fn: _Function, node: ast.expr, env: _Env) -> str:
        """`node` used where Python needs an int (arithmetic, ordering, indexing,
        `min`, `range`...), which raises TypeError on None: an `int | None` is
        read as its int, and `ok` requires it not to be None (see `int_ok`)."""
        return self.number(fn, node, env, rat=False)

    def number(self, fn: _Function, node: ast.expr, env: _Env, *, rat: bool) -> str:
        """`node` as an operand of int arithmetic (`as_int`), or with `rat` of
        `Fraction` arithmetic, into which ints are cast as Python converts them.
        The cast is pushed through int `+ - * **` to the leaves (it commutes
        with them), so `grind` sees one linear problem over the rationals."""
        code, actual = self.expr(fn, node, env)
        if rat and actual == INT:
            match node:
                case ast.Constant(value=int() as v):
                    return f"({v} : Rat)"
                case ast.BinOp(left=l, op=op, right=r) if type(op) in _ARITH:
                    a, b = (self.number(fn, n, env, rat=True) for n in (l, r))
                    return f"({a} {_ARITH[type(op)]} {b})"
                case ast.BinOp(left=l, op=ast.Pow(), right=ast.Constant(value=int() as k)):
                    return f"({self.number(fn, l, env, rat=True)} ^ ({k} : Nat))"
                case ast.UnaryOp(op=ast.USub(), operand=a):
                    return f"(-{self.number(fn, a, env, rat=True)})"
        if actual == OPT:
            code, actual = f"(Option.getD {code} 0)", INT
        if actual == INT:
            return f"(({code} : Int) : Rat)" if rat else code
        if actual == FRAC and rat:
            return code
        want = "an int or a Fraction" if rat else "an int"
        raise self.fail(fn, node, f"expected {want}, not {_a(actual)}")

    def numeric(self, fn: _Function, nodes: list[ast.expr], env: _Env) -> str:
        """The type of arithmetic on `nodes`: `Fraction` if any is one, else int."""
        return FRAC if any(self.expr(fn, n, env)[1] == FRAC for n in nodes) else INT

    def int_ok(self, fn: _Function, node: ast.expr, env: _Env) -> str | None:
        """When `node`, used as an int (`as_int`), raises nothing: it raises
        nothing itself, and is not None."""
        code, actual = self.expr(fn, node, env)
        return _conj(self.ok(fn, node, env), f"({code} ≠ none)" if actual == OPT else None)

    def ok(self, fn: _Function, node: ast.expr, env: _Env) -> str | None:
        """When evaluating `node` raises no exception, as a Lean Prop; None
        when it never raises. Follows Python's evaluation order and
        short-circuiting: `b` in `a and b` is evaluated only if `a` holds."""
        condition = self.raises_unless(fn, node, env)
        self.conditions += condition is not None
        return condition

    def raises_unless(self, fn: _Function, node: ast.expr, env: _Env) -> str | None:
        """`ok`'s condition, before counting it."""
        if (op := self.array_op(fn, node, env)) is not None:
            return _conj(*(self.ok(fn, n, env) for n in op.operands), *op.checks)
        match node:
            case ast.UnaryOp(op=ast.Not(), operand=a):
                return self.ok(fn, a, env)
            case ast.UnaryOp(operand=a):
                return self.int_ok(fn, a, env)
            case ast.BinOp(left=l, right=r) if _partial_op(node):
                rat = self.numeric(fn, [l, r], env) == FRAC
                divisor = self.number(fn, r, env, rat=rat)
                return _conj(self.int_ok(fn, l, env), self.int_ok(fn, r, env), f"({divisor} ≠ 0)")
            case ast.BinOp(left=l, op=ast.Add(), right=r) if isinstance(
                self.expr(fn, l, env)[1], _ListOf
            ):
                return _conj(self.ok(fn, l, env), self.ok(fn, r, env))
            case ast.BinOp(left=l, right=r):
                return _conj(self.int_ok(fn, l, env), self.int_ok(fn, r, env))
            case ast.BoolOp(op=op, values=values):
                acc = self.ok(fn, values[-1], env)
                for v in reversed(values[:-1]):
                    if acc is not None:
                        p = self.expect(fn, v, env, PROP)
                        acc = f"({p} → {acc})" if isinstance(op, ast.And) else f"(¬{p} → {acc})"
                    acc = _conj(self.ok(fn, v, env), acc)
                return acc
            case ast.Compare(left=left, ops=ops, comparators=comparators):
                # `a < b < c` evaluates `c` only if `a < b` holds; ordering an
                # `int | None` raises TypeError when it is None.
                values = [left, *comparators]
                operands = self.operands(fn, values, env)
                acc = None
                for i in range(len(ops), 0, -1):
                    a, b = operands[i - 1], operands[i]
                    if acc is not None:
                        acc = f"(({self.compare(fn, node, ops[i - 1], a, b)}) → {acc})"
                    ordering = isinstance(ops[i - 1], (ast.Lt, ast.LtE, ast.Gt, ast.GtE))
                    not_none = [f"({c} ≠ none)" for c, t in (a, b) if ordering and t == OPT]
                    acc = _conj(self.ok(fn, values[i], env), *not_none, acc)
                return _conj(self.ok(fn, left, env), acc)
            case ast.Subscript(value=v, slice=ast.Slice(lower=lo, upper=hi)):
                parts = [self.ok(fn, n, env) for n in (v, lo, hi) if n is not None]
                return _conj(*parts)
            case ast.Subscript(value=v) if isinstance(self.expr(fn, v, env)[1], _TupleOf):
                return self.ok(fn, v, env)  # the index is a literal, checked when translated
            case ast.Subscript(value=v, slice=i):
                xs, idx = self.expr(fn, v, env)[0], self.as_int(fn, i, env)
                n = f"((List.length {xs} : Nat) : Int)"
                return _conj(
                    self.ok(fn, v, env), self.int_ok(fn, i, env), f"(-{n} ≤ {idx} ∧ {idx} < {n})"
                )
            case ast.Attribute(value=v):
                return self.ok(fn, v, env)  # a record's field: reading it never raises
            case ast.List(elts=elts) | ast.Tuple(elts=elts):
                return _conj(*(self.ok(fn, e, env) for e in elts))
            case ast.ListComp() | ast.GeneratorExp():
                return self.ok_comprehension(fn, node, env)
            case ast.IfExp(test=test, body=body, orelse=orelse):
                yes, no = self.ok(fn, body, env), self.ok(fn, orelse, env)
                branch = None
                if yes is not None or no is not None:
                    cond = self.expect(fn, test, env, PROP)
                    branch = f"(if {cond} then {yes or 'True'} else {no or 'True'})"
                return _conj(self.ok(fn, test, env), branch)
            case ast.Call(func=ast.Attribute(value=v, attr=method), args=[x]):
                # `xs.index(x)` raises ValueError when `x` is not in `xs`.
                absent = None
                if method == "index":
                    xs, item = self.method_operands(fn, node, env)
                    absent = f"({item} ∈ {xs})"
                elif method == "split" and self.expr(fn, v, env)[1] == STR:
                    absent = f"({self.expect(fn, x, env, STR)} ≠ [])"
                return _conj(self.ok(fn, v, env), self.ok(fn, x, env), absent)
            case ast.Call(
                func=ast.Name(id=name), args=[ast.GeneratorExp() as gen], keywords=[]
            ) if name not in env and self.resolve(fn, node, name) in (builtins.all, builtins.any):
                return self.ok_until(fn, gen, env, keep_going=self.resolve(fn, node, name) is all)
            case ast.Call(func=ast.Name(id=name), args=args, keywords=keywords):
                # Every argument is evaluated, `implies`'s included.
                callee = self.resolve(fn, node, name)
                ints = callee in (builtins.abs, builtins.range) or (
                    callee in (builtins.min, builtins.max) and len(args) > 1
                )
                parts = [(self.int_ok if ints else self.ok)(fn, a, env) for a in args]
                parts += [self.ok(fn, k.value, env) for k in keywords]
                if callee in (builtins.min, builtins.max) and len(args) == 1:
                    parts.append(f"({self.items(fn, args[0], env)[0]} ≠ [])")  # else ValueError
                if callee is fractions.Fraction and len(args) == 2:
                    parts.append(f"({self.number(fn, args[1], env, rat=True)} ≠ 0)")
                if _constrained(callee):
                    # pydantic raises ValidationError unless each constraint holds.
                    rec = _runtime_type(callee)
                    values = self.field_values(fn, node, rec, args, keywords, env)
                    parts += self.constraints(rec, values.__getitem__)
                if isinstance(callee, types.FunctionType) and callee not in (implies, fits):
                    f = self.function(callee)
                    if self.partial(f):
                        self.expr(fn, node, env)  # defines `f` and `«f'ok»`
                        codes = [
                            _as_value(self.expect(fn, a, env, t), t)
                            for a, (_, t) in zip(args, f.params)
                        ]
                        call = " ".join([lean_name(f"{f.name}'ok"), *codes])
                        parts.append(f"(({call}) = true)")
                return _conj(*parts)
        return None

    def ok_bool(self, fn: _Function, node: ast.expr, env: _Env) -> str | None:
        """`ok` as a `Bool`. `and`/`or`/`implies` become `&&`/`||`, so only each
        small condition is decided: one `decide` of a long chain needs a
        `Decidable` instance as large as the chain."""
        match node:
            case ast.BoolOp(op=op, values=values):
                acc = self.ok_bool(fn, values[-1], env)
                for v in reversed(values[:-1]):
                    if acc is not None:
                        p = f"(decide {self.expect(fn, v, env, PROP)})"
                        acc = f"(!{p} || {acc})" if isinstance(op, ast.And) else f"({p} || {acc})"
                    acc = _band(self.ok_bool(fn, v, env), acc)
                return acc
            case ast.Call(func=ast.Name(id=name), args=[a, b], keywords=[]) if (
                name not in env and self.resolve(fn, node, name) is implies
            ):
                return _band(self.ok_bool(fn, a, env), self.ok_bool(fn, b, env))
        ok = self.ok(fn, node, env)
        return None if ok is None else f"(decide {ok})"

    def ok_comprehension(
        self, fn: _Function, node: ast.ListComp | ast.GeneratorExp, env: _Env
    ) -> str | None:
        """The iterable raises nothing, nor, for each element, do the `if`s
        (each only if those before it hold) or the element (if they all do)."""
        source, inner, var = self.generator(fn, node, env, filtered=False)
        acc = self.ok(fn, node.elt, inner)
        for c in reversed(node.generators[0].ifs):
            if acc is not None:
                acc = f"({self.expect(fn, c, inner, PROP)} → {acc})"
            acc = _conj(self.ok(fn, c, inner), acc)
        each = None if acc is None else f"((List.all {source} (fun {var} => decide {acc})) = true)"
        return _conj(self.ok(fn, node.generators[0].iter, env), each)

    def ok_until(
        self, fn: _Function, node: ast.GeneratorExp, env: _Env, *, keep_going: bool
    ) -> str | None:
        """`all` (`keep_going`=True) or `any` of a generator: Python evaluates the
        elements in order and stops at the first value that is not `keep_going`, so
        an element (its `if`s, then its value) must raise nothing only if every
        element before it let evaluation go on: a right fold over the elements.
        It holds whenever every element raises nothing, which proofs find easier
        to show, so that comes first, as an alternative."""
        source, inner, var = self.generator(fn, node, env, filtered=False)
        ifs = node.generators[0].ifs
        oks = [self.ok(fn, c, inner) for c in ifs]
        elt_ok = self.ok(fn, node.elt, inner)
        source_ok = self.ok(fn, node.generators[0].iter, env)
        if elt_ok is None and all(ok is None for ok in oks):
            return source_ok
        rest = self.fresh("rest")
        go_on = f"({rest} = true)"
        value = self.expect(fn, node.elt, inner, PROP)
        stops = f"({value} → {go_on})" if keep_going else f"(¬{value} → {go_on})"
        until, every = _conj(elt_ok, stops), elt_ok
        for c, ok in reversed(list(zip(ifs, oks))):
            cond = self.expect(fn, c, inner, PROP)
            until = _conj(ok, f"(if {cond} then {until} else {go_on})")
            every = _conj(ok, None if every is None else f"({cond} → {every})")
        until = f"((List.foldr (fun {var} {rest} => decide {until}) true {source}) = true)"
        every = f"((List.all {source} (fun {var} => decide {every})) = true)"
        return _conj(source_ok, f"({every} ∨ {until})")

    def generator(
        self,
        fn: _Function,
        node: ast.ListComp | ast.GeneratorExp,
        env: _Env,
        *,
        filtered: bool = True,
    ) -> tuple[str, _Env, str]:
        """`for x in xs if c` as the list of `x`s it yields, the environment of the
        element expression, and the Lean name bound to `x`."""
        match node.generators:
            case [ast.comprehension(target=ast.Name(id=name), iter=it, ifs=ifs, is_async=0)]:
                pass
            case _:
                raise self.fail(fn, node, "only one `for <name> in ...` is supported")
        source, elem = self.items(fn, it, env)
        var = self.fresh(name)
        inner = {**env, name: (var, elem)}
        if filtered and ifs:
            cond = _conj(*(self.expect(fn, c, inner, PROP) for c in ifs))
            source = f"(List.filter (fun {var} => decide {cond}) {source})"
        return source, inner, var

    def items(self, fn: _Function, node: ast.expr, env: _Env) -> tuple[str, str]:
        """What `for x in <node>` iterates over: a list, a `range`, or a
        generator expression, as a Lean `List`; and the type of its elements."""
        if isinstance(node, ast.GeneratorExp):
            source, inner, var = self.generator(fn, node, env)
            code, elem = self.expr(fn, node.elt, inner)
            if _list(elem) is None:
                raise self.fail(fn, node.elt, f"a generator of {_python(elem)}s is not supported")
            return _mapped(var, code, source), elem
        code, typ = self.expr(fn, node, env)
        if typ == RANGE:
            return code, INT
        if typ == STR:  # each character is a str of length 1
            c = self.fresh("c")
            return f"(List.map (fun {c} => [{c}]) {code})", STR
        if not isinstance(typ, _ListOf):
            raise self.fail(fn, node, "only a list, a range or a generator can be iterated")
        return code, typ.elem

    def numbers(self, fn: _Function, node: ast.expr, env: _Env) -> tuple[str, str]:
        """`items`, which must be ints or `Fraction`s (for `sum`, `min`, `max`),
        and which of the two."""
        code, elem = self.items(fn, node, env)
        if elem not in (INT, FRAC):
            raise self.fail(fn, node, f"expected ints or Fractions, not {_python(elem)}s")
        return code, elem

    def operands(self, fn: _Function, nodes: list[ast.expr], env: _Env) -> list[tuple[str, str]]:
        """A comparison's operands; a `[]` takes the list type of one it is
        compared with, and ints compared with a `Fraction` are cast (`number`)."""
        out = [self.expr(fn, n, env) for n in nodes]
        rat = any(t == FRAC for _, t in out)
        for i, n in enumerate(nodes):
            if isinstance(n, ast.List) and not n.elts:
                # Never a shape: `[]` is a list, which no tuple equals.
                near = [
                    t
                    for _, t in out[max(i - 1, 0) : i + 2]
                    if isinstance(t, _ListOf) and t != SHAPE
                ]
                typ = next((t for t in near if t != LIST), LIST)
                out[i] = (f"([] : {typ})", typ)
            elif rat and out[i][1] == INT:
                out[i] = (self.number(fn, n, env, rat=True), FRAC)
        return out

    def compare(
        self, fn: _Function, node: ast.AST, op: ast.cmpop, a: tuple[str, str], b: tuple[str, str]
    ) -> str:
        (lhs, ta), (rhs, tb) = a, b
        if isinstance(op, (ast.Is, ast.IsNot)) and _NONE in (lhs, rhs) and {ta, tb} == {OPT}:
            return f"{lhs} {'=' if isinstance(op, ast.Is) else '≠'} {rhs}"
        if isinstance(op, (ast.In, ast.NotIn)) and ta == tb == STR:
            # A substring test, not membership.
            self.helpers.add("«lilproof'infix»")
            test = f"(«lilproof'infix» {lhs} {rhs} = true)"
            return test if isinstance(op, ast.In) else f"¬{test}"
        if isinstance(op, (ast.In, ast.NotIn)) and (tb == RANGE or isinstance(tb, _ListOf)):
            elem = INT if tb == RANGE else tb.elem
            if ta == INT and elem == OPT:
                lhs, ta = f"(some {lhs})", OPT
            if ta == elem:
                return f"{lhs} {'∈' if isinstance(op, ast.In) else '∉'} {rhs}"
        if isinstance(op, (ast.In, ast.NotIn)) and isinstance(tb, _TupleOf):
            # `x in (a, b)`: `x == a or x == b`. Each side is bound once.
            x, t, n = self.fresh("x"), self.fresh("t"), len(tb.items)
            items = [_from_value(_project(t, i, n), u) for i, u in enumerate(tb.items)]
            tests = [self.compare(fn, node, ast.Eq(), _from_value(x, ta), item) for item in items]
            test = f"({' ∨ '.join(tests)})" if isinstance(op, ast.In) else f"¬({' ∨ '.join(tests)})"
            return f"(let {x} := {_as_value(lhs, ta)}; let {t} := {rhs}; {test})"
        if (
            isinstance(op, (ast.Eq, ast.NotEq))
            and isinstance(ta, _TupleOf)
            and isinstance(tb, _TupleOf)
        ):
            # Item by item, as Python compares tuples; of different lengths, never equal.
            if len(ta.items) != len(tb.items):
                return "False" if isinstance(op, ast.Eq) else "True"
            x, y, n = self.fresh("x"), self.fresh("y"), len(ta.items)
            tests = [
                self.compare(
                    fn,
                    node,
                    ast.Eq(),
                    _from_value(_project(x, i, n), u),
                    _from_value(_project(y, i, n), v),
                )
                for i, (u, v) in enumerate(zip(ta.items, tb.items))
            ]
            test = f"({' ∧ '.join(tests)})" if isinstance(op, ast.Eq) else f"¬({' ∧ '.join(tests)})"
            return f"(let {x} := {lhs}; let {y} := {rhs}; {test})"
        if isinstance(op, (ast.Eq, ast.NotEq)) and SHAPE in (ta, tb) and ta != tb:
            # A shape is a tuple: it equals a tuple of the same ints (never a list).
            shape, (t, items) = (lhs, (rhs, tb)) if ta == SHAPE else (rhs, (lhs, ta))
            if isinstance(items, _TupleOf) and all(u == INT for u in items.items):
                x, n = self.fresh("t"), len(items.items)
                listed = f"[{', '.join(_project(x, i, n) for i in range(n))}]"
                return f"(let {x} := {t}; {shape} {_COMPARE[type(op)]} {listed})"
        if isinstance(op, (ast.Eq, ast.NotEq)) and ta == tb and isinstance(ta, (_ListOf, _Record)):
            return f"{lhs} {_COMPARE[type(op)]} {rhs}"
        if type(op) in _COMPARE and ta == tb == STR:
            # Equal, or ordered by code points from the first difference, as a list of `Char`s.
            return f"{lhs} {_COMPARE[type(op)]} {rhs}"
        if isinstance(op, (ast.Eq, ast.NotEq)) and ta == tb == PROP:
            return f"({lhs} ↔ {rhs})" if isinstance(op, ast.Eq) else f"¬({lhs} ↔ {rhs})"
        if isinstance(op, (ast.Eq, ast.NotEq)) and OPT in (ta, tb) and {ta, tb} <= {INT, OPT}:
            # None equals only None, and `==` never raises.
            lhs, rhs = (f"(some {c})" if t == INT else c for c, t in ((lhs, ta), (rhs, tb)))
            return f"{lhs} {_COMPARE[type(op)]} {rhs}"
        if (
            type(op) in _COMPARE
            and {ta, tb} <= {INT, OPT, FRAC}
            and not (isinstance(op, (ast.Eq, ast.NotEq)) and OPT in (ta, tb))
        ):
            # Ordering an `int | None` raises TypeError on None; `ok` rules it
            # out. Ints compared with a `Fraction` compare as rationals.
            rat = FRAC in (ta, tb)
            codes = []
            for c, t in ((lhs, ta), (rhs, tb)):
                c = f"(Option.getD {c} 0)" if t == OPT else c
                codes.append(f"(({c} : Int) : Rat)" if rat and t != FRAC else c)
            return f"{codes[0]} {_COMPARE[type(op)]} {codes[1]}"
        raise self.fail(
            fn,
            node,
            "compare ints with <, <=, >, >=, ==, !=; bools, lists, tuples and records with "
            "== and !=; `in` a list or tuple; `is None` an `int | None`",
        )

    def guarded(self, conds: list[ast.expr], parts: list[str], sep: str, branches: str) -> str:
        """`parts` joined by `sep`, each of whose later ones Python evaluates only
        if the one before (from `conds`) lets it; where `hoist` bound a call under
        that condition, `if h : <part> then <branches with the rest>`."""
        if not any(c in self.guards for c in conds):
            return "(" + sep.join(parts) + ")"
        acc = parts[-1]
        for c, part in zip(reversed(conds[: len(parts) - 1]), reversed(parts[:-1])):
            if c in self.guards:
                acc = f"(if {self.guards[c]} : {part} then {branches.format(acc)})"
            else:
                acc = f"({part}{sep}{acc})"
        return acc

    def expr(self, fn: _Function, node: ast.expr, env: _Env) -> tuple[str, str]:
        if node in self.hoisted:
            return self.hoisted[node]
        if (op := self.array_op(fn, node, env)) is not None:
            return op.code, op.typ
        match node:
            case ast.Constant(value=bool() as b):
                return ("True" if b else "False"), PROP
            case ast.Constant(value=int() as v):
                # Typed, or Lean reads an all-literal subterm like `3 - 5 = 0`
                # as `Nat`, where it is true.
                return f"({v} : Int)", INT
            case ast.Constant(value=None):
                return _NONE, OPT
            case ast.Constant(value=str() as s):
                return _str_literal(fn, node, s), STR
            case ast.Name(id=name):
                if name in env:
                    return env[name]
                if name in fn.assigned:
                    raise self.fail(fn, node, "may be unassigned here")
                return self.constant(fn, node, name)
            case ast.UnaryOp(op=ast.USub() | ast.UAdd() as op, operand=a):
                typ = self.numeric(fn, [a], env)
                x = self.number(fn, a, env, rat=typ == FRAC)
                return (f"(-{x})" if isinstance(op, ast.USub) else x), typ
            case ast.UnaryOp(op=ast.Not(), operand=a):
                return f"(¬{self.expect(fn, a, env, PROP)})", PROP
            case ast.BinOp(left=l, op=op, right=r) if type(op) in _ARITH:
                lhs, typ = self.expr(fn, l, env)  # once: operands nest
                if isinstance(op, ast.Add) and (isinstance(typ, _ListOf) or typ == STR):
                    return f"({lhs} ++ {self.expect(fn, r, env, typ)})", typ
                typ = self.numeric(fn, [l, r], env)
                lhs, rhs = (self.number(fn, n, env, rat=typ == FRAC) for n in (l, r))
                return f"({lhs} {_ARITH[type(op)]} {rhs})", typ
            case ast.BinOp(left=l, op=ast.Pow(), right=ast.Constant(value=int() as k)) if (
                not isinstance(k, bool) and k >= 0
            ):
                typ = self.numeric(fn, [l], env)
                return f"({self.number(fn, l, env, rat=typ == FRAC)} ^ ({k} : Nat))", typ
            case ast.BinOp(op=ast.Pow()):
                raise self.fail(fn, node, "the exponent must be a non-negative integer literal")
            case ast.BinOp(left=l, op=ast.Div() | ast.FloorDiv() | ast.Mod() as op, right=r) if (
                self.numeric(fn, [l, r], env) == FRAC
            ):
                # Exact division; `//` floors to an int and `%` is what remains,
                # as `Fraction` defines them. A zero divisor raises; see `ok`.
                a, b = (self.number(fn, n, env, rat=True) for n in (l, r))
                if isinstance(op, ast.Div):
                    return f"({a} / {b})", FRAC
                if isinstance(op, ast.FloorDiv):
                    return f"(Rat.floor ({a} / {b}))", INT
                x, y = self.fresh("x"), self.fresh("y")
                return (
                    f"(let {x} := {a}; let {y} := {b}; {x} - {y} * ((Rat.floor ({x} / {y}) : Int) : Rat))",
                    FRAC,
                )
            case ast.BinOp(
                left=l, op=ast.FloorDiv() | ast.Mod() as op, right=ast.Constant(value=int() as k)
            ) if not isinstance(k, bool) and k > 0:
                # For a positive divisor, Python's floor division and Lean's
                # Euclidean `/` and `%` agree. For others they differ, or Python raises.
                sym = "/" if isinstance(op, ast.FloorDiv) else "%"
                return f"({self.as_int(fn, l, env)} {sym} ({k} : Int))", INT
            case ast.BinOp(left=l, op=ast.FloorDiv() | ast.Mod() as op, right=r):
                # Python floors; `Int.fdiv`/`Int.fmod` floor too. Python raises on
                # a zero divisor, which `ok` makes the proof rule out.
                lhs, rhs = self.as_int(fn, l, env), self.as_int(fn, r, env)
                name = "Int.fdiv" if isinstance(op, ast.FloorDiv) else "Int.fmod"
                return f"({name} {lhs} {rhs})", INT
            case ast.BinOp(op=ast.Div()):
                raise self.fail(fn, node, "`/` of ints produces a float; use `//` or `Fraction`")
            case ast.BoolOp(op=op, values=values):
                parts = [self.expect(fn, v, env, PROP) for v in values]
                if isinstance(op, ast.And):
                    return self.guarded(values[:-1], parts, " ∧ ", "{} else False"), PROP
                return self.guarded(values[:-1], parts, " ∨ ", "True else {}"), PROP
            case ast.Compare(left=left, ops=ops, comparators=comparators):
                operands = self.operands(fn, [left, *comparators], env)
                terms = [
                    self.compare(fn, node, op, operands[i], operands[i + 1])
                    for i, op in enumerate(ops)
                ]
                return self.guarded(comparators, terms, " ∧ ", "{} else False"), PROP
            case ast.List(elts=elts, ctx=ast.Load()):
                kinds = {self.expr(fn, e, env)[1] for e in elts} or {INT}
                elem = OPT if kinds == {INT, OPT} else next(iter(kinds))
                typ = _list(elem)
                if typ is None or (len(kinds) > 1 and elem != OPT):
                    raise self.fail(
                        fn, node, "a list's items must be ints, `int | None`s or one record type"
                    )
                codes = ", ".join(self.expect(fn, e, env, elem) for e in elts)
                return f"([{codes}] : {typ})", typ
            case ast.ListComp(elt=elt):
                source, inner, var = self.generator(fn, node, env)
                code, elem = self.expr(fn, elt, inner)
                typ = _list(elem)
                if typ is None:
                    raise self.fail(fn, elt, f"a list of {_python(elem)}s is not supported")
                return _mapped(var, code, source), typ
            case ast.Subscript(value=v, slice=ast.Slice(lower=lo, upper=hi, step=None)):
                self.helpers.add("«lilproof'clamp»")
                xs, typ = self.expr(fn, v, env)
                if not isinstance(typ, _ListOf) and typ != STR:
                    raise self.fail(fn, node, "only a list or a str can be sliced")
                start = "(0 : Int)" if lo is None else self.expect(fn, lo, env, INT)
                if hi is None:
                    self.helpers.add("«lilproof'drop»")
                    return f"(«lilproof'drop» {xs} {start})", typ
                self.helpers.add("«lilproof'slice»")
                return f"(«lilproof'slice» {xs} {start} {self.expect(fn, hi, env, INT)})", typ
            case ast.Subscript(slice=ast.Slice()):
                raise self.fail(fn, node, "slices with a step are not supported")
            case ast.Subscript(value=v, slice=i) if isinstance(self.expr(fn, v, env)[1], _TupleOf):
                code, typ = self.expr(fn, v, env)
                n = len(typ.items)
                k = _literal_int(i)
                if k is None or not -n <= k < n:
                    raise self.fail(fn, node, f"index a tuple of {n} with a literal in [{-n}, {n})")
                k %= n
                return _from_value(_project(code, k, n), typ.items[k])
            case ast.Tuple(elts=[], ctx=ast.Load()):
                return "([] : List Int)", SHAPE  # `()`: a tuple of no ints, as a 0-D shape is
            case ast.Tuple(elts=elts, ctx=ast.Load()):
                parts = [self.expr(fn, e, env) for e in elts]
                typ = _tuple_type([t for _, t in parts])
                if typ is None:
                    raise self.fail(fn, node, "a tuple's items must be values lilproof can hold")
                return _tuple([_as_value(c, t) for c, t in parts]), typ
            case ast.Subscript(value=v, slice=i):
                xs, typ = self.expr(fn, v, env)
                if typ != RANGE and typ != STR and not isinstance(typ, _ListOf):
                    raise self.fail(fn, node, "only a list, a str or a range can be indexed")
                self.helpers.update(("«lilproof'get»", "«lilproof'index»"))
                item = f"(«lilproof'get» {xs} {self.as_int(fn, i, env)})"
                if typ == STR:
                    return f"[{item}]", STR  # a str of one character
                return item, INT if typ == RANGE else typ.elem
            case ast.IfExp(test=test, body=body, orelse=orelse):
                cond = self.expect(fn, test, env, PROP)
                yes, typ = self.expr(fn, body, env)
                no, other = self.expr(fn, orelse, env)
                if {typ, other} == {INT, OPT}:  # either may be None: an `int | None`
                    yes = self.expect(fn, body, env, OPT)
                    no, typ = self.expect(fn, orelse, env, OPT), OPT
                elif other != typ:
                    no = self.expect(fn, orelse, env, typ)  # reports the mismatch
                h = f"{self.guards[test]} : " if test in self.guards else ""
                return f"(if {h}{cond} then {yes} else {no})", typ
            case ast.Attribute(value=v, attr=attr):
                code, typ = self.expr(fn, v, env)
                if typ == FRAC and attr in ("numerator", "denominator"):
                    # Both normalized: lowest terms, positive denominator.
                    part = (
                        f"(Rat.num {code})"
                        if attr == "numerator"
                        else f"((Rat.den {code} : Nat) : Int)"
                    )
                    return part, INT
                fields = dict(typ.fields) if isinstance(typ, _Record) else {}
                if attr not in fields:
                    raise self.fail(fn, node, "only a record's fields can be read")
                return _from_value(f"({typ}.{lean_name(attr)} {code})", fields[attr])
            case ast.Call(
                func=ast.Attribute(value=v, attr="split" | "strip" | "lstrip" | "rstrip" as method),
                args=[x],
                keywords=[],
            ) if self.expr(fn, v, env)[1] == STR:
                # With an explicit argument only: without one they split and strip
                # Unicode whitespace, which Lean's tables do not match.
                s, arg = self.expr(fn, v, env)[0], self.expect(fn, x, env, STR)
                if method == "split":
                    self.helpers.add("«lilproof'split»")
                    return f"(«lilproof'split» {s} {arg})", _list(STR)
                self.helpers.update(("«lilproof'lstrip»", "«lilproof'rstrip»"))
                left = f"(«lilproof'lstrip» {s} {arg})" if method != "rstrip" else s
                if method == "lstrip":
                    return left, STR
                return f"(«lilproof'rstrip» {left} {arg})", STR
            case ast.Call(func=ast.Attribute(value=v, attr="join"), args=[x], keywords=[]) if (
                self.expr(fn, v, env)[1] == STR
            ):
                parts, elem = self.items(fn, x, env)
                if elem != STR:
                    raise self.fail(fn, node, f"join needs strs, not {_python(elem)}s")
                return f"(List.intercalate {self.expr(fn, v, env)[0]} {parts})", STR
            case ast.Call(
                func=ast.Attribute(value=v, attr="startswith" | "endswith" as method),
                args=[x],
                keywords=[],
            ) if self.expr(fn, v, env)[1] == STR:
                s, part = self.expr(fn, v, env)[0], self.expect(fn, x, env, STR)
                test = "List.isPrefixOf" if method == "startswith" else "List.isSuffixOf"
                return f"({test} {part} {s} = true)", PROP
            case ast.Call(func=ast.Attribute(attr=method), args=[_], keywords=[]) if method in (
                "index",
                "count",
            ):
                xs, item = self.method_operands(fn, node, env)
                name = "List.idxOf" if method == "index" else "List.count"
                return f"(({name} {item} {xs} : Nat) : Int)", INT
            case ast.Call(func=ast.Name(id=name), args=args, keywords=keywords) if not any(
                isinstance(a, ast.Starred) for a in args
            ) and all(k.arg is not None for k in keywords):
                return self.call(fn, node, name, args, keywords, env)
        raise self.fail(fn, node, "unsupported expression")

    def method_operands(self, fn: _Function, node: ast.Call, env: _Env) -> tuple[str, str]:
        """`xs` and `x` in `xs.index(x)` or `xs.count(x)`: a list, and an item of its type."""
        xs, typ = self.expr(fn, node.func.value, env)
        if not isinstance(typ, _ListOf):
            raise self.fail(fn, node, "only a list's `index` and `count` methods are supported")
        return xs, self.expect(fn, node.args[0], env, typ.elem)

    def call(
        self,
        fn: _Function,
        node: ast.Call,
        name: str,
        args: list[ast.expr],
        keywords: list[ast.keyword],
        env: _Env,
    ) -> tuple[str, str]:
        if name in env:
            raise self.fail(fn, node, "cannot call a local variable")
        if name in fn.assigned:
            # A local throughout `fn` (Python raises UnboundLocalError before it is set).
            raise self.fail(fn, node, "may be unassigned here")
        callee = self.resolve(fn, node, name)
        if isinstance(callee, type) and isinstance(rec := _runtime_type(callee), _Record):
            return self.construct(fn, node, rec, args, keywords, env)
        if callee is fractions.Fraction and not keywords and 1 <= len(args) <= 2:
            # `Fraction(a, b)` is `a / b`, raising ZeroDivisionError for 0 (see `ok`).
            for a in args:
                if self.expr(fn, a, env)[1] not in (INT, FRAC):
                    raise self.fail(fn, a, "a Fraction is built from ints and Fractions")
            parts = [self.number(fn, a, env, rat=True) for a in args]
            return (parts[0] if len(parts) == 1 else f"({parts[0]} / {parts[1]})"), FRAC
        if keywords:
            raise self.fail(fn, node, "keyword arguments are only supported when building a record")
        if callee is fits:
            # A tuple of ints, or a shape (an int is no shape: Python raises TypeError).
            if len(args) != 1:
                raise self.fail(fn, node, "fits takes one shape")
            self.helpers.update(_FITS)
            return f"(«lilproof'fits» {self.expect(fn, args[0], env, SHAPE)} = true)", PROP
        if callee is implies:
            if len(args) != 2:
                raise self.fail(fn, node, "implies takes two arguments")
            p, q = (self.expect(fn, a, env, PROP) for a in args)
            return f"({p} → {q})", PROP
        if callee in (builtins.min, builtins.max) and len(args) == 1:
            # Raises ValueError on an empty list, which `ok` rules out.
            source, elem = self.numbers(fn, args[0], env)
            fold = "List.min?" if callee is builtins.min else "List.max?"
            return f"(({fold} {source}).getD (0 : {elem}))", elem
        if callee is builtins.sum and len(args) == 2:
            # `start + x1 + x2 + ...`: of the start's type even when there are none.
            source, elem = self.numbers(fn, args[0], env)
            start, typ = self.expr(fn, args[1], env)
            if typ != elem:
                raise self.fail(fn, node, f"the start must be a {_python(elem)}, as the items are")
            return f"({start} + List.sum {source})", elem
        if callee in (builtins.sum, builtins.len) and len(args) == 1:
            if callee is builtins.sum:
                source, elem = self.numbers(fn, args[0], env)
                if elem == FRAC:
                    # `sum([])` is the int 0, which divides as a float.
                    raise self.fail(fn, node, "sum Fractions with a start: `sum(xs, Fraction(0))`")
                return f"(List.sum {source})", INT
            if isinstance(args[0], ast.GeneratorExp):
                raise self.fail(fn, node, "a generator has no len()")
            code, typ = self.expr(fn, args[0], env)
            source = code if typ == STR else self.items(fn, args[0], env)[0]
            return f"((List.length {source} : Nat) : Int)", INT
        if callee in (builtins.any, builtins.all) and len(args) == 1:
            if not isinstance(args[0], (ast.GeneratorExp, ast.ListComp)):
                raise self.fail(fn, node, f"{name} needs a comprehension of bools")
            source, inner, var = self.generator(fn, args[0], env)
            fold = "List.any" if callee is builtins.any else "List.all"
            elt = self.expect(fn, args[0].elt, inner, PROP)
            return f"(({fold} {source} (fun {var} => decide {elt})) = true)", PROP
        if callee is builtins.range and 1 <= len(args) <= 2:
            bounds = [self.as_int(fn, a, env) for a in args]
            start, stop = ("(0 : Int)", *bounds) if len(bounds) == 1 else bounds
            self.helpers.add("«lilproof'range»")
            return f"(«lilproof'range» {start} {stop})", RANGE
        if callee is builtins.min or callee is builtins.max:
            if len(args) < 2:
                raise self.fail(fn, node, f"{name} needs an iterable, or at least two ints")
            # It returns one of its arguments, so they must have one type:
            # an int returned in place of a Fraction would divide as a float.
            kinds = {FRAC if self.expr(fn, a, env)[1] == FRAC else INT for a in args}
            if len(kinds) > 1:
                raise self.fail(fn, node, f"{name} of ints and Fractions mixed")
            op = "Min.min" if callee is builtins.min else "Max.max"
            typ = kinds.pop()
            codes = [self.number(fn, a, env, rat=typ == FRAC) for a in args]
            out = codes[-1]
            for c in reversed(codes[:-1]):
                out = f"({op} {c} {out})"
            return out, typ
        if callee is builtins.abs:
            if len(args) != 1:
                raise self.fail(fn, node, "abs takes one argument")
            typ = self.numeric(fn, args, env)
            x = self.number(fn, args[0], env, rat=typ == FRAC)
            v = self.fresh("abs")  # bound once: `x` may be large
            return f"(let {v} := {x}; if {v} < 0 then (-{v}) else {v})", typ
        if not isinstance(callee, types.FunctionType):
            raise self.fail(fn, node, f"`{name}` is not a function lilproof can translate")
        f = self.function(callee)
        if len(args) != len(f.params):
            raise self.fail(fn, node, f"{f.name} takes {len(f.params)} arguments")
        codes = []
        for a, (_, typ) in zip(args, f.params):
            code = self.expect(fn, a, env, typ)
            codes.append(_as_value(code, typ))
        # The target as the module binds it may be wrapped (`@requires` above `@prove`).
        self.called_target |= inspect.unwrap(callee) is inspect.unwrap(self.target)
        if f.obj in self.defining and self.stack[-1] is f.obj:
            self.recursed.add(f.obj)  # `define` adds the termination proof
        else:
            self.define(f)
        call = " ".join([lean_name(f.name), *codes])
        call = f"({call})" if codes else call
        return _from_value(call, f.returns)

    def construct(
        self,
        fn: _Function,
        node: ast.Call,
        rec: _Record,
        args: list[ast.expr],
        keywords: list[ast.keyword],
        env: _Env,
    ) -> tuple[str, str]:
        """`Rec(...)`: arguments matched to fields as Python's `__init__` or
        `__new__` would (records have no defaults, so each field gets one)."""
        self.structure(rec)
        codes = self.field_values(fn, node, rec, args, keywords, env)
        return (f"({rec}.mk {' '.join(codes.values())})" if codes else f"{rec}.mk"), rec

    def arrays(self, fn: _Function) -> bool:
        """Whether `fn` may hold NumPy arrays: it takes or returns one, names NumPy,
        or calls a function that returns one. Only then are its `+`s array-checked."""
        if fn.obj not in self.array_users:
            np = sys.modules.get("numpy")
            uses = ARRAY in (fn.returns, *(t for _, t in fn.params))
            for node in (n for s in fn.body for n in ast.walk(s)):
                if uses:
                    break
                if isinstance(node, ast.Name) and np is not None:
                    uses = fn.obj.__globals__.get(node.id) is np
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    callee = fn.obj.__globals__.get(node.func.id)
                    uses = callee is not fn.obj and self.returns_array(callee)
            self.array_users[fn.obj] = uses
        return self.array_users[fn.obj]

    def array_typed(self, fn: _Function, node: ast.expr, env: _Env) -> bool:
        """Whether `node` is an array, judged from its form without translating it
        (translating operands to learn their types would redo each nested `+`)."""
        match node:
            case ast.Name(id=name):
                return name in env and env[name][1] == ARRAY
            case ast.Attribute(value=v, attr="T"):
                return self.array_typed(fn, v, env)
            case ast.BinOp(left=l, op=ast.Add() | ast.Sub() | ast.Mult() | ast.Div(), right=r):
                return self.array_typed(fn, l, env) or self.array_typed(fn, r, env)
            case ast.BinOp(op=ast.MatMult()):
                return True
            case ast.IfExp(body=a, orelse=b):
                return self.array_typed(fn, a, env) or self.array_typed(fn, b, env)
            case ast.Call(func=ast.Attribute(value=ast.Name(id=mod), attr=name)) if self.is_numpy(
                fn, node, mod, env
            ):
                return name in ("zeros", "ones", "matmul", "maximum", "minimum")
            case ast.Call(func=ast.Attribute(value=v, attr="reshape")):
                return self.array_typed(fn, v, env)
            case ast.Call(func=ast.Name(id=name)) if name not in env:
                return self.returns_array(fn.obj.__globals__.get(name))
        return False

    def is_numpy(self, fn: _Function, node: ast.AST, name: str, env: _Env) -> bool:
        """Whether `name` in `fn` is the NumPy module when this line runs: not a local
        (assigned anywhere in `fn`, Python reads it as one throughout), and bound so."""
        if name in env or name in fn.assigned:
            return False
        try:
            return self.resolve(fn, node, name) is sys.modules.get("numpy")
        except Unsupported:
            return False

    def returns_array(self, callee: object) -> bool:
        """Whether `callee` is a function returning an array. Read from its source
        alone: translating it here would emit its declarations out of order."""
        if not isinstance(callee, types.FunctionType):
            return False
        raw = inspect.unwrap(callee)
        if raw not in self.array_returns:
            try:
                self.array_returns[raw] = _parse(raw).returns == ARRAY
            except Unsupported:
                self.array_returns[raw] = False  # reported if it is translated
        return self.array_returns[raw]

    def array_op(self, fn: _Function, node: ast.expr, env: _Env) -> _ArrayOp | None:
        """`node` as a NumPy operation on float arrays, translated as their shapes
        (an element is never read); None if it is not one."""
        np = sys.modules.get("numpy")
        if np is None or not self.arrays(fn):
            return None
        if sys.maxsize != 2**63 - 1 or int(np.__version__.split(".")[0]) < 2:
            # The shape rules (64 dimensions, sizes up to 2**63 - 1) are NumPy 2's on 64 bits.
            raise self.fail(fn, node, "arrays are supported with NumPy 2 on a 64-bit platform")

        def checked(shape: str, ok: str | None, operands: list[ast.expr], *unfold: str) -> _ArrayOp:
            # A new array: NumPy raises unless `ok` holds and it can make the array.
            # `matmul` and `broadcast` are not unfolded: header lemmas give their
            # shapes and tests for each rank up to 4.
            self.helpers.update((*unfold, *_FITS))
            checks = [f"({ok} = true)"] if ok else []
            return _ArrayOp(shape, ARRAY, [*checks, f"(«lilproof'fits» {shape} = true)"], operands)

        match node:
            case ast.Attribute(value=v, attr=attr) if self.array_typed(fn, v, env):
                x = self.expect(fn, v, env, ARRAY)
                if attr == "shape":
                    return _ArrayOp(x, SHAPE, [], [v])
                if attr == "ndim":
                    return _ArrayOp(f"((List.length {x} : Nat) : Int)", INT, [], [v])
                if attr == "size":
                    self.helpers.add("«lilproof'prod»")
                    return _ArrayOp(f"(«lilproof'prod» {x})", INT, [], [v])
                if attr == "T":
                    return _ArrayOp(f"(List.reverse {x})", ARRAY, [], [v])
                raise self.fail(
                    fn, node, "an array's `shape`, `ndim`, `size` and `T` are supported"
                )
            case ast.BinOp(left=l, op=op, right=r) if self.array_typed(fn, node, env):
                if isinstance(op, ast.MatMult):
                    a, b = (self.expect(fn, n, env, ARRAY) for n in (l, r))
                    return checked(
                        f"(«lilproof'mmShape» {a} {b})", f"(«lilproof'mmOk» {a} {b})", [l, r]
                    )
                if not isinstance(op, (ast.Add, ast.Sub, ast.Mult, ast.Div)):
                    raise self.fail(fn, node, "arrays support `+ - * / @`")
                return self.elementwise(fn, node, l, r, env)
            case ast.Call(func=ast.Attribute(value=ast.Name(id=mod), attr=name), args=args) if (
                self.is_numpy(fn, node, mod, env)
            ):
                if node.keywords:
                    raise self.fail(fn, node, f"np.{name} takes no keyword arguments here")
                if name in ("zeros", "ones") and len(args) == 1:
                    dims = self.dims(fn, args[0], env)
                    return checked(dims, None, args)
                if name == "matmul" and len(args) == 2:
                    a, b = (self.expect(fn, n, env, ARRAY) for n in args)
                    return checked(
                        f"(«lilproof'mmShape» {a} {b})", f"(«lilproof'mmOk» {a} {b})", args
                    )
                if name in ("maximum", "minimum") and len(args) == 2:
                    return self.elementwise(fn, node, *args, env)
                raise self.fail(
                    fn,
                    node,
                    "of NumPy, `np.zeros`, `np.ones`, `np.matmul`, `np.maximum` and "
                    "`np.minimum` are supported",
                )
            case ast.Call(func=ast.Attribute(value=v, attr="reshape"), args=args, keywords=[]) if (
                args and self.array_typed(fn, v, env)
            ):
                if len(args) == 1:
                    dims = self.dims(fn, args[0], env)
                else:
                    dims = f"[{', '.join(self.expect(fn, a, env, INT) for a in args)}]"
                x = self.expect(fn, v, env, ARRAY)
                return checked(
                    f"(«lilproof'rsShape» {x} {dims})",
                    f"(«lilproof'rsOk» {x} {dims})",
                    [v, *args],
                    "«lilproof'rsShape»",
                    "«lilproof'rsOk»",
                    "«lilproof'int64»",
                    "«lilproof'prod»",
                    "«lilproof'unknowns»",
                    "«lilproof'knownProd»",
                    "«lilproof'fill»",
                )
            case ast.Call(func=ast.Name(id="len"), args=[a], keywords=[]) if (
                "len" not in env
                and "len" not in fn.assigned
                and self.resolve(fn, node, "len") is builtins.len
                and self.array_typed(fn, a, env)
            ):
                # TypeError for a 0-D array: it has no length.
                x = self.expect(fn, a, env, ARRAY)
                return _ArrayOp(f"({x}.headD 0)", INT, [f"({x} ≠ [])"], [a])
        return None

    def elementwise(
        self, fn: _Function, node: ast.expr, l: ast.expr, r: ast.expr, env: _Env
    ) -> _ArrayOp:
        """`a + b` and the like: two arrays broadcast together; an array and a small int
        literal (which converts to a float exactly) keep the array's shape."""
        shapes = []
        for n in (l, r):
            value, t = self.expr(fn, n, env)
            if t == ARRAY:
                shapes.append(value)
            elif (v := _literal_int(n)) is not None and abs(v) <= 2**24:
                shapes.append(None)
            else:
                raise self.fail(
                    fn, n, "an array combines with another array or a small int literal"
                )
        a, b = shapes
        if a is None and b is None:
            raise self.fail(fn, node, "needs an array operand")
        if a is None or b is None:
            return _ArrayOp(a or b, ARRAY, [], [l, r])
        self.helpers.update(_FITS)
        shape = f"(«lilproof'bcastShape» {a} {b})"
        checks = [f"(«lilproof'bcastOk» {a} {b} = true)", f"(«lilproof'fits» {shape} = true)"]
        return _ArrayOp(shape, ARRAY, checks, [l, r])

    def dims(self, fn: _Function, node: ast.expr, env: _Env) -> str:
        """A shape argument (`np.zeros((2, n))`, `x.reshape(s)`) as a Lean `List Int`:
        a tuple of ints, an int, or a shape."""
        if isinstance(node, ast.Tuple):
            return f"([{', '.join(self.expect(fn, e, env, INT) for e in node.elts)}] : List Int)"
        value, t = self.expr(fn, node, env)
        if t == INT:
            return f"[{value}]"
        if t == SHAPE:
            return value
        raise self.fail(fn, node, "a shape is a tuple of ints, an int, or another array's shape")

    def field_values(
        self,
        fn: _Function,
        node: ast.Call,
        rec: _Record,
        args: list[ast.expr],
        keywords: list[ast.keyword],
        env: _Env,
    ) -> dict[str, str]:
        """The Lean value each field of `Rec(...)` gets."""
        try:
            bound = inspect.signature(rec.cls).bind(*args, **{k.arg: k.value for k in keywords})
        except TypeError as e:
            raise self.fail(fn, node, f"does not match {rec.cls.__name__}'s fields: {e}") from None
        codes = {}
        for n, t in rec.fields:
            arg = bound.arguments[n]
            if t == FRAC and _pydantic_model(rec.cls) and self.expr(fn, arg, env)[1] != FRAC:
                # Strict validation rejects an int for a Fraction field.
                raise self.fail(fn, arg, f"a model's Fraction field `{n}` takes a Fraction")
            codes[n] = _as_value(self.expect(fn, arg, env, t), t)
        return codes

    def constant(self, fn: _Function, node: ast.AST, name: str) -> tuple[str, str]:
        """A module-level `NAME: Final = <int or bool literal>`, as its value.

        Python reads globals when the function runs; `Final` is the promise
        that the value seen now is the value then."""
        g = fn.obj.__globals__
        literal = _final_constants(fn.obj.__code__.co_filename).get(name, _MISSING)
        if name in fn.obj.__code__.co_freevars or literal is _MISSING:
            raise self.fail(
                fn,
                node,
                "only parameters, local variables and `Final` module constants can be used",
            )
        value = g.get(name, _MISSING)
        if type(value) is not type(literal) or value != literal:
            raise self.fail(fn, node, f"`{name}` is `Final`, but has been reassigned")
        if isinstance(value, bool):
            return ("True" if value else "False"), PROP
        return f"({value} : Int)", INT

    def resolve(self, fn: _Function, node: ast.AST, name: str) -> object:
        """What `name` refers to in `fn`, as Python would look it up when called."""
        code = fn.obj.__code__
        if name in code.co_freevars:
            cell = fn.obj.__closure__[code.co_freevars.index(name)]
            try:
                return cell.cell_contents
            except ValueError:
                if name == self.target.__name__:
                    return self.target
                raise self.fail(fn, node, f"`{name}` is not defined yet") from None
        g = fn.obj.__globals__
        if name == self.target.__name__ and g is inspect.unwrap(self.target).__globals__:
            # Once the module has run, its name may be bound to the target wrapped by
            # `@requires`: calls go through the wrapper, so translate that (with its
            # precondition). Before (or if rebound to something else), the target.
            bound = g.get(name)
            if bound is not None and inspect.unwrap(bound) is inspect.unwrap(self.target):
                return bound
            return self.target
        if name in g:
            return g[name]
        b = g.get("__builtins__", builtins)
        b = b if isinstance(b, dict) else vars(b)
        if name in b:
            return b[name]
        raise self.fail(fn, node, f"`{name}` is not defined (define helpers before use)")


_MISSING = object()


def _final_constants(filename: str) -> dict[str, int]:
    """Module-level `NAME: Final = <int or bool literal>` in a source file."""
    return _parse_finals("".join(linecache.getlines(filename)))


@functools.lru_cache(maxsize=64)
def _parse_finals(source: str) -> dict[str, int]:
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return {}
    finals: dict[str, int] = {}
    for s in tree.body:
        match s:
            case ast.AnnAssign(target=ast.Name(id=name), annotation=ann, value=value) if (
                value is not None and _is_final(ann)
            ):
                try:
                    literal = ast.literal_eval(value)
                except ValueError:
                    continue
                if isinstance(literal, int):
                    finals[name] = literal
    # A name that is also assigned elsewhere at module level, or declared
    # `global` in a function, is not constant whatever its annotation says.
    for n in ast.walk(tree):
        if isinstance(n, ast.Global):
            for name in n.names:
                finals.pop(name, None)
    for s in tree.body:
        if isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.AnnAssign)):
            continue
        for n in ast.walk(s):
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                finals.pop(n.id, None)
    return finals


def _is_final(annotation: ast.expr) -> bool:
    if isinstance(annotation, ast.Subscript):  # Final[int]
        annotation = annotation.value
    match annotation:
        case ast.Name(id="Final") | ast.Attribute(attr="Final"):
            return True
    return False


def _param_env(params: tuple[tuple[str, str], ...]) -> _Env:
    """What each parameter's Python name refers to in Lean; `bool`s are Lean `Bool`s."""
    return {p: _from_value(lean_name(p), t) for p, t in params}


def _binders(params: tuple[tuple[str, str], ...]) -> str:
    return " ".join(f"({lean_name(p)} : {_lean_type(t)})" for p, t in params)


def translate(
    func: types.FunctionType,
    theorem: types.FunctionType,
    tactic: str | None,
    lemmas: Sequence[types.FunctionType] = (),
) -> Program:
    """Build the Lean program stating that `theorem` holds for all arguments.

    Each of `lemmas` (theorems too) is proved first, in order, with the default
    proof, and every later proof may use it: a general fact a specific theorem
    follows from, or one with a stronger induction hypothesis."""
    tr = _Translator(func)
    # The theorem first, so `called_target` says whether it (not a lemma) reaches
    # `func`; lemmas are named apart from any `def` of the same function.
    names = [lean_name(f"{tr.function(lemma).name}'lemma") for lemma in lemmas]
    thm = tr.function(theorem)
    main = _theorem(tr, theorem, tactic, names, lean_name(thm.name))
    if not tr.called_target:
        raise Unsupported(f"{thm.origin}: the theorem never calls {func.__name__}")
    proved = [
        _theorem(tr, lemma, None, names[:i], name)
        for i, (lemma, name) in enumerate(zip(lemmas, names))
    ]
    program = Program(thm.name, thm.origin, list(tr.defs.values()), thm.params)
    program.lemmas = [(lemma, tr.function(lemma).params, d) for lemma, d in zip(lemmas, proved)]
    program.declarations += [*proved, main]
    return program


def _theorem(
    tr: _Translator, theorem: types.FunctionType, tactic: str | None, lemmas: list[str], name: str
) -> Declaration:
    """`theorem` as a Lean theorem `name`: it holds (and evaluating it raises
    nothing) for all arguments, proved by `tactic` or the default proof, which may
    use the `lemmas` (proved before it)."""
    thm = tr.function(theorem)
    statement = tr.translate(thm, _param_env(thm.params))
    if tr.partial(thm):
        # The theorem also claims that evaluating it raises nothing.
        with tr.mode(ok=True):
            ok = tr.translate(thm, _param_env(thm.params))
        statement = f"(({ok}) = true ∧ {statement})"
    # Every pydantic model passed in was validated: its constraints hold.
    for p, t in reversed(thm.params):
        if (valid := tr.validity(t, lean_name(p))) is not None:
            statement = f"({valid} → {statement})"

    defs = [*tr.def_names, *sorted(tr.helpers), *lemmas]
    if tactic is None:
        # Whether NumPy can make each array splits on every dimension being 0.
        grind = "grind (splits := 24)" if "«lilproof'fits»" in tr.helpers else "grind"
        tactic = f"{grind} [{', '.join(defs)}]" if defs else grind
        # Facts about whole lists often need induction on a list, facts about a
        # recursive function induction following its recursion, and facts about
        # `range(n)` induction on the int `n`.
        lists = [lean_name(p) for p, t in thm.params if isinstance(t, _ListOf)]
        ints = [lean_name(p) for p, t in thm.params if t == INT]
        # Recursion first: induction following it fits a recursive function best, and
        # every failed attempt spends the proof's shared time budget.
        tries = [tactic, *(f"(fun_induction {f} <;> {tactic})" for f in tr.recursive)]
        tries += [f"(induction {xs} <;> {tactic})" for xs in lists]
        # An array of unknown rank, split by rank (up to 4), so the header's
        # closed forms of `broadcast` and `matmul` apply to each.
        arrays = [lean_name(p) for p, t in thm.params if t == ARRAY]
        if arrays:
            split = " <;> ".join(
                f"rcases {x} with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩" for x in arrays
            )
            tries.append(f"({split} <;> {tactic})")
        if "«lilproof'range»" in tr.helpers:
            tries += [f"(induction {n} using «lilproof'int_induction» <;> {tactic})" for n in ints]
        if len(tries) > 1:
            tactic = "first | " + " | ".join(tries)
    head = f"theorem {name} :"
    if thm.params:
        head += f" ∀ {_binders(thm.params)}, {statement} := by\n"
        head += f"  intro {' '.join(lean_name(p) for p, _ in thm.params)}\n"
    else:
        head += f" {statement} := by\n"
    # Cleaned like a docstring, so a triple-quoted tactic can start on the
    # line of its opening quotes and be indented with the code around it.
    proof = textwrap.indent(inspect.cleandoc(tactic), "  ")
    return Declaration(thm.origin, f"{head}{proof}\n")
