"""Differential test of the translator: random functions from the supported
subset are run in Python, and Lean's kernel must compute the same results
from their translations. One Lean file checks them all."""

import importlib.util
import inspect
import os
import random
import sys
import textwrap
from collections.abc import Iterator
from contextlib import contextmanager
from fractions import Fraction

from conftest import needs_lean

from lilproof import _lean
from lilproof._translate import _HEADER_BODY, NAMESPACE, translate

SEED = int(os.environ.get("LILPROOF_FUZZ_SEED", "0"))  # CI runs 0; try others locally
FUNCTIONS = 100
INPUTS_PER_FUNCTION = 3
PARAMS = ("x", "y", "z")  # ints
FLAG = "flag"  # a bool parameter
ITEMS = "items"  # a list[int] parameter
MAYBE = "maybe"  # an int | None parameter
ROW = "row"  # a Row (frozen dataclass) parameter
ROWS = "rows"  # a list[Row] parameter
FRAC = "q"  # a Fraction parameter
STR = "s"  # a str parameter
MAX_GROWTH = 20  # characters of Lean per character of Python (ok defs repeat values)


class Generator:
    """Random source text for functions in the subset lilproof translates."""

    def __init__(self, rng: random.Random):
        self.rng = rng
        self.int_helpers: list[str] = []
        self.bool_helpers: list[str] = []
        self.list_helpers: list[str] = []
        self.row_names: list[str] = []  # rows bound by an enclosing comprehension or loop
        self.recursing: str | None = None  # the function being generated, when it may recurse
        self.recursive_calls = 0

    def int_expr(self, names: list[str], depth: int) -> str:
        r = self.rng
        if depth == 0 or r.random() < 0.2:
            return r.choice(
                [*names, *names, str(r.randint(0, 9)), f"-{r.randint(1, 9)}", "K", "NEG"]
            )

        def sub() -> str:
            return self.int_expr(names, depth - 1)

        kinds = ["arith", "arith", "neg", "pow", "div", "abs", "minmax", "ifexp"]
        kinds += ["len", "sum", "index", "aggregate", "optional", "field", "tuple", "fraction"]
        kinds.append("method")
        kinds.append("model")
        kinds.append("array")
        kinds.append("str")
        if self.int_helpers:
            kinds.append("call")
        if self.recursing and self.recursive_calls < 2:  # each call may make two more
            kinds += ["recurse", "recurse"]
        match r.choice(kinds):
            case "arith":
                return f"({sub()} {r.choice('+-*')} {sub()})"
            case "neg":
                return f"(-{sub()})"
            case "pow":
                return f"({sub()} ** {r.randint(0, 3)})"
            case "div":
                # A literal, possibly negative, or any expression, which may be 0.
                divisor = r.choice([str(r.randint(1, 7)), f"(-{r.randint(1, 7)})", sub()])
                return f"({sub()} {r.choice(['//', '%'])} {divisor})"
            case "abs":
                return f"abs({sub()})"
            case "minmax":
                args = ", ".join(sub() for _ in range(r.randint(2, 3)))
                return f"{r.choice(['min', 'max'])}({args})"
            case "ifexp":
                return f"({sub()} if {self.bool_expr(names, depth - 1)} else {sub()})"
            case "call":
                return f"{r.choice(self.int_helpers)}({self.call_args(names, depth - 1)})"
            case "recurse":  # after the guard on an empty `items`, so `items[1:]` is shorter
                self.recursive_calls += 1
                return f"{self.recursing}({self.call_args(names, depth - 1, f'{ITEMS}[1:]')})"
            case "len":
                return f"len({self.list_expr(names, depth - 1)})"
            case "sum":
                if r.random() < 0.5:
                    return f"sum({self.iterable(names, depth - 1)})"
                return f"sum({self.comprehension(names, depth - 1, 'int')})"
            case "index":  # IndexError when out of range
                return f"{self.list_expr(names, depth - 1)}[{sub()}]"
            case "aggregate":  # ValueError when empty
                source = r.choice(
                    [self.list_expr(names, depth - 1), self.comprehension(names, depth - 1, "int")]
                )
                return f"{r.choice(['min', 'max'])}({source})"
            case "optional":  # TypeError when None, unless the default steps in
                # `+ 0` makes it an int, as Python would (or raise).
                if r.random() < 0.5:
                    return f"({MAYBE} + 0)"
                return f"(({MAYBE} if {MAYBE} is not None else {sub()}) + 0)"
            case "field":
                row = self.row_expr(names, depth - 1)
                return f"{row}.a" if r.random() < 0.6 else f"({row}.b + 0)"
            case "array":  # ValueError for a negative dimension or mismatched shapes
                return self.array_expr(names, depth - 1)
            case "model":  # pydantic's ValidationError unless -3 <= v <= 5 and tag is "a" or "é"
                tag = self.str_expr(names, depth - 1)
                score = f"Score(tag={tag}, v={sub()})"
                return f"{score}.v" if r.random() < 0.6 else f"len({score}.tag)"
            case "tuple":
                if r.random() < 0.5:
                    return f"({sub()}, {sub()})[{r.randint(-2, 1)}]"
                return (
                    f"({sub()}, {self.optional(names, depth - 1)}, {self.bool_expr(names, 0)})[0]"
                )
            case "str":
                return f"len({self.str_expr(names, depth - 1)})"
            case "method":  # `index` raises ValueError when absent
                method = r.choice(["index", "count"])
                return f"{self.list_expr(names, depth - 1)}.{method}({sub()})"
            case "fraction":
                q = self.frac_expr(names, depth - 1)
                match r.choice(["floordiv", "numerator", "denominator"]):
                    case "floordiv":  # ZeroDivisionError for a zero divisor
                        return f"({q} // {self.frac_or_int(names, depth - 1)})"
                    case "numerator":
                        return f"{q}.numerator"
                return f"{q}.denominator"
        raise AssertionError

    def list_expr(self, names: list[str], depth: int) -> str:
        r = self.rng
        if depth <= 0 or r.random() < 0.3:
            if r.random() < 0.6:
                return ITEMS
            n = r.randint(0, 3)
            return "[" + ", ".join(self.int_expr(names, 0) for _ in range(n)) + "]"
        kinds = ["concat", "slice", "comprehension", "fields"]
        if self.list_helpers:
            kinds.append("call")
        match r.choice(kinds):
            case "concat":
                return f"({self.list_expr(names, depth - 1)} + {self.list_expr(names, depth - 1)})"
            case "slice":
                lo, hi = (r.choice(["", self.int_expr(names, 1)]) for _ in range(2))
                return f"{self.list_expr(names, depth - 1)}[{lo}:{hi}]"
            case "comprehension":
                return "[" + self.comprehension(names, depth - 1, "int") + "]"
            case "fields":
                rows = self.rows_expr(names, depth - 1)
                with self.row_in_scope():
                    elt = self.int_expr(names, depth - 1)
                return f"[{elt} for w in {rows}]"
            case "call":
                return f"{r.choice(self.list_helpers)}({self.call_args(names, depth - 1)})"
        raise AssertionError

    def iterable(self, names: list[str], depth: int) -> str:
        r = self.rng
        if r.random() < 0.3:
            # Small bounds: Python and Lean both materialize the range.
            bounds = [
                r.choice([str(r.randint(-3, 6)), f"({self.int_expr(names, 1)} % 7)"])
                for _ in range(r.randint(1, 2))
            ]
            return f"range({', '.join(bounds)})"
        return self.list_expr(names, depth)

    def comprehension(self, names: list[str], depth: int, element: str) -> str:
        """`<element> for v in <iterable> [if <cond>]`, without brackets."""
        inner = [*names, "v"]
        elt = self.int_expr(inner, depth) if element == "int" else self.bool_expr(inner, depth)
        out = f"{elt} for v in {self.iterable(names, depth)}"
        if self.rng.random() < 0.5:
            out += f" if {self.bool_expr(inner, max(depth - 1, 0))}"
        return out

    def array_expr(self, names: list[str], depth: int) -> str:
        """An int read off NumPy arrays built from small, possibly negative, dimensions."""
        r = self.rng

        def dim() -> str:
            return f"({self.int_expr(names, depth)} % 4 - 1)"  # -1 to 2

        a = f"np.zeros(({dim()}, {dim()}))"
        match r.choice(["matmul", "vector", "broadcast", "reshape", "T", "len", "size"]):
            case "matmul":
                return f"({a} @ np.zeros(({dim()}, {dim()}))).shape[{r.choice([0, 1, -1])}]"
            case "vector":
                return f"(np.ones({dim()}) @ {a}).shape[0]"
            case "broadcast":
                return f"np.maximum({a}, np.zeros(({dim()}, 1, {dim()}))).shape[1]"
            case "reshape":
                return f"{a}.reshape({dim()}, {r.choice(['-1', dim()])}).shape[1]"
            case "T":
                return f"({a}.T + 1).shape[0]"
            case "len":
                return f"len(np.zeros({r.choice([dim(), '()'])}))"
        return f"{a}.size + {a}.ndim"

    def bool_expr(self, names: list[str], depth: int) -> str:
        r = self.rng
        if depth == 0 or r.random() < 0.3:
            if r.random() < 0.15:
                return r.choice(["True", "False", FLAG, FLAG, "ON"])
            ops = ["<", "<=", ">", ">=", "==", "!="]
            terms = [self.int_expr(names, max(depth - 1, 0)) for _ in range(r.randint(2, 3))]
            out = terms[0]
            for t in terms[1:]:  # two or three terms: a chained comparison
                out += f" {r.choice(ops)} {t}"
            return f"({out})"

        def sub() -> str:
            return self.bool_expr(names, depth - 1)

        kinds = ["andor", "not", "implies", "ifexp", "in", "anyall", "list_eq", "none", "row"]
        kinds.append("tuple")
        kinds.append("fraction")
        kinds += ["str", "str"]
        if self.bool_helpers:
            kinds.append("call")
        match r.choice(kinds):
            case "andor":
                op = r.choice([" and ", " or "])
                return "(" + op.join(sub() for _ in range(r.randint(2, 3))) + ")"
            case "not":
                return f"(not {sub()})"
            case "implies":
                return f"implies({sub()}, {sub()})"
            case "ifexp":
                return f"({sub()} if {sub()} else {sub()})"
            case "call":
                return f"{r.choice(self.bool_helpers)}({self.call_args(names, depth - 1)})"
            case "in":
                op = r.choice(["in", "not in"])
                return f"({self.int_expr(names, depth - 1)} {op} {self.iterable(names, depth - 1)})"
            case "anyall":
                comprehension = self.comprehension(names, depth - 1, "bool")
                return f"{r.choice(['any', 'all'])}({comprehension})"
            case "list_eq":
                op = r.choice(["==", "!="])
                return (
                    f"({self.list_expr(names, depth - 1)} {op} {self.list_expr(names, depth - 1)})"
                )
            case "none":
                return r.choice(
                    [
                        f"({MAYBE} is None)",
                        f"({MAYBE} is not None)",
                        f"({MAYBE} {r.choice(['==', '!='])} {self.int_expr(names, depth - 1)})",
                    ]
                )
            case "str":
                a, b = self.str_expr(names, depth - 1), self.str_expr(names, depth - 1)
                match r.choice(["compare", "in", "affix", "affix"]):
                    case "compare":
                        return f"({a} {r.choice(['<', '<=', '>', '>=', '==', '!='])} {b})"
                    case "in":
                        return f"({a} {r.choice(['in', 'not in'])} {b})"
                return f"{a}.{r.choice(['startswith', 'endswith'])}({b})"
            case "fraction":
                ops = ["<", "<=", ">", ">=", "==", "!="]
                rhs = self.frac_or_int(names, depth - 1)
                return f"({self.frac_expr(names, depth - 1)} {r.choice(ops)} {rhs})"
            case "tuple":
                if r.random() < 0.5:
                    terms = ", ".join(self.int_expr(names, depth - 1) for _ in range(3))
                    return f"({self.int_expr(names, depth - 1)} {r.choice(['in', 'not in'])} ({terms}))"
                op = r.choice(["==", "!="])
                pairs = [
                    f"({self.int_expr(names, depth - 1)}, {self.optional(names, depth - 1)})"
                    for _ in range(2)
                ]
                return f"({pairs[0]} {op} {pairs[1]})"
            case "row":
                if r.random() < 0.4:
                    return f"{self.row_expr(names, depth - 1)}.ok"
                if r.random() < 0.3:
                    rows = self.rows_expr(names, depth - 1)
                    return (
                        f"({self.row_expr(names, depth - 1)} {r.choice(['in', 'not in'])} {rows})"
                    )
                if r.random() < 0.3:
                    rows = self.rows_expr(names, depth - 1)
                    with self.row_in_scope():
                        test = self.bool_expr(names, depth - 1)
                    return f"{r.choice(['any', 'all'])}({test} for w in {rows})"
                op = r.choice(["==", "!="])
                if r.random() < 0.3:
                    return f"({self.rows_expr(names, depth - 1)} {op} {self.rows_expr(names, depth - 1)})"
                return f"({self.row_expr(names, depth - 1)} {op} {self.row_expr(names, depth - 1)})"
        raise AssertionError

    def call_args(self, names: list[str], depth: int, items: str | None = None) -> str:
        ints = [self.int_expr(names, depth) for _ in PARAMS]
        optional = self.optional(names, depth)
        return ", ".join(
            [
                *ints,
                self.bool_expr(names, depth),
                items or self.list_expr(names, depth),
                optional,
                self.row_expr(names, depth),
                self.rows_expr(names, depth),
                self.frac_expr(names, depth),
                self.str_expr(names, depth),
            ]
        )

    def optional(self, names: list[str], depth: int) -> str:
        return self.rng.choice([MAYBE, "None", self.int_expr(names, depth)])

    def str_expr(self, names: list[str], depth: int) -> str:
        r = self.rng
        if depth <= 0 or r.random() < 0.35:
            return r.choice([STR, STR, '""', '"a"', '"ab"', '"é"', '"b a"'])
        match r.choice(["concat", "slice", "index", "ifexp", "strip", "join"]):
            case "strip":
                method = r.choice(["strip", "lstrip", "rstrip"])
                chars = r.choice(['" a"', '"é"', STR])
                return f"{self.str_expr(names, depth - 1)}.{method}({chars})"
            case "join":  # `split` raises ValueError for an empty separator
                parts = f"{self.str_expr(names, depth - 1)}.split({self.str_expr(names, 0)})"
                return f"{self.str_expr(names, 0)}.join({parts})"
            case "concat":
                return f"({self.str_expr(names, depth - 1)} + {self.str_expr(names, depth - 1)})"
            case "slice":
                lo, hi = (r.choice(["", self.int_expr(names, 1)]) for _ in range(2))
                return f"{self.str_expr(names, depth - 1)}[{lo}:{hi}]"
            case "index":  # IndexError when out of range
                return f"{self.str_expr(names, depth - 1)}[{self.int_expr(names, 1)}]"
        a, b = self.str_expr(names, depth - 1), self.str_expr(names, depth - 1)
        return f"({a} if {self.bool_expr(names, depth - 1)} else {b})"

    def frac_or_int(self, names: list[str], depth: int) -> str:
        if self.rng.random() < 0.6:
            return self.frac_expr(names, depth)
        return self.int_expr(names, depth)

    def frac_expr(self, names: list[str], depth: int) -> str:
        r = self.rng
        if depth <= 0 or r.random() < 0.3:
            match r.choice(["param", "param", "one", "two"]):
                case "param":
                    return FRAC
                case "one":
                    return f"Fraction({self.int_expr(names, 0)})"
            # ZeroDivisionError for a zero denominator.
            return f"Fraction({self.int_expr(names, 0)}, {self.int_expr(names, 0)})"

        def sub() -> str:
            return self.frac_expr(names, depth - 1)

        match r.choice(["arith", "arith", "div", "mod", "neg", "abs", "pow", "ifexp", "minmax"]):
            case "arith":  # an int on either side makes no difference to the type
                a, b = r.sample([sub(), self.frac_or_int(names, depth - 1)], 2)
                return f"({a} {r.choice('+-*')} {b})"
            case "div":
                return f"({sub()} / {self.frac_or_int(names, depth - 1)})"
            case "mod":
                return f"({sub()} % {self.frac_or_int(names, depth - 1)})"
            case "neg":
                return f"(-{sub()})"
            case "abs":
                return f"abs({sub()})"
            case "pow":
                return f"({sub()} ** {r.randint(0, 2)})"
            case "ifexp":
                return f"({sub()} if {self.bool_expr(names, depth - 1)} else {sub()})"
        return f"{r.choice(['min', 'max'])}({sub()}, {sub()})"

    @contextmanager
    def row_in_scope(self) -> Iterator[None]:
        """The row `w`, bound by a comprehension or loop, may be used."""
        self.row_names.append("w")
        try:
            yield
        finally:
            self.row_names.pop()

    def row_expr(self, names: list[str], depth: int) -> str:
        r = self.rng
        if depth == 0 or r.random() < 0.4:
            return r.choice([ROW, *self.row_names])
        fields = {
            "a": self.int_expr(names, depth - 1),
            "b": self.optional(names, depth - 1),
            "ok": self.bool_expr(names, depth - 1),
        }
        match r.choice(["positional", "keywords", "ifexp", "index"]):
            case "positional":
                return f"Row({', '.join(fields.values())})"
            case "keywords":
                order = r.sample(list(fields), len(fields))
                return f"Row({', '.join(f'{k}={fields[k]}' for k in order)})"
            case "index":  # IndexError when out of range
                return f"{self.rows_expr(names, depth - 1)}[{fields['a']}]"
        sub = self.row_expr(names, depth - 1)
        return f"({sub} if {fields['ok']} else {self.row_expr(names, depth - 1)})"

    def rows_expr(self, names: list[str], depth: int) -> str:
        r = self.rng
        if depth <= 0 or r.random() < 0.4:
            if r.random() < 0.7:
                return ROWS
            return "[" + ", ".join(self.row_expr(names, 0) for _ in range(r.randint(1, 2))) + "]"
        match r.choice(["concat", "slice", "filter"]):
            case "concat":
                return f"({self.rows_expr(names, depth - 1)} + {self.rows_expr(names, depth - 1)})"
            case "slice":
                lo, hi = (r.choice(["", self.int_expr(names, 1)]) for _ in range(2))
                return f"{self.rows_expr(names, depth - 1)}[{lo}:{hi}]"
        with self.row_in_scope():
            test = self.bool_expr(names, depth - 1)
        return f"[w for w in {self.rows_expr(names, depth - 1)} if {test}]"

    def expr(self, returns: str, names: list[str], depth: int) -> str:
        if returns == "int":
            return self.int_expr(names, depth)
        if returns == "list[int]":
            return self.list_expr(names, depth)
        return self.bool_expr(names, depth)

    def block(self, returns: str, names: list[str], level: int = 0) -> list[str]:
        """Statements ending in `return`. Only the top level binds new names,
        so every name is assigned on every path that reads it."""
        r = self.rng
        names = list(names)
        lines = []
        for _ in range(r.randint(0, 3)):
            match r.choice(["assign", "augassign", "annassign", "if", "for"]):
                case "assign":
                    name = r.choice(["a", "b", *names]) if level == 0 else r.choice(names)
                    lines.append(f"{name} = {self.int_expr(names, 2)}")
                    names = sorted({*names, name})
                case "augassign":
                    op = r.choice(["+=", "-=", "*="])
                    lines.append(f"{r.choice(names)} {op} {self.int_expr(names, 1)}")
                case "annassign" if level == 0:
                    lines.append(f"c: int = {self.int_expr(names, 2)}")
                    names = sorted({*names, "c"})
                case "if":
                    lines.append(f"if {self.bool_expr(names, 2)}:")
                    lines += ["    " + s for s in self.branch(returns, names, level)]
                    if r.random() < 0.3:
                        lines.append(f"elif {self.bool_expr(names, 1)}:")
                        lines += ["    " + s for s in self.branch(returns, names, level)]
                    if r.random() < 0.5:
                        lines.append("else:")
                        lines += ["    " + s for s in self.branch(returns, names, level)]
                case "for":
                    # Locals the body changes are carried through a fold.
                    if r.random() < 0.3:
                        lines.append(f"for w in {self.rows_expr(names, 1)}:")
                        with self.row_in_scope():
                            body = self.assignments(names, names)
                    else:
                        lines.append(f"for v in {self.iterable(names, 1)}:")
                        body = self.assignments([*names, "v"], names)
                    # An invariant: proved when the function is. Not in a recursive
                    # one: a proof mentioning the recursive call trips termination (#42).
                    if r.random() < 0.25 and not self.recursing:
                        n = r.choice(names)
                        body.append(f"assert {n} * {n} >= 0")
                    lines += ["    " + s for s in body]
        lines.append(f"return {self.expr(returns, names, 2)}")
        return lines

    def assignments(self, readable: list[str], writable: list[str]) -> list[str]:
        """One to three assignments; later ones may read what earlier ones wrote."""
        r = self.rng
        out = []
        for _ in range(r.randint(1, 3)):
            name = r.choice(writable)
            if len(writable) > 1 and r.random() < 0.2:
                # Both sides are evaluated before either name is bound: a swap.
                a, b = r.sample(writable, 2)
                values = r.choice([f"{b}, {a}", f"({self.int_expr(readable, 1)}, {a})"])
                out.append(f"{a}, {b} = {values}")
            elif r.random() < 0.5:
                out.append(f"{name} = {self.int_expr(readable, 2)}")
            else:
                out.append(f"{name} {r.choice(['+=', '-=', '*='])} {self.int_expr(readable, 1)}")
        return out

    def branch(self, returns: str, names: list[str], level: int) -> list[str]:
        r = self.rng
        fall_through = self.assignments(names, names)
        match r.choice(["returns", "assigns", "both"]) if level < 2 else "assigns":
            case "returns":
                return self.block(returns, names, level + 1)
            case "both":  # returns on one path, continues on the other
                inner = [f"if {self.bool_expr(names, 1)}:"]
                inner += ["    " + s for s in self.branch(returns, names, level + 1)]
                return [*inner, f"    return {self.expr(returns, names, 1)}", *fall_through]
        return fall_through

    def function(self, name: str, returns: str) -> str:
        body = []
        if returns == "int" and self.rng.random() < 0.3:
            # Recursion on a shrinking list: Lean must prove it terminates.
            body = [f"if len({ITEMS}) == 0:", f"    return {self.int_expr(list(PARAMS), 2)}"]
            self.recursing, self.recursive_calls = name, 0
        body += self.block(returns, list(PARAMS))
        self.recursing = None
        params = ", ".join(
            [
                *(f"{p}: int" for p in PARAMS),
                f"{FLAG}: bool",
                f"{ITEMS}: list[int]",
                f"{MAYBE}: int | None",
                f"{ROW}: Row",
                f"{ROWS}: list[Row]",
                f"{FRAC}: Fraction",
                f"{STR}: str",
            ]
        )
        return f"def {name}({params}) -> {returns}:\n" + textwrap.indent("\n".join(body), "    ")


def _module(tmp_path, rng: random.Random):
    gen = Generator(rng)
    functions = []
    for i in range(FUNCTIONS):
        returns = rng.choices(["int", "bool", "list[int]"], weights=[6, 3, 2])[0]
        name = f"f{i}"
        functions.append(gen.function(name, returns))
        helpers = {"int": gen.int_helpers, "bool": gen.bool_helpers, "list[int]": gen.list_helpers}
        helpers[returns].append(name)
    source = (
        "from dataclasses import dataclass\nfrom fractions import Fraction\n"
        "from typing import Final, Literal\n\n"
        "import numpy as np\nfrom pydantic import BaseModel, ConfigDict, Field\n\n"
        "from lilproof import implies, theorem\n\n"
        "K: Final = 7\nNEG: Final[int] = -3\nON: Final = True\n\n\n"
        "@dataclass(frozen=True)\nclass Row:\n    a: int\n    b: int | None\n    ok: bool\n\n\n"
        "class Score(BaseModel):\n    model_config = ConfigDict(frozen=True, strict=True)\n"
        '    v: int = Field(ge=-3, le=5)\n    tag: Literal["a", "é"]\n\n\n'
        + "\n\n\n".join(functions)
        + "\n"
    )
    path = tmp_path / "fuzzed.py"
    path.write_text(source)
    return _load(path), [f"f{i}" for i in range(FUNCTIONS)], path


def _evaluate(recursive: list[str]) -> str:
    """A tactic deciding a closed statement. The kernel cannot unfold a def by
    well-founded recursion, so with those Lean's compiled code evaluates it (this
    checks what the translation computes, not a proof)."""
    return "native_decide" if recursive else "decide +kernel"


def _load(path):
    """Import `path` as module `fuzzed`, registered so `inspect` finds `Row`'s source."""
    spec = importlib.util.spec_from_file_location("fuzzed", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules["fuzzed"] = module
    spec.loader.exec_module(module)
    return module


def _value(v: object) -> str:
    return f"({v})" if isinstance(v, int) and v < 0 else str(v)


def _lean_value(v: object) -> str:
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, str):
        chars = ", ".join(f"(Char.ofNat {ord(c)})" for c in v)
        return f"([{chars}] : List Char)"
    if isinstance(v, list):
        return f"([{', '.join(map(_lean_value, v))}] : List Int)"
    if v is None:
        return "(none : Option Int)"
    if isinstance(v, int):
        return f"({v} : Int)"
    if isinstance(v, Fraction):
        return f"(({v.numerator} : Rat) / ({v.denominator} : Rat))"
    b = _lean_value(v.b) if v.b is None else f"(some {_lean_value(v.b)})"
    return f"(«Row».mk {_lean_value(v.a)} {b} {_lean_value(v.ok)})"


def _lean_args(args: list[object]) -> list[str]:
    """Lean arguments for (x, y, z, flag, items, maybe, row, rows, q, s); `maybe`'s int is `some`."""
    out = list(map(_lean_value, args))
    if args[5] is not None:
        out[5] = f"(some {out[5]})"
    out[7] = f"([{', '.join(map(_lean_value, args[7]))}] : List «Row»)"
    return out


def _row(module, rng: random.Random) -> object:
    return module.Row(
        rng.randint(-3, 3), rng.choice([None, rng.randint(-3, 3)]), rng.random() < 0.5
    )


@needs_lean
def test_lean_computes_what_python_computes(tmp_path):
    rng = random.Random(SEED)
    module, names, path = _module(tmp_path, rng)

    # One theorem per function: its Python results on a few inputs. Inputs on
    # which Python raises become Lean checks that `«f'ok»` is false there.
    theorems, raising = {}, []
    for name in names:
        f = getattr(module, name)
        facts = []
        for _ in range(INPUTS_PER_FUNCTION * 3):
            if len(facts) == INPUTS_PER_FUNCTION:
                break
            args: list[object] = [
                rng.choice([rng.randint(-2, 2), rng.randint(-12, 12), rng.randint(-(10**6), 10**6)])
                for _ in PARAMS
            ]
            args.append(rng.choice([True, False]))
            args.append([rng.randint(-5, 5) for _ in range(rng.choice([0, 1, 2, 3, 5]))])
            args.append(rng.choice([None, rng.randint(-3, 3)]))
            args.append(_row(module, rng))
            args.append([_row(module, rng) for _ in range(rng.choice([0, 1, 2, 3]))])
            args.append(Fraction(rng.randint(-7, 7), rng.choice([1, 1, 2, 3, 4])))
            args.append("".join(rng.choice("abé ") for _ in range(rng.choice([0, 1, 2, 4]))))
            try:
                result = f(*args)
            except (ZeroDivisionError, IndexError, ValueError, TypeError):
                ok_call = " ".join([f"«{name}'ok»", *_lean_args(args)])
                raising.append((name, ok_call))
                continue
            call = f"{name}({', '.join(map(repr, args))})"
            if isinstance(result, bool):
                facts.append(call if result else f"not {call}")
            else:
                try:
                    facts.append(f"{call} == {_value(result)}")
                except ValueError:
                    continue  # an int past Python's str() digit limit (from `**`)
        if facts:
            theorems[name] = f"@theorem\ndef t_{name}() -> bool:\n    return " + " and ".join(facts)
    with path.open("a") as out:
        out.write("\n\n" + "\n\n\n".join(theorems.values()) + "\n")
    module = _load(path)

    # Merge every program into one file; helpers shared between them appear once.
    seen: set[str] = set()
    lines = [*_HEADER_BODY.splitlines(), ""]
    owners: list[tuple[int, str]] = []  # (first Lean line, Python function)
    recursive: dict[str, list[str]] = {}  # each program's recursive defs
    for name in theorems:
        fn, thm = getattr(module, name), getattr(module, f"t_{name}")
        program = translate(fn, thm, "decide +kernel")
        recursive[name] = [
            d.text.split()[1] for d in program.declarations if "\ndecreasing_by" in d.text
        ]
        if recursive[name]:
            program = translate(fn, thm, _evaluate(recursive[name]))
        for decl in program.declarations:
            # #14: each local is bound once and assign-only `if`s are merged,
            # so a declaration stays within a constant factor of its source.
            source = inspect.getsource(getattr(module, decl.origin.name))
            assert len(decl.text) <= MAX_GROWTH * len(source), decl.origin
            if decl.text in seen:
                continue
            seen.add(decl.text)
            owners.append((len(lines) + 1, decl.origin.name))
            lines += decl.text.splitlines() + [""]
    for name, ok_call in raising:
        if name in theorems:  # so `«f'ok»` has been defined
            owners.append((len(lines) + 1, f"{name} (raises)"))
            lines += [f"example : ({ok_call}) = false := by {_evaluate(recursive[name])}", ""]
    lines.append(f"end {NAMESPACE}")
    result = _lean.run("\n".join(lines) + "\n")

    def owner(line: int) -> str:
        return max((o for o in owners if o[0] <= line), default=(0, "?"))[1]

    failures = [f"{owner(m.line)}: {m.text}" for m in result.errors]
    assert not failures and result.returncode == 0, (
        f"Lean disagrees with Python (seed {SEED}, source {path}):\n" + "\n\n".join(failures[:5])
    )
