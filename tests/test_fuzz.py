"""Differential test of the translator: random functions from the supported
subset are run in Python, and Lean's kernel must compute the same results
from their translations. One Lean file checks them all."""

import importlib.util
import random
import textwrap

from conftest import needs_lean

from lilproof import _lean
from lilproof._translate import NAMESPACE, translate

SEED = 0
FUNCTIONS = 100
MAX_DECLARATION = 6_000  # characters of Lean
INPUTS_PER_FUNCTION = 3
PARAMS = ("x", "y", "z")


class Generator:
    """Random source text for functions in the subset lilproof translates."""

    def __init__(self, rng: random.Random):
        self.rng = rng
        self.int_helpers: list[str] = []
        self.bool_helpers: list[str] = []

    def int_expr(self, names: list[str], depth: int) -> str:
        r = self.rng
        if depth == 0 or r.random() < 0.2:
            return r.choice([*names, *names, str(r.randint(0, 9)), f"-{r.randint(1, 9)}"])

        def sub() -> str:
            return self.int_expr(names, depth - 1)

        kinds = ["arith", "arith", "neg", "pow", "div", "abs", "minmax", "ifexp"]
        if self.int_helpers:
            kinds.append("call")
        match r.choice(kinds):
            case "arith":
                return f"({sub()} {r.choice('+-*')} {sub()})"
            case "neg":
                return f"(-{sub()})"
            case "pow":
                return f"({sub()} ** {r.randint(0, 3)})"
            case "div":
                return f"({sub()} {r.choice(['//', '%'])} {r.randint(1, 7)})"
            case "abs":
                return f"abs({sub()})"
            case "minmax":
                args = ", ".join(sub() for _ in range(r.randint(2, 3)))
                return f"{r.choice(['min', 'max'])}({args})"
            case "ifexp":
                return f"({sub()} if {self.bool_expr(names, depth - 1)} else {sub()})"
            case "call":
                args = ", ".join(sub() for _ in PARAMS)
                return f"{r.choice(self.int_helpers)}({args})"
        raise AssertionError

    def bool_expr(self, names: list[str], depth: int) -> str:
        r = self.rng
        if depth == 0 or r.random() < 0.3:
            if r.random() < 0.1:
                return r.choice(["True", "False"])
            ops = ["<", "<=", ">", ">=", "==", "!="]
            terms = [self.int_expr(names, max(depth - 1, 0)) for _ in range(r.randint(2, 3))]
            out = terms[0]
            for t in terms[1:]:  # two or three terms: a chained comparison
                out += f" {r.choice(ops)} {t}"
            return f"({out})"

        def sub() -> str:
            return self.bool_expr(names, depth - 1)

        kinds = ["andor", "not", "implies", "ifexp"]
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
                args = ", ".join(self.int_expr(names, depth - 1) for _ in PARAMS)
                return f"{r.choice(self.bool_helpers)}({args})"
        raise AssertionError

    def expr(self, returns: str, names: list[str], depth: int) -> str:
        if returns == "int":
            return self.int_expr(names, depth)
        return self.bool_expr(names, depth)

    def block(self, returns: str, names: list[str], level: int = 0) -> list[str]:
        """Statements ending in `return`. Only the top level binds new names,
        so every name is assigned on every path that reads it."""
        r = self.rng
        names = list(names)
        lines = []
        for _ in range(r.randint(0, 3)):
            match r.choice(["assign", "augassign", "annassign", "if"]):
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
        lines.append(f"return {self.expr(returns, names, 2)}")
        return lines

    def branch(self, returns: str, names: list[str], level: int) -> list[str]:
        if level < 1 and self.rng.random() < 0.5:
            return self.block(returns, names, level + 1)
        name = self.rng.choice(names)
        return [f"{name} = {self.int_expr(names, 2)}"]  # falls through

    def function(self, name: str, returns: str) -> str:
        body = self.block(returns, list(PARAMS))
        params = ", ".join(f"{p}: int" for p in PARAMS)
        return f"def {name}({params}) -> {returns}:\n" + textwrap.indent("\n".join(body), "    ")


def _module(tmp_path, rng: random.Random):
    gen = Generator(rng)
    functions = []
    for i in range(FUNCTIONS):
        returns = "int" if rng.random() < 0.7 else "bool"
        name = f"f{i}"
        functions.append(gen.function(name, returns))
        (gen.int_helpers if returns == "int" else gen.bool_helpers).append(name)
    source = "from lilproof import implies\n\n\n" + "\n\n\n".join(functions) + "\n"
    path = tmp_path / "fuzzed.py"
    path.write_text(source)
    spec = importlib.util.spec_from_file_location("fuzzed", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module, [f"f{i}" for i in range(FUNCTIONS)], path


def _value(v: object) -> str:
    return f"({v})" if isinstance(v, int) and v < 0 else str(v)


@needs_lean
def test_lean_computes_what_python_computes(tmp_path):
    rng = random.Random(SEED)
    module, names, path = _module(tmp_path, rng)

    # One theorem per function: its Python results on a few inputs.
    theorems = []
    for name in names:
        f = getattr(module, name)
        facts = []
        for _ in range(INPUTS_PER_FUNCTION):
            args = [
                rng.choice([rng.randint(-12, 12), rng.randint(-(10**6), 10**6)]) for _ in PARAMS
            ]
            result = f(*args)
            call = f"{name}({', '.join(map(str, args))})"
            if isinstance(result, bool):
                facts.append(call if result else f"not {call}")
            else:
                facts.append(f"{call} == {_value(result)}")
        theorems.append(f"def t_{name}() -> bool:\n    return " + " and ".join(facts))
    with path.open("a") as out:
        out.write("\n\n" + "\n\n\n".join(theorems) + "\n")
    spec = importlib.util.spec_from_file_location("fuzzed", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)

    # Merge every program into one file; helpers shared between them appear once.
    # Inlining can make a term huge, and Lean slow to elaborate it; skip those.
    seen: set[str] = set()
    # `decide` needs a `Decidable` instance as large as the statement.
    lines = ["set_option synthInstance.maxSize 4096", f"namespace {NAMESPACE}", ""]
    owners: list[tuple[int, str]] = []  # (first Lean line, Python function)
    checked = 0
    for name in names:
        program = translate(getattr(module, name), getattr(module, f"t_{name}"), "decide +kernel")
        if any(len(d.text) > MAX_DECLARATION for d in program.declarations):
            continue
        checked += 1
        for decl in program.declarations:
            if decl.text in seen:
                continue
            seen.add(decl.text)
            owners.append((len(lines) + 1, decl.origin.name))
            lines += decl.text.splitlines() + [""]
    lines.append(f"end {NAMESPACE}")
    assert checked >= FUNCTIONS * 3 // 4, f"only {checked} of {FUNCTIONS} small enough to check"
    result = _lean.run("\n".join(lines) + "\n")

    def owner(line: int) -> str:
        return max((o for o in owners if o[0] <= line), default=(0, "?"))[1]

    failures = [f"{owner(m.line)}: {m.text}" for m in result.errors]
    assert not failures and result.returncode == 0, (
        f"Lean disagrees with Python (seed {SEED}, source {path}):\n" + "\n\n".join(failures[:5])
    )
