# lilproof

[![lil pump tweet](https://raw.githubusercontent.com/hyperprior/lilproof/033d168caff230486e6080e44e6449d473627f46e76e57e424f68470ff409412/lil-pump-tweet.png)](https://x.com/lilpump/status/2130227886078689765)

**Prove properties of Python functions in Lean 4, with a decorator.** The theorem is plain
Python; `lilproof check` translates it and the function into Lean, and Lean's kernel checks
the proof, at build time. At runtime `@prove` only registers the claim: importing the module
does no proof work.

```python
from lilproof import implies, prove, theorem

@theorem
def clamp_bounds(lo: int, hi: int, x: int) -> bool:
    return implies(lo <= hi, lo <= clamp(lo, hi, x) <= hi)

@prove(clamp_bounds)
def clamp(lo: int, hi: int, x: int) -> int:
    return max(lo, min(hi, x))
```

`@theorem` marks `clamp_bounds` as a claim, true for every argument: a plain function with
annotated parameters returning `bool`, and the only kind `@prove` accepts. `@prove` returns
`clamp` unchanged. `lilproof check` (over files or directories, `.` by default) imports each
module that uses `@prove` and has Lean prove that `clamp_bounds` returns `True` for
**every** `lo`, `hi` and `x`, not just the ones a test tries. It checks this Lean:

```lean
def «clamp» («lo» «hi» «x» : Int) : Int :=
  (Max.max «lo» (Min.min «hi» «x»))

theorem «clamp_bounds» : ∀ («lo» «hi» «x» : Int), ((«lo» ≤ «hi») → («lo» ≤ («clamp» «lo» «hi» «x») ∧ («clamp» «lo» «hi» «x») ≤ «hi»)) := by
  intro «lo» «hi» «x»
  grind [«clamp»]
```

## A false theorem fails the check

Drop the precondition and the theorem is false when `lo > hi`. lilproof runs the theorem in
Python on sample inputs to tell a false theorem from a proof Lean could not find, and
`lilproof check` exits 1:

```text
example.py:3: clamp_bounds: false: clamp_bounds(lo=0, hi=-1, x=0) returns False
lilproof: 0 proved, 1 failed
```

`lilproof.check(func)` does the same from Python for one function's claims, raising
`ProofError` (with `.counterexample`): handy in a notebook or a test.

When there is no counterexample, the error has Lean's messages, each pointing at the Python
function it is about, and the generated Lean. The default proof is `grind` told to unfold
every translated function, with lemmas about signs and monotonicity of products, `min`,
`max`, `sum` and `len` (so `x * x >= 0` and `min(xs) <= mean(xs) <= max(xs)` need no help).
For a theorem about lists it also tries induction on each list, about a recursive function
induction following its recursion, and about `range(n)` induction on the int `n`.

When a theorem follows from a more general one, prove that one too and pass it with
`using=`: it is proved first and available to the proof. Induction often needs the general
statement (`sum(one_hot(k, n))` is 1 or 0 depending on `k`) though the claim is narrower:

```python
@prove(one_hot_sums_to_one, using=[one_hot_sum_counts_k_in_range])
```

`tactic=` replaces the default proof
([`custom_tactic.py`](https://github.com/hyperprior/lilproof/blob/main/examples/custom_tactic.py)
gives `grind` a hint):

```python
@prove(clamp_bounds, tactic="unfold clamp\nomega")
```

A proof that uses `sorry`, `native_decide` or any axiom beyond Lean's standard three
(`propext`, `Classical.choice`, `Quot.sound`) fails too: the kernel did not check it.

## Install

```sh
uv add lilproof              # the library: @theorem, @prove, @requires; no dependencies
uv tool install lilproof-cli # the `lilproof` command (or run it with `uvx lilproof-cli ...`)
```

`pip install lilproof lilproof-cli` works too. The command runs the proofs (`lilproof check`)
and teaches: `lilproof guide` prints a self-contained guide for coding agents to writing
theorems, the supported subset, and reading failures; `lilproof guide examples` lists
runnable examples by domain (data cleaning, orders, ratios, ML preprocessing, ...) and
`lilproof guide examples NAME` prints one. Without the command, `lilproof.check_paths(paths)`
does what `lilproof check` does.

Proving needs [Lean 4](https://lean-lang.org/install/) (`elan` installs it). lilproof uses
`$LILPROOF_LEAN`, then `lean` on `PATH`, then `~/.elan/bin/lean`. Lean runs in the directory
of the module being proved, so through elan a `lean-toolchain` file beside or above the
module (e.g. `leanprover/lean4:v4.36.0`) pins the Lean release.

Every generated program imports lilproof's header of lemmas and helpers, which is compiled
once per Lean release into `~/.cache/lilproof/` (`$XDG_CACHE_HOME`, or `$LILPROOF_CACHE`).

## Only the author needs Lean

Each proof is recorded in a `.lilproof/` directory beside its module, named after the
function and theorem and the hash of the generated Lean. A record is a
`-- lilproof: checked with Lean 4.36.0` line, then the generated Lean (whose import names
the header by a hash of it, so a lilproof release that changes the header re-proves). While
the Lean is unchanged, `lilproof check` reuses the record instead of running Lean. Commit
`.lilproof/`: whoever changes a proof runs Lean; everyone else's check is instant.

In CI, rerun every proof and require each to be recorded:

```sh
lilproof check --frozen
```

If Lean then rejects a proof that a different Lean release recorded, the error says so.
`--frozen` also lists the records no proof used of each module checked: those of renamed or
deleted functions and theorems. `lilproof check --prune` proves like the default and deletes
them (unless a proof failed). Records of modules not checked are left alone, so a deleted
module's records are yours to remove.

`LILPROOF_DIR` puts all records in one directory instead.

## What translates

Functions whose parameters are annotated `int`, `bool` or `list[int]` and which return one
of those, built from:

| Python | Lean |
| --- | --- |
| `+`, `-`, `*`, unary `-` | `Int` arithmetic |
| `x ** 3` (non-negative literal exponent) | `x ^ 3` |
| `x // 4`, `x % 4` (positive literal divisor) | `x / 4`, `x % 4` |
| `x // y`, `x % y` (any divisor) | `Int.fdiv x y`, `Int.fmod x y`, which floor like Python |
| `<`, `<=`, `==`, `!=`, chains like `a <= b < c` | `<`, `≤`, `=`, `≠`, `∧` |
| `and`, `or`, `not`, `implies(p, q)` | `∧`, `∨`, `¬`, `→` |
| `min`, `max`, `abs` | `Min.min`, `Max.max`, `if` |
| `if`/`elif`/`else`, early `return`, `a if c else b` | `if … then … else` |
| `y = …`, `y += …`, `y: int = …` | `let`, bound once |
| an `if` after which both branches may continue | the rest of the function as one local function, called from each branch |
| `bool` parameters | `Bool` |
| `int \| None` (or `Optional[int]`), `x is None`, `x is not None`, `x == None` | `Option Int` |
| `@dataclass(frozen=True)` and `NamedTuple` classes that only declare fields; `Row(a, b=…)`, `row.a`, `==` | a `structure`, its constructor and fields, derived equality |
| pydantic models with `ConfigDict(frozen=True, strict=True)`: fields constrained by `Field(ge=…, le=…, min_length=…, max_length=…)` or `Literal[…]`; `Model(a=…)` | a `structure`; the constraints are hypotheses for a model passed in, and building one must satisfy them (else `ValidationError`) |
| NumPy `NDArray[np.float64]` (or `float32`) parameters and results; `np.zeros(shape)`, `@`, `+ - * /` and `np.maximum` with broadcasting, `x.reshape(...)`, `x.T`, `x.shape == (b, 10)`, `x.ndim`, `x.size`, `len(x)`; `tuple[int, ...]` shapes | each array is its shape, a `List Int`; NumPy's shape rules, `none` where NumPy raises (checked against NumPy) |
| module-level `NAME: Final = 3` (int or bool literal) | its value |
| calls to other such functions | `def`s taking and returning any of these types |
| `list[int]`, `list[int \| None]`, lists of records or tuples; `[a, b]`, `xs + ys`, `x in xs`, `xs == ys`, `len(xs)`, `sum(xs)` (of ints) | `List` operations |
| `tuple[int, bool, …]` (fixed size): `(a, b)`, `t[0]` (literal index), `a, b = …`, `==`, `x in (a, b)` | products `A × B`, projections |
| `Fraction(a, b)`, `Fraction(a)`; `+ - * /`, `//`, `%`, `**`, comparisons, `abs`, `.numerator`, `.denominator`, with ints mixed in; `sum(xs, Fraction(0))` | `Rat`, ints cast into it |
| `str`: literals, `+`, `==`, `<` (by code point), `len`, `s[i]`, `s[a:b]`, `a in s` (substring), `s.startswith(t)`, `s.endswith(t)`, `s.split(sep)` (raises `ValueError` for `""`), `s.strip(chars)` and `lstrip`/`rstrip`, `sep.join(strs)`, `for c in s` | a `List Char` (code points) |
| `xs[i]`, `xs[a:b]` (negative indices count from the end; slice bounds clamp) | helpers with Python's rules |
| `[f(x) for x in xs if p(x)]`, and generators in `sum`, `min`, `max`, `any`, `all` | `List.filter`, `List.map`, folds |
| `min(xs)`, `max(xs)` (of ints or Fractions) | `List.min?`, `List.max?` |
| `xs.index(x)` (raises `ValueError` when absent), `xs.count(x)` | `List.idxOf`, `List.count` |
| `range(n)`, `range(a, b)`, iterated or tested with `in` | the list of its values |
| `for x in xs:` updating locals (no `break`, `continue`, `return`, or `else`) | `List.foldl` over a tuple of the locals it changes |
| `assert` ending a loop body: a loop invariant | the fold's state is `{s // invariant}`, proved before the loop and after each iteration |
| a function calling itself, with arguments nearer 0 (`n - 1`, `n // 2`) or a shorter list or str (`xs[1:]`) on each path to the call | a recursive `def`, with Lean's proof that it terminates; theorems about it are tried by induction following its recursion |

Python's `int` and Lean's `Int` are both unbounded, so each row means the same on both sides.
Everything else raises `Unsupported`, with the file and line, instead of being translated
loosely: floats and `/` of ints, `while` loops, recursion through other functions, module-level variables not declared
`Final`, keyword arguments (except when building a record), truthiness of ints, and decorators
between `@prove` and `def`. Where an int and a `Fraction` could be swapped for each other
(`max(1, Fraction(1, 2))` returns the int; `sum` of no `Fraction`s is the int 0), lilproof
rejects the code: an int there would divide as a float. Case mapping and whitespace
stripping (`upper`, `lower`, `strip()` with no argument) differ between Python's Unicode tables and Lean's, so
they are not translated; a str is assumed to hold no lone surrogates (any str decoded from
text), which have no Lean `Char`.

A recursive function's proof treats Python's recursion limit as unbounded: a call nesting
deeper than `sys.getrecursionlimit()` (1000 by default) raises `RecursionError`, which the
proof does not cover. When Lean cannot prove termination, the error names the function.

Helpers must be defined before the decorated function is. A theorem must call the function it
decorates. Stack `@prove` to prove several theorems.

`lilproof.to_lean(func, theorem)` returns the Lean without running it, as one file with
the header inlined.
[`examples/`](https://github.com/hyperprior/lilproof/tree/main/examples) has runnable
examples of each feature.

### Loops

Lean computes the same values as a loop, but a property of its result usually needs an
induction over the items that also tracks the locals, which `grind` cannot find alone. State
what holds after every iteration with an `assert` at the end of the body; lilproof proves it
(so it never fails) and proofs can use it after the loop:

```python
def positives_minus_count(xs: list[int]) -> int:
    total = 0
    count = 0
    for x in xs:
        if x > 0:
            total += x
            count += 1
        assert count <= total
    return total - count  # proved >= 0 with the default tactic
```

The invariant may mention the locals the loop changes and anything bound before the loop,
must not raise, and must hold before the first iteration too. In a recursive function it
must hold whatever the function's calls to itself return: its proof is part of the
function's definition, so it knows nothing about them. (pytest rewrites `assert` in
test modules, so a function with an invariant cannot live in one.) Comprehensions and
`sum`/`all`/`any` over them often need no invariant.

### Code that can raise

Some operations raise: `x // y`, `x % y` and `Fraction` division when `y` is 0 (`ZeroDivisionError`; Lean would
return 0), `xs[i]` out of range (`IndexError`), `min` and `max` of an empty list and `xs.index(x)` for an absent `x`
(`ValueError`), arithmetic or `<` on an `int | None` that is None (`TypeError`). So a theorem
that may raise also claims that it never does: lilproof proves
that evaluating the theorem raises nothing, following Python's short-circuiting, and then
that it returns `True`. A theorem that raises on some input is false, and the
counterexample says so:

```text
ProofError: ratio.py:9: bounded: false: bounded(a=0, b=0) raises ZeroDivisionError
```

Guard the division the way the code would: `b == 0 or total(a, b) <= a`. `implies(p, q)` is
an ordinary call, so it evaluates `q` even when `p` is false: it cannot guard.

### Checking preconditions at runtime

A theorem `implies(is_sane(o), ...)` holds only for sane inputs, and nothing makes real data
sane. `@requires(is_sane)` checks the predicate on every call and raises
`PreconditionError` (a `ValueError`) when it is False:

```python
@requires(is_sane)
@prove(non_negative_total)
def line_total(o: Order) -> int:
    return o.quantity * o.unit_price
```

Proofs of code that calls `line_total` account for the check: the call raises unless
`is_sane` holds, so their theorems must establish it, as for any code that can raise.

## What is proved, and what is trusted

The theorem is proved, by Lean's kernel, about the Lean translation of your Python source.
Trusted: lilproof's translator (each construct above means the same in both languages), that
the source `inspect` reads is the code that runs, and committed `.lilproof/` records, which
stand in for a proof until `lilproof check --frozen` reruns it.

Inspired by [inlean](https://github.com/shergin/inlean), which goes the other way: Lean in
Rust, compiled to Rust.

## Development

`devenv shell` gives a pinned Python, ruff, pytest and Lean; see
[CONTRIBUTING.md](CONTRIBUTING.md) for setup, the test suites, and what a new construct needs.
