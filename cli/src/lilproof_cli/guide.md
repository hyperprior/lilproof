# lilproof guide

lilproof proves properties of Python functions with Lean 4. You write the property as a
Python function returning `bool`, mark it `@theorem`, and decorate the code with
`@prove(theorem)`. At build time, `lilproof check` translates both functions (and every
function they call) to Lean, and Lean's kernel proves the theorem holds for **every** input,
not just sampled ones; a false theorem fails the check with a counterexample. At runtime
`@prove` only registers the claim, and `@requires` is the one runtime check.

## A complete example

```python
from lilproof import implies, prove, theorem


@theorem
def stays_in_range(lo: int, hi: int, x: int) -> bool:
    return implies(lo <= hi, lo <= clamp(lo, hi, x) <= hi)


@theorem
def is_idempotent(lo: int, hi: int, x: int) -> bool:
    return clamp(lo, hi, clamp(lo, hi, x)) == clamp(lo, hi, x)


@prove(stays_in_range)
@prove(is_idempotent)
def clamp(lo: int, hi: int, x: int) -> int:
    return max(lo, min(hi, x))
```

More examples, each a runnable module with its theorems: `lilproof guide examples` lists
them with a one-line summary (clamping, division, lists, missing values, records, exact
ratios, ML preprocessing and metrics, ...), and `lilproof guide examples NAME` prints one.
Start from the closest one to your domain.

## Workflow

1. Write the function: pure, fully annotated, inside the subset below.
2. Write each property as a `@theorem`: annotated positional parameters, returns `bool`,
   calls the function. It claims "returns True for every argument of these types".
3. Stack `@prove(theorem)` on the function, one per theorem.
4. Run `lilproof check` (from `lilproof-cli`: `uvx lilproof-cli check`; paths default to
   `.`; it imports every module that imports lilproof).
   Read the outcome (see "Reading failures"). Fix the code, the theorem, or help the proof.
5. Commit the `.lilproof/` directory next to the module: it records each proof, so later
   checks reuse it without Lean. In CI run `lilproof check --frozen` (reruns every proof in
   Lean, fails on unrecorded ones, lists unused records). `--prune` deletes unused records.

## API

- `@theorem`: marks a claim. Rejected at decoration: missing annotations, defaults,
  `*args`/`**kwargs`/keyword-only parameters, a return not annotated `bool`, lambdas.
- `@prove(theorem, tactic=None, using=())`: registers the claim; returns the function
  unchanged. `using` lists other `@theorem`s (lemmas) proved first, in order, and then
  available to this proof. Raises `TypeError` at once if any is not marked `@theorem`;
  everything else is reported by `lilproof check`.
- `fits(shape)`: whether NumPy's shape rules (NumPy 2, 64-bit) allow a float64 array of
  `shape`, else ValueError: at most 64 dimensions, each in [0, 2**63 - 1], 8 bytes times the
  nonzero ones' product at most 2**63 - 1. Guard theorems about arrays sized by their
  parameters with it. Not whether memory suffices: like a huge Python int, an array too
  large for the machine raises MemoryError, which no proof accounts for.
- `check(func, *theorems)`: proves `func`'s registered claims now (all, or the ones given),
  as `lilproof check` does. Raises `ProofError` when a proof fails, `Unsupported` for code
  outside the subset, `LeanNotFound` with no Lean and no record.
- `implies(p, q)`: logical implication. It is an ordinary call: `q` is evaluated even when
  `p` is false, so it cannot guard code that raises. Guard with `not p or q`, or an early
  `if not p: return True`.
- `@requires(predicate)`: checks `predicate(*args)` on every call, raising
  `PreconditionError` (a `ValueError`) when False. Proofs about callers must show the
  predicate holds, like any call that can raise. Put it above `@prove`.
- `to_lean(func, theorem, tactic=None)`: the generated Lean, as one standalone file.
- `ProofError` has `.counterexample` (dict of arguments, or None), `.lean_source`,
  `.lean_output`.

## The subset that translates

Types: `int`, `bool`, `Fraction`, `str`, `int | None`, `list[T]`, fixed-size
`tuple[A, B, ...]`, `tuple[int, ...]` (a shape), frozen `@dataclass` / `NamedTuple` records
that only declare fields, pydantic models and NumPy float arrays (below).

Constructs:
- arithmetic `+ - *`, `**` by a non-negative literal, `//` and `%` (floor, like Python),
  `/` only on `Fraction`; comparisons and chains; `and`/`or`/`not`; `min`, `max`, `abs`
- `if`/`elif`/`else`, early `return`, conditional expressions, local assignments and `+=`
- calls to other translatable functions defined **before** the decorated one
- module constants only as `NAME: Final = <int or bool literal>`
- lists: literals, `+`, `in`, `==`, `len`, `sum`, indexing and slicing (Python's rules),
  comprehensions with `if`, generators in `sum`/`min`/`max`/`any`/`all`, `xs.index(x)`,
  `xs.count(x)`, `range(...)`
- `for x in xs:` loops that update locals (no `break`, `continue`, `return` or `else`)
- `str`: literals, `+`, comparisons, `len`, indexing, slicing, `in`, `startswith`,
  `endswith`, `split(sep)`, `strip(chars)`/`lstrip(chars)`/`rstrip(chars)`, `sep.join(...)`,
  `for c in s`
- `x is None` / `x is not None` on `int | None`
- self-recursion where each call passes an argument nearer 0 or a shorter list/str

Not translated (raises `Unsupported` with file and line): floats and `/` on ints, `while`,
recursion through other functions, mutable globals, keyword arguments (except record
constructors), truthiness of ints and lists (`if xs:`; write `len(xs) > 0`), `upper`/`lower`,
argument-free `strip()`/`split()`, dicts and sets, I/O, other decorators between `@prove`
and `def`. Rewrite into the subset rather than working around the check.

### pydantic models

A `BaseModel` with `model_config = ConfigDict(frozen=True, strict=True)` and only field
declarations is a record whose constraints every proof may assume: a theorem taking a model
(or a list of them, or a record holding one) gets them as hypotheses, without restating them.
Building one (`Reading(value=v, unit="C")`, keywords only) raises `ValidationError` unless
they hold, so a theorem must show they do, or fails with a counterexample.

```python
class Reading(BaseModel):
    model_config = ConfigDict(frozen=True, strict=True)
    value: int = Field(ge=0, le=100)
    unit: Literal["C", "F"]
```

Fields: `int`, `bool`, `str`, `Fraction`, `int | None`, a `Literal` of strs or of ints, lists
of those, other models. Constraints: `ge`/`gt`/`le`/`lt` (an int, or a Fraction on a Fraction
field), `min_length`/`max_length` (str or list), `Literal` values; `Annotated[int,
Field(...)]` works too. Rejected: validators, defaults, aliases, other `Field` constraints
(`multiple_of`, `pattern`), and any other config (`str_to_lower` changes values). Strict
mode means a `Fraction` field takes no int: build it with `Fraction(...)`.

When a proof fails, the counterexample search tries field boundaries together,
including literal values and the shortest allowed strings and lists. Python validates
each candidate model before the theorem runs. The search samples a finite set of inputs.

Trusted, not checked: instances made without validation (`model_construct()`,
`model_copy(update=...)`) must satisfy the constraints too.

### NumPy arrays: shapes

A parameter or return annotated `NDArray[np.float64]` (or `np.float32`; `from numpy.typing
import NDArray`) is translated as its shape: theorems are about shapes, and where NumPy
raises on them (`ValueError` for mismatched shapes), never about values.

```python
def logits(images: NDArray[np.float64], weights: NDArray[np.float64]) -> NDArray[np.float64]:
    return np.maximum(images.reshape(len(images), -1) @ weights, 0)


@theorem
def one_row_per_image(b: int, c: int, h: int, w: int, k: int) -> bool:
    if b <= 0 or c <= 0 or h <= 0 or w <= 0 or k <= 0:
        return True  # reshape(0, -1) raises
    if not (fits((b, c, h, w)) and fits((c * h * w, k)) and fits((b, k))):
        return True  # arrays NumPy cannot make: ValueError
    return logits(np.zeros((b, c, h, w)), np.zeros((c * h * w, k))).shape == (b, k)
```

Supported: `np.zeros(shape)` / `np.ones(shape)` (a tuple of ints, an int, or a shape),
`a @ b` / `np.matmul` (1-D operands and batch broadcasting as NumPy does them), `a + b`,
`-`, `*`, `/` and `np.maximum` / `np.minimum` with broadcasting (or with an int literal of
at most 2**24), `x.reshape(...)` (one `-1`), `x.T`, `x.shape`, `x.ndim`, `x.size`,
`len(x)`. Shapes compare equal to tuples of ints (`x.shape == (b, 10)`), never to lists.
Not supported: reading or comparing elements, `np.sum` and other functions, keyword
arguments (`dtype=`), integer dtypes (they overflow silently, or raise for a large int),
updating an array in place (`a += b`).

Every array an operation makes must be one NumPy can make, else `ValueError`: guard a
theorem with `fits(...)` for each array its sizes reach, as above; positive sizes keep the
proofs simple. Default proofs handle shapes of up to 4 dimensions; an array parameter of
unknown rank is split by rank, so guard it (`x.ndim == 2 and fits(x.shape)`). Needs NumPy
2 on a 64-bit platform.

Trusted, not checked: NumPy's default floating-point error handling (under
`np.seterr(all="raise")` an overflow in `@` or `+` raises `FloatingPointError`), and enough
memory (`MemoryError` is not modeled, for arrays or for Python's own ints).

## Code that can raise

`x // y` and `x % y` with `y == 0`, out-of-range indexing, `min`/`max` of an empty list,
`xs.index(x)` for an absent `x`, `s.split("")`, arithmetic on `None`, building a pydantic model
whose constraints fail (`ValidationError`), NumPy operations on mismatched shapes
(`ValueError`), and a `@requires` predicate that fails all raise in Python. A theorem whose
evaluation can raise also claims it never does, so a theorem that raises on some input is false:

```text
ProofError: ratio.py:9: bounded: false: bounded(a=0, b=0) raises ZeroDivisionError
```

Guard exactly the inputs the code cannot handle: `b == 0 or total(a, b) <= a`.

## Reading failures

- `false: name(x=...) returns False`: Python found a counterexample. The theorem is false
  for that input: fix the function, or narrow the theorem (a precondition).
- `false: name(x=...) raises SomeError`: evaluating the theorem raises; add a guard.
- `Lean could not prove name, and no counterexample was found`: maybe true, but the proof
  needs help. Try, in order: split the claim into smaller theorems; state the general fact
  it follows from as its own `@theorem` and pass it with `using=` (induction often needs a
  stronger statement than the claim: prove `sum(xs) <= len(xs) * max(xs)` before a claim
  about a mean); for loops, state an invariant with an `assert` as the last statement of the
  loop body (lilproof proves it and uses it after the loop; in a recursive function it must
  hold whatever the function's calls to itself return); pass `tactic=` with Lean
  tactics. The error lists Lean's messages, each mapped to the Python function it is about,
  then the generated Lean. A lemma Lean rejects is searched for a counterexample too, and
  reported as false when sampling finds one.
- `Lean could not prove that it terminates`: a recursive call does not pass an argument that
  shrinks toward a base case on every path.
- `Unsupported: file:line: ...`: the construct is outside the subset; the message names it.
- `proved, but the proof is not recorded`: under `--frozen`; run `lilproof check` without it
  to record, then commit `.lilproof/`.
- `cannot import path`: `lilproof check` imports each module that uses `@prove`; fix the
  import error shown after it.

## Proof tactics

The default proof is `grind` told to unfold every translated function, with lemmas about
signs and monotonicity of products, squares, division and remainders, `min`/`max`/`sum`/
`len` of lists, list membership, indexing and `range`. It also tries induction on each list
parameter, induction following a recursive function's recursion, and (when a `range` is
involved) induction on each int parameter. Theorems mentioning fewer functions prove faster:
grind unfolds everything the theorem reaches.
`tactic="..."` replaces it with any Lean 4 tactic script, indented like a docstring.
`sorry`, `native_decide` and nonstandard axioms are rejected: the kernel must check the proof.

## Environment

- `lilproof check [paths] [--frozen | --prune]`: the command; exit status 1 on any failure
- `LILPROOF_DIR`: put all records in one directory
- `LILPROOF_LEAN`: the `lean` binary (else `lean` on PATH, else `~/.elan/bin/lean`); a
  `lean-toolchain` file beside the module pins the release through elan
- `LILPROOF_CACHE`: where the compiled Lean header is cached (default `~/.cache/lilproof`)

## What a proof means

Lean's kernel proved the theorem about the Lean translation of the Python source.
Trusted: the translator (each construct means the same in both languages; anything it is not
sure of is rejected), that the source on disk is the code that runs, and committed records
until `lilproof check --frozen` reruns them. Recursion is proved as if Python had no recursion
limit.
