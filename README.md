# lilproof

[![lil pump tweet](https://raw.githubusercontent.com/hyperprior/lilproof/033d168caff230486e6080e44e6449d473627f46e76e57e424f68470ff409412/lil-pump-tweet.png)](https://x.com/lilpump/status/2130227886078689765)

**Prove properties of Python functions in Lean 4, with a decorator.** The theorem is plain
Python; lilproof translates it and the function into Lean, and Lean's kernel checks the proof
when the module is imported.

```python
from lilproof import implies, prove

def clamp_bounds(lo: int, hi: int, x: int) -> bool:
    return implies(lo <= hi, lo <= clamp(lo, hi, x) <= hi)

@prove(clamp_bounds)
def clamp(lo: int, hi: int, x: int) -> int:
    return max(lo, min(hi, x))
```

`@prove` returns `clamp` unchanged once Lean has proved that `clamp_bounds` returns `True` for
**every** `lo`, `hi` and `x`, not just the ones a test tries. lilproof checks this Lean:

```lean
def «clamp» («lo» «hi» «x» : Int) : Int :=
  (Max.max «lo» (Min.min «hi» «x»))

theorem «clamp_bounds» : ∀ («lo» «hi» «x» : Int), ((«lo» ≤ «hi») → («lo» ≤ («clamp» «lo» «hi» «x») ∧ («clamp» «lo» «hi» «x») ≤ «hi»)) := by
  intro «lo» «hi» «x»
  grind [«clamp»]
```

## A false theorem fails the import

Drop the precondition and the theorem is false when `lo > hi`. lilproof runs the theorem in
Python on sample inputs to tell a false theorem from a proof Lean could not find:

```text
ProofError: example.py:3: clamp_bounds: false: clamp_bounds(lo=0, hi=-1, x=0) returns False
```

When there is no counterexample, the error has Lean's messages, each pointing at the Python
function it is about, and the generated Lean. `tactic=` replaces the default proof,
`grind [every translated function]`:

```python
@prove(clamp_bounds, tactic="unfold clamp\nomega")
```

A proof that uses `sorry`, `native_decide` or any axiom beyond Lean's standard three
(`propext`, `Classical.choice`, `Quot.sound`) fails too: the kernel did not check it.

## Install

```sh
pip install lilproof
```

Proving needs [Lean 4](https://lean-lang.org/install/) (`elan` installs it). lilproof uses
`$LILPROOF_LEAN`, then `lean` on `PATH`, then `~/.elan/bin/lean`.

## Only the author needs Lean

Each proof is recorded in a `.lilproof/` directory beside its module, named after the
function and theorem and the hash of the generated Lean. While the Lean is unchanged,
the record stands in for running Lean. Commit `.lilproof/` and ship it in your package:
users, CI and production then import without Lean, and without the second or so Lean takes
per proof.

In CI, rerun every proof and require each to be recorded:

```sh
LILPROOF=check pytest
```

`LILPROOF_DIR` puts all records in one directory instead.

## What translates

Functions whose parameters are annotated `int` and which return `int` or `bool`, built from:

| Python | Lean |
| --- | --- |
| `+`, `-`, `*`, unary `-` | `Int` arithmetic |
| `x ** 3` (non-negative literal exponent) | `x ^ 3` |
| `x // 4`, `x % 4` (positive literal divisor) | `x / 4`, `x % 4` |
| `<`, `<=`, `==`, `!=`, chains like `a <= b < c` | `<`, `≤`, `=`, `≠`, `∧` |
| `and`, `or`, `not`, `implies(p, q)` | `∧`, `∨`, `¬`, `→` |
| `min`, `max`, `abs` | `Min.min`, `Max.max`, `if` |
| `if`/`elif`/`else`, early `return`, `a if c else b` | `if … then … else` |
| `y = …`, `y += …`, `y: int = …`; an `if` that only assigns | `let`, bound once; the `if` picks each changed value |
| calls to other such functions | `def`s returning `Int`, or `Bool` for `bool` functions |

Python's `int` and Lean's `Int` are both unbounded, so each row means the same on both sides.
Everything else raises `Unsupported`, with the file and line, instead of being translated
loosely: floats and `/`, `//` and `%` by anything but a positive literal (Python floors and
raises on zero, Lean divides Euclidean and returns 0), loops, recursion, module-level
variables, keyword arguments, truthiness of ints, and decorators between `@prove` and `def`.

Helpers must be defined before the decorated function is. A theorem must call the function it
decorates. Stack `@prove` to prove several theorems.

`lilproof.to_lean(func, theorem)` returns the Lean without running it.
[`examples/`](https://github.com/hyperprior/lilproof/tree/main/examples) has runnable
examples of each feature.

## What is proved, and what is trusted

The theorem is proved, by Lean's kernel, about the Lean translation of your Python source.
Trusted: lilproof's translator (each construct above means the same in both languages), that
the source `inspect` reads is the code that runs, and committed `.lilproof/` records, which
stand in for a proof until `LILPROOF=check` reruns it.

Inspired by [inlean](https://github.com/shergin/inlean), which goes the other way: Lean in
Rust, compiled to Rust.
