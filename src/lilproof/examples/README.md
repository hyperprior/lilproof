# Examples

These ship with lilproof: `lilproof guide examples` lists them with a one-line summary, and
`lilproof guide examples NAME` prints one. In a checkout, `lilproof check` proves every
example's theorems; running a file shows its failure demo, if it has one (`check()` called
from Python):

```sh
uv run lilproof check src/lilproof/examples
uv run python src/lilproof/examples/false_theorem.py
```

| File | Shows |
| --- | --- |
| [`clamp.py`](clamp.py) | theorems as predicates, `implies` for preconditions, stacked `@prove` |
| [`midpoint.py`](midpoint.py) | `//` by a literal; two formulas proved equal |
| [`months.py`](months.py) | `if`/early returns, `%`, local variables, a `bool` helper as a Lean `Bool` def |
| [`distance.py`](distance.py) | `abs`, properties relating several calls (triangle inequality) |
| [`custom_tactic.py`](custom_tactic.py) | `tactic=` for a non-linear fact the default proof cannot find |
| [`division.py`](division.py) | `//` by a variable: a guarded theorem proves, an unguarded one raises `ZeroDivisionError` |
| [`lists.py`](lists.py) | `list[int]`, comprehensions, `all`, `len`, `max`: clipping proved for every list; `max([])` raises `ValueError` |
| [`nulls.py`](nulls.py) | `int \| None`: cleaning missing ages, proved; arithmetic on a value that may be None raises `TypeError` |
| [`orders.py`](orders.py) | frozen dataclasses as rows: pricing an order never goes negative, coupons only lower it |
| [`ratios.py`](ratios.py) | `Fraction`: a mean stays between its inputs; min-max scaling lands in [0, 1] |
| [`ml.py`](ml.py) | ML preprocessing and metrics: one-hot encoding, bucketing, a train/test split, label encoding, min-max scaling of a column, a confusion matrix, precision and accuracy in [0, 1] |
| [`false_theorem.py`](false_theorem.py) | the `ProofError` and counterexample for a false theorem |

The proofs are recorded in [`.lilproof/`](.lilproof), so checking them needs no Lean.
`lilproof check --frozen src/lilproof/examples` reruns them all in Lean.
