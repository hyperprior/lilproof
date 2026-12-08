# lilproof

Python library: `@prove(theorem)` translates a pure-int Python function and a `bool`
theorem into Lean 4 and has Lean's kernel prove the theorem for all inputs.

## Layout

- `src/lilproof/_translate.py`: Python AST → Lean. Owns the supported subset, type checking
  (`Int`/`Prop`), name resolution, and `Program` (generated source + line→Python mapping).
- `src/lilproof/_lean.py`: finds and runs `lean`, parses messages and the `#print axioms`
  report, applies the trust policy (`STANDARD_AXIOMS`).
- `src/lilproof/_prove.py`: the decorator, `.lilproof/` proof records, `LILPROOF=check`,
  counterexample search in Python.
- `tests/test_translate.py`: rejections; no Lean needed. `tests/test_prove.py`: end to end
  through Lean; skipped when Lean is missing. `tests/test_examples.py` runs each example
  with `LILPROOF=check`.
- `examples/`: runnable scripts with committed `examples/.lilproof/` records. New features
  get an example; keep `examples/README.md`'s table in sync.

## Commands

```sh
uv run pytest -q                       # needs Lean for test_prove.py and test_examples.py
for f in examples/*.py; do uv run python "$f"; done   # refresh examples/.lilproof/
uvx ruff format src tests examples && uvx ruff check src tests examples
uv build && uvx twine check dist/*
```

Lean comes from `$LILPROOF_LEAN`, `lean` on PATH, or `~/.elan/bin/lean`.

## Invariants

- **Soundness over coverage.** A construct is translated only if it means exactly the same
  in Python and Lean for every input (including where Python raises). Otherwise raise
  `Unsupported` with `file:line`. Never approximate.
- Every newly supported construct gets a concrete-value case in `facts()` in
  `tests/test_prove.py`, proved by `decide`, so Lean and Python must agree on it.
- A proof is accepted only with exit 0, no errors, and axioms within `STANDARD_AXIOMS`.
- Generated Lean is deterministic: records are keyed by its SHA-256, so any change to the
  output invalidates every user's committed `.lilproof/` records. Treat output changes as
  user-visible and note them in the release. Rerun the examples to refresh their records,
  and delete the stale ones.
- Python 3.10+ (uses `match`); no runtime dependencies.

## Releasing

Bump `version` in `pyproject.toml`, commit, then `git tag vX.Y.Z && git push origin vX.Y.Z`.
`.github/workflows/publish.yml` installs Lean, runs the tests, builds, and publishes to PyPI
via trusted publishing (environment `pypi`).

## Follow-up work

File anything worth doing later as a GitHub issue (`gh issue create`) instead of leaving
TODOs in code or notes in chat: limitations found, ideas, deferred cleanups. Check
`gh issue list` before starting new work.
