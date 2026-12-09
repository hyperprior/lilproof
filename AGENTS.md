# lilproof

Python library: `@prove(theorem)` translates a Python function and a `bool` theorem (a
function marked `@theorem`; `prove`/`to_lean` reject anything else) into Lean 4 and has
Lean's kernel prove the theorem for all inputs.

## Layout

- `src/lilproof/_translate.py`: Python AST → Lean. Owns the supported subset, type checking
  (`Int`/`Prop`), name resolution, and `Program` (generated source + line→Python mapping).
- `src/lilproof/_lean.py`: finds and runs `lean` (in the module's directory, so elan honours
  a `lean-toolchain` there), parses messages and the `#print axioms` report, applies the
  trust policy (`STANDARD_AXIOMS`).
- `src/lilproof/_prove.py`: the decorators (`@theorem`, `@prove` which only registers a
  `Proof`, `@requires`), `check()`/`run()` which prove, `.lilproof/` proof records, unused
  records, counterexample search in Python.
- `src/lilproof/_cli.py`: the `lilproof` command. `lilproof check [paths] [--frozen|--prune]`
  imports every module that uses `@prove` and proves the registry (no proof work happens
  at import). `lilproof guide` prints `src/lilproof/guide.md`, the agent-facing usage
  guide: update it with any user-visible change (subset, API, messages).
  `tests/test_cli.py` proves its complete example through `lilproof check`.
- `tests/test_translate.py`: rejections; no Lean needed. `tests/test_prove.py`: end to end
  through Lean; skipped when Lean is missing. `tests/test_records.py`: record format, Lean
  versions, `--frozen` and `--prune`. `tests/test_examples.py` runs
  `lilproof check --frozen` on each example. `tests/test_fuzz.py` generates random functions from the subset
  (fixed `SEED`), runs them in Python, and has Lean's kernel compute the same results in
  one batched file.
- `src/lilproof/examples/`: runnable scripts, shipped in the package (`lilproof guide
  examples [NAME]` lists or prints them; the first sentence of each module docstring is its
  summary), with committed `.lilproof/` records and `data/`. New features get an example;
  keep the directory's `README.md` table in sync.

## Commands

`devenv shell` gives Python with the synced venv, ruff, and elan running the Lean release
pinned in `lean-toolchain` (installed on first use); `CONTRIBUTING.md` is the human-facing
version of this section. Inside it:

```sh
pytest -q             # needs Lean for test_prove.py, test_examples.py, test_fuzz.py
lint                  # ruff format --check + ruff check
fmt                   # ruff format + ruff check --fix
refresh-examples      # re-prove the examples, rewrite src/lilproof/examples/.lilproof/
devenv test           # lint + pytest, from outside the shell
```

Without devenv: `uv run pytest -q`, `uvx ruff ...`, and Lean from elan.
`uv build && uvx twine check dist/*` checks the package.

Lean comes from `$LILPROOF_LEAN`, `lean` on PATH, or `~/.elan/bin/lean`.

## Invariants

- **Soundness over coverage.** A construct is translated only if it means exactly the same
  in Python and Lean for every input (including where Python raises). Otherwise raise
  `Unsupported` with `file:line`. Never approximate.
- Every newly supported construct gets a concrete-value case in `facts()` in
  `tests/test_prove.py`, proved by `decide`, and a production in `tests/test_fuzz.py`'s
  `Generator`, so Lean and Python must agree on it. After changing the translator, run
  the fuzz test with several other seeds locally (`LILPROOF_FUZZ_SEED=7 pytest -q
  tests/test_fuzz.py`).
- A construct that can raise in Python (`//`/`%` by a non-positive-literal, `xs[i]`,
  `min`/`max` of a list) must say when it raises in `_Translator.ok` and count in
  `_Translator.partial`, so the function gets an `«f'ok»` def and theorems must prove they
  raise nothing. Follow Python's evaluation order and short-circuiting. The fuzz test checks
  raising inputs against `«f'ok»`; keep its `range` bounds small (both sides materialize them).
- Every Lean term has an explicit type: integer literals are emitted as `(n : Int)`.
  Untyped, an all-literal subterm such as `3 - 5 = 0` elaborates as `Nat`, where it is true.
- A proof is accepted only with exit 0, no errors, and axioms within `STANDARD_AXIOMS`.
- Generated Lean is deterministic: records are keyed by its SHA-256, so any change to the
  output invalidates every user's committed `.lilproof/` records. Treat output changes as
  user-visible and note them in the release. Rerun the examples to refresh their records,
  and delete the stale ones (`refresh-examples` does). A record is a
  `-- lilproof: checked with Lean <version>` line, then exactly the generated source; only
  that header is ignored when comparing, and headerless records are still accepted.
- Programs `import` the lemma/helper header (`_translate.HEADER_SOURCE`) as a module named
  by its hash (`HEADER_MODULE`); `_lean.run` compiles it once per Lean release into
  `~/.cache/lilproof/<version>/`. Header options apply per file, so `_OPTIONS` is in both.
  `to_lean` and `ProofError.lean_source` give the standalone file (header inlined).
- Python 3.10+ (uses `match`). One runtime dependency, typer, for the `lilproof` CLI; the
  library itself imports nothing outside the standard library.

## Releasing

Every push to `main` is a release: `.github/workflows/publish.yml` tags the next patch
version (`v0.1.0` → `v0.1.1`), runs `ci.yml` (lint, and the tests on Python 3.10–3.14 with
the Lean release in `lean-toolchain`), builds, pushes the tag, and publishes to PyPI via
trusted publishing (environment `pypi`). The version comes from git tags (hatch-vcs);
there is no version in `pyproject.toml`. For a minor or major bump, tag the commit
yourself and push both: `git tag v0.2.0 && git push origin main v0.2.0`.
A failing check blocks the release, so run `devenv test` before pushing. Pull requests
run `ci.yml` too.

## Follow-up work

File anything worth doing later as a GitHub issue (`gh issue create`) instead of leaving
TODOs in code or notes in chat: limitations found, ideas, deferred cleanups. Check
`gh issue list` before starting new work.
