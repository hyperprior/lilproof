# Contributing to lilproof

Bug reports, ideas and pull requests are welcome. Open an issue first for anything larger
than a fix; the roadmap is [#25](https://github.com/hyperprior/lilproof/issues/25).

## Development environment

The repository ships a [devenv](https://devenv.sh) shell with everything pinned: Python with
a uv-synced virtualenv (ruff, pytest), and elan, which runs the Lean release named in
`lean-toolchain` (downloaded on first use).

1. Install Nix: https://nixos.org/download (or the Determinate installer,
   https://determinate.systems/nix-installer).
2. Install devenv: https://devenv.sh/getting-started/
3. From the repository root:

```sh
devenv shell
```

To enter it automatically on `cd`, hook devenv into your shell once
(`eval "$(devenv hook bash)"` in `~/.bashrc`, or `zsh`; see
https://devenv.sh/auto-activation/) and trust this directory with `devenv allow`.

The first start builds the environment, syncs `.venv` from `uv.lock`, and prints the Python
and Lean versions. Inside the shell:

| Command | What it does |
| --- | --- |
| `pytest -q` | the test suite; Lean-backed tests are skipped without Lean |
| `lint` | `ruff format --check` and `ruff check` over `src`, `tests`, `examples`, `cli` |
| `fmt` | format and apply ruff's fixes |
| `refresh-examples` | re-prove the examples and rewrite `examples/.lilproof/` |
| `devenv test` | lint and the test suite in a fresh shell; run it before pushing |
| `lilproof guide` | the user guide for agents, from the working tree (`lilproof guide examples [NAME]` for the examples) |

### Without devenv

Install [uv](https://docs.astral.sh/uv/) and [elan](https://lean-lang.org/install/), then:

```sh
uv sync                                  # .venv with the dev dependencies
elan toolchain install "$(cat lean-toolchain)"
uv run pytest -q
uv run ruff format --check src tests examples cli && uv run ruff check src tests examples cli
```

Lean runs in the directory of the module being proved, so the `lean-toolchain` at the
repository root selects the release for everything under it. `LILPROOF_LEAN` points at a
specific `lean` binary instead.

## Tests

- `tests/test_translate.py`: Python that must be rejected; no Lean needed.
- `tests/test_prove.py`: end to end through Lean, including `facts()`, one long theorem of
  concrete values that Lean must compute exactly as Python does.
- `tests/test_records.py`: the `.lilproof/` record format and modes.
- `tests/test_examples.py`: every example, against its committed records.
- `tests/test_cli.py`: the `lilproof` command; the guide's example must prove.
- `tests/test_lean.py`: Lean discovery, the compiled module cache and proof acceptance.
- `tests/test_fuzz.py`: generates 100 random functions from the supported subset, runs them
  in Python, and has Lean compute the same results. CI uses seed 0; after touching the
  translator, try others: `LILPROOF_FUZZ_SEED=7 pytest -q tests/test_fuzz.py`.

CI measures line coverage of both packages on Python 3.13, including subprocesses
that run the CLI and examples. To reproduce the GitHub Code Quality report, install
the pinned Lean release and run these commands from the repository root.

```sh
uv run coverage erase
uv run coverage run -m pytest -q
uv run coverage combine
uv run coverage report --show-missing
uv run coverage xml
```

The required test job uploads `coverage.xml` on same-repository pull requests
and pushes to `main`. GitHub's ruleset requires at least 95% line coverage.
Forks can still generate the report locally. GitHub runs its Code Quality analysis
separately.

## Changing the translator

Soundness comes first: translate a construct only if it means exactly the same in Python
and Lean for every input, including where Python raises; otherwise raise `Unsupported` with
the file and line. [AGENTS.md](AGENTS.md) lists the invariants in detail. A new construct
comes with:

1. a concrete case in `facts()` (`tests/test_prove.py`), and a production in the fuzz
   generator (`tests/test_fuzz.py`), so Python and Lean are checked against each other;
2. rejection tests for its unsupported neighbours (`tests/test_translate.py`);
3. if it can raise, its condition in `_Translator.ok` and `_Translator.partial`;
4. a row in the README's "What translates" table and in `cli/src/lilproof_cli/guide.md`;
5. an example when it opens a new use case (`examples/`, listed in its `README.md`).

Changing the generated Lean (including the header in `_translate.py`) changes every record's
hash: run `refresh-examples` and commit the new `examples/.lilproof/` files.

## Pull requests and releases

CI (`.github/workflows/ci.yml`) lints and runs the tests on Python 3.10–3.14 with the Lean
release in `lean-toolchain`. Every push to `main` releases a patch version to PyPI
(`.github/workflows/publish.yml`), so `main` must stay green: run `devenv test` first.
Leave follow-up work as GitHub issues rather than TODOs in the code.
