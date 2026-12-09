"""The `lilproof` command: proofs are checked here, at build time, not at import."""

from __future__ import annotations

import ast
import importlib
import re
import sys
import traceback
from importlib import resources
from pathlib import Path
from typing import Annotated

import typer

from . import _prove
from ._lean import LeanNotFound
from ._translate import Unsupported

# Directories never searched for modules.
_SKIP = {"__pycache__", "node_modules", "site-packages", "venv", "build", "dist"}
# A module that registers proofs at import: `@prove(` or `prove(` starting a line.
_PROVES = re.compile(r"^\s*@(?:\w+\.)?prove\(|^(?:\w+\.)?prove\(", re.MULTILINE)

_PLAIN = {"rich_markup_mode": None}  # plain help text, rewrapped to the terminal
app = typer.Typer(
    name="lilproof",
    help="Prove Python functions in Lean 4.",
    no_args_is_help=True,
    add_completion=False,
    **_PLAIN,
)
guide_app = typer.Typer(**_PLAIN)
app.add_typer(guide_app, name="guide")


@guide_app.callback(invoke_without_command=True)
def guide(ctx: typer.Context) -> None:
    """Print how to use lilproof, written for coding agents (Markdown).

    `lilproof guide examples` lists runnable examples; `lilproof guide examples NAME`
    prints one.
    """
    if ctx.invoked_subcommand is None:
        sys.stdout.write(resources.files("lilproof").joinpath("guide.md").read_text("utf-8"))


@guide_app.command()
def examples(
    name: Annotated[str | None, typer.Argument(help="The example to print; omit to list.")] = None,
) -> None:
    """List the runnable examples with what each shows, or print one's source."""
    found = {
        f.name.removesuffix(".py"): f
        for f in resources.files("lilproof").joinpath("examples").iterdir()
        if f.name.endswith(".py")
    }
    if name is None:
        width = max(map(len, found))
        for stem in sorted(found):
            print(f"{stem:<{width}}  {_summary(found[stem].read_text('utf-8'))}")
        print("\nPrint one with `lilproof guide examples NAME`.")
        return
    if name not in found:
        known = ", ".join(sorted(found))
        raise typer.BadParameter(f"no example {name!r}; there are: {known}", param_hint="NAME")
    sys.stdout.write(found[name].read_text("utf-8"))


def _summary(source: str) -> str:
    """The first sentence of a module's docstring."""
    doc = " ".join((ast.get_docstring(ast.parse(source)) or "").split())
    return doc.split(". ", 1)[0].removesuffix(".")


@app.command()
def check(
    paths: Annotated[
        list[Path] | None,
        typer.Argument(help="Files and directories to search; default: the current directory."),
    ] = None,
    frozen: Annotated[
        bool,
        typer.Option(
            "--frozen",
            help="For CI: run Lean on every proof, require each to be recorded, list unused "
            "records.",
        ),
    ] = False,
    prune: Annotated[
        bool,
        typer.Option(
            "--prune", help="Also delete records no proof used (when every proof passes)."
        ),
    ] = False,
) -> None:
    """Import every module under PATHS that uses @prove, and prove what it claims.

    A proof whose .lilproof/ record matches is reused; any other runs in Lean and is
    recorded. Exits 1 if any proof fails or a module cannot be imported.
    """
    if frozen and prune:
        raise typer.BadParameter("--frozen and --prune cannot be combined")
    raise typer.Exit(_check(paths or [Path()], frozen=frozen, prune=prune))


def _check(paths: list[Path], *, frozen: bool, prune: bool) -> int:
    failed = 0
    for path in _modules(paths):
        try:
            _import(path)
        except Exception:  # noqa: BLE001 (any error importing a user's module)
            print(f"lilproof: cannot import {path}:", file=sys.stderr)
            traceback.print_exc()
            failed += 1
    return prove_all(_prove.registered(), frozen=frozen, prune=prune, failed=failed)


def prove_all(proofs: list[_prove.Proof], *, frozen: bool, prune: bool, failed: int = 0) -> int:
    """Prove each of `proofs`, printing failures; then list (or with `prune`,
    delete) the records of their modules that no proof used. Returns the exit
    status: 1 if anything (including the `failed` already counted) failed."""
    proved = []
    for proof in proofs:
        try:
            proved.append((proof, _prove.run(proof, frozen=frozen)))
        except (_prove.ProofError, Unsupported, LeanNotFound) as e:
            print(e, file=sys.stderr)
            failed += 1
    if failed and prune:
        print("lilproof: a proof failed, so no records were pruned", file=sys.stderr)
    unused = _prove.unused_records(proved) if not failed else []
    if prune:
        for record in unused:
            record.unlink()
            print(f"lilproof: deleted unused record {record}", file=sys.stderr)
    elif unused:
        print(
            "lilproof: records no proof used (delete them, or run `lilproof check --prune`):",
            *unused,
            sep="\n  ",
            file=sys.stderr,
        )
    print(f"lilproof: {len(proved)} proved, {failed} failed", file=sys.stderr)
    return 1 if failed else 0


def _modules(paths: list[Path]) -> list[Path]:
    """The `.py` files under `paths` that register proofs, in order."""
    files: list[Path] = []
    for path in paths:
        if path.is_dir():
            candidates = sorted(
                p
                for p in path.rglob("*.py")
                if not any(
                    part.startswith(".") or part in _SKIP for part in p.relative_to(path).parts
                )
            )
        else:
            candidates = [path]
        files += [p for p in candidates if _PROVES.search(p.read_text(encoding="utf-8"))]
    return files


def _import(path: Path) -> None:
    """Import `path` under its dotted name: its package parents (directories with
    `__init__.py`) are part of the name, and the directory above them goes on
    `sys.path`, as running from there would."""
    path = path.resolve()
    parts = [] if path.name == "__init__.py" else [path.stem]
    root = path.parent
    while (root / "__init__.py").exists():
        parts.insert(0, root.name)
        root = root.parent
    if str(root) not in sys.path:
        sys.path.insert(0, str(root))
    importlib.import_module(".".join(parts))
