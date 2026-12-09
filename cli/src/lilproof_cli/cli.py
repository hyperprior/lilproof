"""The `lilproof` command, on typer. The proving itself is `lilproof.check_paths`; this
package adds the command line, the guide, and the examples (copied from the
repository's `examples/` into the wheel)."""

from __future__ import annotations

import ast
import sys
from importlib import resources
from pathlib import Path
from typing import Annotated

import typer

from lilproof import check_paths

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
        sys.stdout.write(resources.files("lilproof_cli").joinpath("guide.md").read_text("utf-8"))


@guide_app.command()
def examples(
    name: Annotated[str | None, typer.Argument(help="The example to print; omit to list.")] = None,
) -> None:
    """List the runnable examples with what each shows, or print one's source."""
    found = {p.stem: p for p in _examples().glob("*.py")}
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


def _examples() -> Path:
    """The examples: inside the installed wheel, or, from a source checkout (an
    editable install has no copy), the repository's `examples/`."""
    packaged = Path(__file__).parent / "examples"
    return packaged if packaged.is_dir() else Path(__file__).parents[3] / "examples"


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
    """Import the modules under PATHS that use lilproof, and prove what they claim.

    A proof whose .lilproof/ record matches is reused; any other runs in Lean and is
    recorded. Exits 1 if any proof fails or a module cannot be imported.
    """
    if frozen and prune:
        raise typer.BadParameter("--frozen and --prune cannot be combined")
    raise typer.Exit(check_paths(paths or [Path()], frozen=frozen, prune=prune))
