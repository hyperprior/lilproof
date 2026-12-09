"""The `lilproof` command."""

from __future__ import annotations

import argparse
import sys
from importlib import resources


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="lilproof", description="Prove Python functions in Lean 4."
    )
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser(
        "guide", help="print how to use lilproof, written for coding agents (Markdown)"
    )
    parser.parse_args(argv)
    sys.stdout.write(resources.files("lilproof").joinpath("guide.md").read_text(encoding="utf-8"))
    return 0
