"""Checking proofs at build time: find the modules that use lilproof, import them so
their `@prove` claims register, and prove the registry. The `lilproof check` command
(the `lilproof-cli` package) runs `check_paths`."""

from __future__ import annotations

import importlib
import re
import sys
import traceback
from pathlib import Path

from . import _prove
from ._lean import LeanNotFound
from ._translate import Unsupported

# Directories never searched for modules.
_SKIP = {"__pycache__", "node_modules", "site-packages", "venv", "build", "dist"}
# A module that imports lilproof; only such a module can register a claim, whatever
# it calls `prove` (`from lilproof import prove as certify`).
_USES_LILPROOF = re.compile(r"^\s*(?:from|import)\s+lilproof\b", re.MULTILINE)


def check_paths(paths: list[Path], *, frozen: bool = False, prune: bool = False) -> int:
    """Import every module under `paths` that imports lilproof (and every file named
    in `paths`), then prove what their `@prove`s claim; see `prove_all`. Returns
    the exit status: 1 if a module cannot be imported or a proof fails."""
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
    """Prove each of `proofs` (always in Lean, requiring a record, when `frozen`),
    printing failures; then list (or with `prune`, delete) the records of their
    modules that no proof used. Returns the exit status: 1 if anything (including
    the `failed` already counted) failed."""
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
    """The `.py` files to import: those named in `paths`, and those under its
    directories that import lilproof."""
    files: list[Path] = []
    for path in paths:
        if not path.is_dir():
            files.append(path)
            continue
        files += sorted(
            p
            for p in path.rglob("*.py")
            if not any(part.startswith(".") or part in _SKIP for part in p.relative_to(path).parts)
            and _USES_LILPROOF.search(p.read_text(encoding="utf-8"))
        )
    return files


def _import(path: Path) -> None:
    """Import `path` under its dotted name: its package parents (directories with
    `__init__.py`) are part of the name, and the directory above them goes on
    `sys.path`, as running from there would. Fails if that name is already another
    file's module, whose claims would otherwise stand in for this file's."""
    path = path.resolve()
    parts = [] if path.name == "__init__.py" else [path.stem]
    root = path.parent
    while (root / "__init__.py").exists():
        parts.insert(0, root.name)
        root = root.parent
    if str(root) not in sys.path:
        sys.path.insert(0, str(root))
    name = ".".join(parts)
    module = importlib.import_module(name)
    found = getattr(module, "__file__", None)
    if found is None or Path(found).resolve() != path:
        raise ImportError(f"module `{name}` is {found}, not {path}; rename one of them")
