"""Run Lean on a generated program and apply the trust policy."""

from __future__ import annotations

import functools
import os
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

# Lean's standard axioms. Anything else, `sorryAx` and the axiom that
# `native_decide` introduces included, means the kernel did not check the proof.
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

_MESSAGE = re.compile(r"^[^\n]*?:(\d+):(\d+): (error|warning|info)(?:\([^)\n]*\))?: ", re.MULTILINE)
# `#print axioms` output, which is not prefixed with a position.
_AXIOM_REPORT = re.compile(
    r"^'[^\n]*' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\n?", re.MULTILINE
)


class LeanNotFound(RuntimeError):
    """No Lean toolchain, and no recorded proof to fall back on."""


@dataclass(frozen=True)
class Message:
    line: int
    severity: str
    text: str


@dataclass(frozen=True)
class Result:
    returncode: int
    output: str
    messages: tuple[Message, ...]
    axioms: frozenset[str] | None  # None when Lean printed no axiom report
    version: str  # the Lean release that ran, e.g. "4.36.0"

    @property
    def errors(self) -> list[Message]:
        return [m for m in self.messages if m.severity == "error"]

    @property
    def untrusted_axioms(self) -> frozenset[str]:
        return (self.axioms or frozenset()) - STANDARD_AXIOMS

    @property
    def ok(self) -> bool:
        return (
            self.returncode == 0
            and not self.errors
            and self.axioms is not None
            and not self.untrusted_axioms
        )


def find_lean() -> str:
    """`$LILPROOF_LEAN`, then `lean` on PATH, then elan's default install."""
    candidates = [os.environ.get("LILPROOF_LEAN"), shutil.which("lean")]
    candidates.append(str(Path.home() / ".elan" / "bin" / "lean"))
    for c in candidates:
        if c and Path(c).is_file():
            return c
    raise LeanNotFound(
        "Lean is not installed. Install it with elan "
        "(https://lean-lang.org/install/) or set LILPROOF_LEAN to the `lean` binary."
    )


def run(source: str, cwd: Path | None = None, modules: dict[str, str] | None = None) -> Result:
    """Check `source` with Lean, started in `cwd` so elan honours a `lean-toolchain` there.

    `modules` (name to source) are what `source` imports: each is compiled once
    per Lean release into a cache directory, which Lean then searches."""
    lean = find_lean()
    version = _version(lean, cwd)
    env = None
    if modules:
        cache = _compiled(lean, cwd, version, modules)
        search = [str(cache), os.environ.get("LEAN_PATH", "")]
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(p for p in search if p)}
    with tempfile.TemporaryDirectory(prefix="lilproof-") as d:
        path = Path(d, "Proof.lean")
        path.write_text(source, encoding="utf-8")
        r = subprocess.run(
            [lean, str(path)],
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
    output = (r.stdout + r.stderr).replace(str(path), "Proof.lean")
    report = _AXIOM_REPORT.search(output)
    axioms = None
    if report is not None:
        axioms = frozenset(a.strip() for a in (report[1] or "").split(",") if a.strip())
    output = _AXIOM_REPORT.sub("", output)
    return Result(r.returncode, output, _messages(output), axioms, version)


def _compiled(lean: str, cwd: Path | None, version: str, modules: dict[str, str]) -> Path:
    """The directory of `modules`' `.olean`s for this Lean release, compiling the
    missing ones. Each is renamed into place whole, so concurrent runs are safe."""
    root = os.environ.get("LILPROOF_CACHE") or os.environ.get("XDG_CACHE_HOME")
    cache = Path(root or Path.home() / ".cache", "lilproof", version)
    cache.mkdir(parents=True, exist_ok=True)
    for name, text in modules.items():
        olean = cache / f"{name}.olean"
        if olean.exists():
            continue
        with tempfile.TemporaryDirectory(prefix="build-", dir=cache) as d:
            src, out = Path(d, f"{name}.lean"), Path(d, f"{name}.olean")
            src.write_text(text, encoding="utf-8")
            r = subprocess.run(
                [lean, f"--root={d}", "-o", str(out), str(src)],
                cwd=cwd,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            if r.returncode != 0 or not out.exists():
                raise RuntimeError(f"Lean could not compile {name}:\n{r.stdout}{r.stderr}")
            os.replace(out, olean)
    return cache


@functools.cache
def _version(lean: str, cwd: Path | None) -> str:
    """The release `lean --version` reports; elan may pick a different one per directory."""
    r = subprocess.run(
        [lean, "--version"], cwd=cwd, capture_output=True, text=True, encoding="utf-8", check=False
    )
    m = re.search(r"version ([^,\s)]+)", r.stdout)
    return m[1] if m else "unknown"


def _messages(output: str) -> tuple[Message, ...]:
    starts = list(_MESSAGE.finditer(output))
    ends = [m.start() for m in starts[1:]] + [len(output)]
    return tuple(
        Message(int(m[1]), m[3], output[m.end() : end].rstrip()) for m, end in zip(starts, ends)
    )
