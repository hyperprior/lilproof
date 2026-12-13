"""Locating Lean, caching compiled modules and checking Lean's answers."""

import subprocess
from pathlib import Path

import pytest
from conftest import needs_lean

from lilproof import LeanNotFound, _lean


def test_lean_search_order(tmp_path, monkeypatch):
    override = tmp_path / "custom"
    on_path = tmp_path / "lean"
    elan = tmp_path / ".elan" / "bin" / "lean"
    elan.parent.mkdir(parents=True)
    for path in (override, on_path, elan):
        path.touch()
    monkeypatch.setattr(Path, "home", lambda: tmp_path)
    monkeypatch.setattr(_lean.shutil, "which", lambda _: str(on_path))
    monkeypatch.setenv("LILPROOF_LEAN", str(override))

    for path in (override, on_path, elan):
        assert _lean.find_lean() == str(path)
        path.unlink()
    with pytest.raises(LeanNotFound, match="LILPROOF_LEAN"):
        _lean.find_lean()


@needs_lean
def test_failed_build_leaves_no_cached_module_and_can_be_retried(tmp_path, monkeypatch):
    monkeypatch.setenv("LILPROOF_CACHE", str(tmp_path))
    source = "import Sample\ntheorem checkSample : sample = 42 := rfl\n#print axioms checkSample\n"
    with pytest.raises(RuntimeError, match="Lean could not compile Sample"):
        _lean.run(source, modules={"Sample": "def sample : Nat := false"})
    assert not list(tmp_path.rglob("*.olean"))
    assert not list(tmp_path.rglob("build-*"))

    result = _lean.run(source, modules={"Sample": "def sample : Nat := 42"})
    assert result.ok, result.output
    assert (tmp_path / "lilproof" / result.version / "Sample.olean").is_file()


@pytest.mark.parametrize(
    ("exit_code", "output"),
    [
        (0, ""),  # no axiom report
        (1, "'T' does not depend on any axioms\n"),
        (0, "Proof.lean:4:2: error: failed\n'T' does not depend on any axioms\n"),
        (0, "'T' depends on axioms: [propext, sorryAx]\n"),
    ],
)
def test_a_proof_needs_all_three_checks(monkeypatch, exit_code, output):
    monkeypatch.setattr(_lean, "find_lean", lambda: "lean")
    monkeypatch.setattr(_lean, "_version", lambda *args: "test")
    monkeypatch.setattr(
        subprocess, "run", lambda cmd, **kw: subprocess.CompletedProcess(cmd, exit_code, output, "")
    )
    assert not _lean.run("").ok
