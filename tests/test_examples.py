"""Every example's proofs check against its committed `.lilproof/` records, and every
example runs (the failure demos print their errors)."""

import os
import subprocess
import sys
from pathlib import Path

import pytest
from conftest import needs_lean

EXAMPLES = sorted((Path(__file__).parent.parent / "src" / "lilproof" / "examples").glob("*.py"))


def run(*args: str) -> subprocess.CompletedProcess:
    env = {k: v for k, v in os.environ.items() if k != "LILPROOF_DIR"}
    return subprocess.run(
        [sys.executable, *args], capture_output=True, text=True, env=env, check=False
    )


@needs_lean
@pytest.mark.parametrize("example", EXAMPLES, ids=lambda p: p.stem)
def test_example(example):
    r = run("-m", "lilproof", "check", "--frozen", str(example))
    assert r.returncode == 0, r.stderr
    assert "records no proof used" not in r.stderr

    r = run(str(example))
    assert r.returncode == 0, r.stderr
    if example.stem == "false_theorem":
        assert "counterexample: {'lo': 0, 'hi': -1, 'x': 0}" in r.stdout
