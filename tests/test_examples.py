"""Every example runs, and its committed `.lilproof/` records match what Lean proves."""

import os
import subprocess
import sys
from pathlib import Path

import pytest
from conftest import needs_lean

EXAMPLES = sorted((Path(__file__).parent.parent / "examples").glob("*.py"))


@needs_lean
@pytest.mark.parametrize("example", EXAMPLES, ids=lambda p: p.stem)
def test_example(example):
    env = {k: v for k, v in os.environ.items() if k != "LILPROOF_DIR"}
    env["LILPROOF"] = "check"
    r = subprocess.run(
        [sys.executable, str(example)], capture_output=True, text=True, env=env, check=False
    )
    assert r.returncode == 0, r.stderr
    if example.stem == "false_theorem":
        assert "counterexample: {'lo': 0, 'hi': -1, 'x': 0}" in r.stdout
