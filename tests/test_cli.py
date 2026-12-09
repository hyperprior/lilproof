"""The `lilproof` command."""

import importlib.util
import re
import sys
from pathlib import Path

from conftest import needs_lean

from lilproof._cli import main


def guide(capsys) -> str:
    assert main(["guide"]) == 0
    return capsys.readouterr().out


@needs_lean
def test_guide_example_proves(capsys, tmp_path, monkeypatch):
    """The guide's complete example is a module whose theorems Lean proves."""
    example = re.search(r"```python\n(.*?)```", guide(capsys), re.DOTALL)[1]
    path = tmp_path / "guide_example.py"
    path.write_text(example)
    # Lean runs beside the module; elan finds the release in a `lean-toolchain` there.
    toolchain = Path(__file__).parent.parent / "lean-toolchain"
    (tmp_path / "lean-toolchain").write_text(toolchain.read_text())
    monkeypatch.setenv("LILPROOF_DIR", str(tmp_path / ".lilproof"))
    spec = importlib.util.spec_from_file_location("guide_example", path)
    module = importlib.util.module_from_spec(spec)
    monkeypatch.setitem(sys.modules, "guide_example", module)
    spec.loader.exec_module(module)
    assert len(list((tmp_path / ".lilproof").glob("*.lean"))) == 2
