"""The `lilproof` command."""

import re
from pathlib import Path

from conftest import needs_lean

from lilproof._cli import main

TOOLCHAIN = (Path(__file__).parent.parent / "lean-toolchain").read_text()


def module(directory: Path, name: str, source: str) -> Path:
    """Write a module; Lean runs beside it, so pin the release there too."""
    (directory / "lean-toolchain").write_text(TOOLCHAIN)
    path = directory / f"{name}.py"
    path.write_text(source)
    return path


def guide(capsys) -> str:
    assert main(["guide"]) == 0
    return capsys.readouterr().out


@needs_lean
def test_check_proves_the_guide_example(capsys, tmp_path, records):
    """The guide's complete example proves, and a frozen check then finds every record."""
    example = re.search(r"```python\n(.*?)```", guide(capsys), re.DOTALL)[1]
    project = tmp_path / "project"
    project.mkdir()
    module(project, "guide_example", example)

    assert main(["check", str(project)]) == 0
    assert len(list(records.glob("guide_example.*.lean"))) == 2
    assert main(["check", "--frozen", str(project)]) == 0
    assert "lilproof: 2 proved, 0 failed" in capsys.readouterr().err


@needs_lean
def test_check_fails_on_a_false_theorem(capsys, tmp_path):
    source = (
        "from lilproof import prove, theorem\n\n\n"
        "@theorem\ndef small(x: int) -> bool:\n    return double(x) < 10\n\n\n"
        "@prove(small)\ndef double(x: int) -> int:\n    return 2 * x\n"
    )
    path = module(tmp_path, "false_claim", source)

    assert main(["check", str(path)]) == 1
    err = capsys.readouterr().err
    assert "small: false: small(x=" in err
    assert "lilproof: 0 proved, 1 failed" in err


def test_check_reports_modules_that_cannot_be_imported(capsys, tmp_path):
    path = module(tmp_path, "broken", "from lilproof import prove\nprove(\n")
    assert main(["check", str(path)]) == 1
    assert f"cannot import {path}" in capsys.readouterr().err
