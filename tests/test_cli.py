"""The `lilproof` command."""

import re
from pathlib import Path

from conftest import needs_lean
from lilproof_cli import app
from typer.testing import CliRunner

TOOLCHAIN = (Path(__file__).parent.parent / "lean-toolchain").read_text()


def lilproof(*args: str):
    return CliRunner().invoke(app, list(args))


def module(directory: Path, name: str, source: str) -> Path:
    """Write a module; Lean runs beside it, so pin the release there too."""
    (directory / "lean-toolchain").write_text(TOOLCHAIN)
    path = directory / f"{name}.py"
    path.write_text(source)
    return path


@needs_lean
def test_check_proves_the_guide_example(tmp_path, records):
    """The guide's complete example proves, and a frozen check then finds every record."""
    guide = lilproof("guide")
    assert guide.exit_code == 0
    example = re.search(r"```python\n(.*?)```", guide.stdout, re.DOTALL)[1]
    project = tmp_path / "project"
    project.mkdir()
    module(project, "guide_example", example)

    assert lilproof("check", str(project)).exit_code == 0
    assert len(list(records.glob("guide_example.*.lean"))) == 2
    frozen = lilproof("check", "--frozen", str(project))
    assert frozen.exit_code == 0
    assert "lilproof: 2 proved, 0 failed" in frozen.stderr


@needs_lean
def test_check_fails_on_a_false_theorem(tmp_path):
    source = (
        "from lilproof import prove, theorem\n\n\n"
        "@theorem\ndef small(x: int) -> bool:\n    return double(x) < 10\n\n\n"
        "@prove(small)\ndef double(x: int) -> int:\n    return 2 * x\n"
    )
    path = module(tmp_path, "false_claim", source)

    result = lilproof("check", str(path))
    assert result.exit_code == 1
    assert "small: false: small(x=" in result.stderr
    assert "lilproof: 0 proved, 1 failed" in result.stderr


def test_check_reports_modules_that_cannot_be_imported(tmp_path):
    path = module(tmp_path, "broken", "from lilproof import prove\nprove(\n")
    result = lilproof("check", str(path))
    assert result.exit_code == 1
    assert f"cannot import {path}" in result.stderr


@needs_lean
def test_check_finds_claims_made_under_another_name(tmp_path):
    source = (
        "from lilproof import prove as certify, theorem\n\n\n"
        "@theorem\ndef non_negative(x: int) -> bool:\n    return square(x) >= 0\n\n\n"
        "@certify (non_negative)\ndef square(x: int) -> int:\n    return x * x\n"
    )
    module(tmp_path, "aliased_claim", source)
    result = lilproof("check", str(tmp_path))
    assert result.exit_code == 0, result.stderr
    assert "lilproof: 1 proved, 0 failed" in result.stderr


def test_check_refuses_two_files_with_one_module_name(tmp_path):
    for directory in ("a", "b"):
        (tmp_path / directory).mkdir()
        module(tmp_path / directory, "same_name", "import lilproof\n")
    result = lilproof("check", str(tmp_path))
    assert result.exit_code == 1
    assert f"cannot import {(tmp_path / 'b' / 'same_name.py')}" in result.stderr
    assert "rename one of them" in result.stderr


def test_check_imports_package_modules_by_their_dotted_names(tmp_path):
    package = tmp_path / "checked_package"
    package.mkdir()
    (package / "__init__.py").write_text("import lilproof\n")
    (package / "helpers.py").write_text("def helper(): return 1\n")
    (package / "claims.py").write_text("import lilproof\nfrom .helpers import helper\n")
    result = lilproof("check", str(tmp_path))
    assert result.exit_code == 0, result.stderr
    assert "lilproof: 0 proved, 0 failed" in result.stderr


def test_frozen_and_prune_are_exclusive():
    result = lilproof("check", "--frozen", "--prune")
    assert result.exit_code == 2
    assert "cannot be combined" in result.output


EXAMPLES = Path(__file__).parent.parent / "examples"


def test_guide_examples_lists_every_example_with_its_first_sentence():
    result = lilproof("guide", "examples")
    assert result.exit_code == 0
    names = [line.split()[0] for line in result.stdout.splitlines()[:-2]]
    assert names == sorted(p.stem for p in EXAMPLES.glob("*.py"))
    assert re.search(r"^ratios +Exact ratios with `Fraction`: a mean", result.stdout, re.MULTILINE)


def test_guide_examples_prints_one():
    result = lilproof("guide", "examples", "ml")
    assert result.exit_code == 0
    assert result.stdout == (EXAMPLES / "ml.py").read_text()


def test_guide_examples_rejects_unknown_names():
    result = lilproof("guide", "examples", "nope")
    assert result.exit_code == 2
    assert "no example 'nope'; there are: clamp," in result.output
