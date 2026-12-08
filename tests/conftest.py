import pytest

from lilproof import LeanNotFound
from lilproof._lean import find_lean


@pytest.fixture(autouse=True)
def records(tmp_path, monkeypatch):
    """Each test records proofs in its own directory, in the default mode."""
    monkeypatch.setenv("LILPROOF_DIR", str(tmp_path))
    monkeypatch.delenv("LILPROOF", raising=False)
    return tmp_path


def _has_lean() -> bool:
    try:
        find_lean()
    except LeanNotFound:
        return False
    return True


needs_lean = pytest.mark.skipif(not _has_lean(), reason="Lean is not installed")
