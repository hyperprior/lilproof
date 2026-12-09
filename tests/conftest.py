import pytest

from lilproof import LeanNotFound, _prove
from lilproof._lean import find_lean


@pytest.fixture(autouse=True)
def records(tmp_path, monkeypatch):
    """Each test records proofs in its own directory, and registers its own proofs."""
    monkeypatch.setenv("LILPROOF_DIR", str(tmp_path))
    monkeypatch.setattr(_prove, "_registry", [])
    return tmp_path


def _has_lean() -> bool:
    try:
        find_lean()
    except LeanNotFound:
        return False
    return True


needs_lean = pytest.mark.skipif(not _has_lean(), reason="Lean is not installed")
