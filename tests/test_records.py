"""`.lilproof/` records: the Lean version header, stale versions, and pruning."""

import re

import pytest
from conftest import needs_lean

import lilproof._lean
from lilproof import LeanNotFound, ProofError, _prove, implies, prove, theorem
from lilproof._translate import translate


@theorem
def clamp_bounds(lo: int, hi: int, x: int) -> bool:
    return implies(lo <= hi, lo <= clamp(lo, hi, x) <= hi)


@theorem
def clamp_at_most_hi(lo: int, hi: int, x: int) -> bool:
    return clamp(lo, hi, x) <= hi


@theorem
def clamp_of_equal_bounds(a: int, x: int) -> bool:
    return clamp(a, a, x) == a


def clamp(lo: int, hi: int, x: int) -> int:
    return max(lo, min(hi, x))


@pytest.fixture(autouse=True)
def usage(monkeypatch):
    """Each test starts with no records seen, whatever other tests left behind."""
    monkeypatch.setattr(_prove, "_usage", _prove._Usage())


def no_lean(monkeypatch):
    def find_lean():
        raise LeanNotFound("no Lean here")

    monkeypatch.setattr(lilproof._lean, "find_lean", find_lean)


def source_of(theorem):
    """The program `prove` checks and records (importing the compiled header)."""
    return translate(clamp, theorem, None).source


def record_of(theorem):
    return _prove._record_path(clamp, theorem, source_of(theorem))


@needs_lean
def test_record_notes_the_lean_version_and_is_reused_without_lean(records, monkeypatch):
    prove(clamp_bounds)(clamp)
    [record] = records.glob("*.lean")
    assert record == record_of(clamp_bounds)
    header, source = record.read_text().split("\n", 1)
    assert re.fullmatch(r"-- lilproof: checked with Lean \d+\.\d+\.\d+\S*", header)
    assert source == source_of(clamp_bounds)

    no_lean(monkeypatch)
    prove(clamp_bounds)(clamp)


def test_record_without_a_version_header_is_reused(records, monkeypatch):
    record_of(clamp_bounds).write_text(source_of(clamp_bounds))
    no_lean(monkeypatch)
    prove(clamp_bounds)(clamp)


@needs_lean
def test_check_mode_names_the_lean_that_recorded_a_rejected_proof(monkeypatch):
    record = record_of(clamp_at_most_hi)
    record.write_text("-- lilproof: checked with Lean 0.0.1\n" + source_of(clamp_at_most_hi))
    monkeypatch.setenv("LILPROOF", "check")
    with pytest.raises(ProofError) as e:
        prove(clamp_at_most_hi)(clamp)
    assert re.search(r": recorded with Lean 0\.0\.1; Lean \d\S* rejects it", str(e.value))
    assert e.value.counterexample is not None


@needs_lean
def test_failure_mentions_an_earlier_proof_recorded_by_another_lean(records):
    stem = record_of(clamp_at_most_hi).name.rsplit(".", 2)[0]
    (records / f"{stem}.0123456789abcdef.lean").write_text(
        "-- lilproof: checked with Lean 0.0.1\nan earlier proof\n"
    )
    with pytest.raises(ProofError) as e:
        prove(clamp_at_most_hi)(clamp)
    assert "an earlier version of this proof was recorded with Lean 0.0.1; this is Lean" in str(
        e.value
    )


@needs_lean
def test_prune_deletes_records_no_proof_used(records, monkeypatch, capsys):
    prove(clamp_bounds)(clamp)  # recorded in the default mode
    stale = records / "test_records.clamp.renamed_theorem.0123456789abcdef.lean"
    stale.write_text("-- lilproof: checked with Lean 0.0.1\n")
    other_module = records / "another_module.f.t.0123456789abcdef.lean"
    other_module.write_text("")

    monkeypatch.setenv("LILPROOF", "prune")
    prove(clamp_of_equal_bounds)(clamp)  # proved and recorded
    no_lean(monkeypatch)
    prove(clamp_bounds)(clamp)  # reused
    _prove._report_unused()

    kept = sorted([record_of(clamp_bounds), record_of(clamp_of_equal_bounds), other_module])
    assert sorted(records.glob("*.lean")) == kept
    assert capsys.readouterr().err == f"lilproof: deleted unused record {stale}\n"


@needs_lean
def test_prune_keeps_records_when_a_proof_fails(records, monkeypatch, capsys):
    prove(clamp_bounds)(clamp)
    stale = records / "test_records.clamp.renamed_theorem.0123456789abcdef.lean"
    stale.write_text("")

    monkeypatch.setenv("LILPROOF", "prune")
    prove(clamp_bounds)(clamp)
    with pytest.raises(ProofError):
        prove(clamp_at_most_hi)(clamp)
    _prove._report_unused()

    assert stale.exists()
    assert "no records were pruned" in capsys.readouterr().err


@needs_lean
def test_check_mode_lists_records_no_proof_used(records, monkeypatch, capsys):
    prove(clamp_bounds)(clamp)
    stale = records / "test_records.clamp.renamed_theorem.0123456789abcdef.lean"
    stale.write_text("")

    monkeypatch.setenv("LILPROOF", "check")
    prove(clamp_bounds)(clamp)
    _prove._report_unused()

    assert stale.exists()
    err = capsys.readouterr().err
    assert str(stale) in err
    assert str(record_of(clamp_bounds)) not in err
