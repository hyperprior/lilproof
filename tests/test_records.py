"""`.lilproof/` records: the Lean version header, stale versions, `--frozen` and `--prune`."""

import re

import pytest
from conftest import needs_lean

import lilproof._lean
from lilproof import LeanNotFound, ProofError, _prove, check, implies, prove, theorem
from lilproof._check import prove_all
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


def no_lean(monkeypatch):
    def find_lean():
        raise LeanNotFound("no Lean here")

    monkeypatch.setattr(lilproof._lean, "find_lean", find_lean)


def source_of(theorem):
    """The program `prove` checks and records (importing the compiled header)."""
    return translate(clamp, theorem, None).source


def record_of(theorem):
    return _prove._record_path(clamp, theorem, source_of(theorem))


def proof(theorem):
    return _prove.Proof(clamp, theorem, None)


def test_prove_does_no_proof_work_at_runtime(records, monkeypatch):
    no_lean(monkeypatch)
    assert prove(clamp_at_most_hi)(clamp) is clamp  # false, yet no error until checked
    assert _prove.registered() == [proof(clamp_at_most_hi)]
    assert not list(records.iterdir())


def test_check_requires_the_requested_theorem_to_be_registered():
    prove(clamp_bounds)(clamp)
    with pytest.raises(ValueError, match="no @prove registered for clamp"):
        check(clamp, clamp_at_most_hi)


def test_no_record_if_lean_omits_the_axiom_report(records, monkeypatch):
    result = lilproof._lean.Result(0, "no report", (), None, "test")
    monkeypatch.setattr(lilproof._lean, "run", lambda *args: result)
    with pytest.raises(ProofError, match=r"Lean failed \(exit 0\)\nno report"):
        check(prove(clamp_bounds)(clamp))
    assert not list(records.iterdir())


@needs_lean
def test_a_proof_can_succeed_when_its_record_cannot_be_written(records, monkeypatch):
    path = records / "file"
    path.write_text("keep")
    monkeypatch.setenv("LILPROOF_DIR", str(path))
    check(prove(clamp_bounds)(clamp))
    assert path.read_text() == "keep"
    no_lean(monkeypatch)
    with pytest.raises(LeanNotFound, match="no recorded proof"):
        check(clamp)


@needs_lean
def test_record_notes_the_lean_version_and_is_reused_without_lean(records, monkeypatch):
    check(prove(clamp_bounds)(clamp))
    [record] = records.glob("*.lean")
    assert record == record_of(clamp_bounds)
    header, source = record.read_text().split("\n", 1)
    assert re.fullmatch(r"-- lilproof: checked with Lean \d+\.\d+\.\d+\S*", header)
    assert source == source_of(clamp_bounds)

    no_lean(monkeypatch)
    check(clamp)


def test_record_without_a_version_header_is_reused(records, monkeypatch):
    record_of(clamp_bounds).write_text(source_of(clamp_bounds))
    no_lean(monkeypatch)
    check(prove(clamp_bounds)(clamp))


@needs_lean
def test_frozen_names_the_lean_that_recorded_a_rejected_proof():
    record = record_of(clamp_at_most_hi)
    record.write_text("-- lilproof: checked with Lean 0.0.1\n" + source_of(clamp_at_most_hi))
    with pytest.raises(ProofError) as e:
        _prove.run(proof(clamp_at_most_hi), frozen=True)
    assert re.search(r": recorded with Lean 0\.0\.1; Lean \d\S* rejects it", str(e.value))
    assert e.value.counterexample is not None


@needs_lean
def test_frozen_requires_a_record():
    with pytest.raises(ProofError, match="proved, but the proof is not recorded"):
        _prove.run(proof(clamp_bounds), frozen=True)


@needs_lean
def test_failure_mentions_an_earlier_proof_recorded_by_another_lean(records):
    stem = record_of(clamp_at_most_hi).name.rsplit(".", 2)[0]
    (records / f"{stem}.0123456789abcdef.lean").write_text(
        "-- lilproof: checked with Lean 0.0.1\nan earlier proof\n"
    )
    with pytest.raises(ProofError) as e:
        check(prove(clamp_at_most_hi)(clamp))
    assert "an earlier version of this proof was recorded with Lean 0.0.1; this is Lean" in str(
        e.value
    )


@needs_lean
def test_prune_deletes_records_no_proof_used(records, monkeypatch, capsys):
    _prove.run(proof(clamp_bounds), frozen=False)
    stale = records / "test_records.clamp.renamed_theorem.0123456789abcdef.lean"
    stale.write_text("-- lilproof: checked with Lean 0.0.1\n")
    other_module = records / "another_module.f.t.0123456789abcdef.lean"
    other_module.write_text("")

    status = prove_all(
        [proof(clamp_bounds), proof(clamp_of_equal_bounds)], frozen=False, prune=True
    )

    assert status == 0
    kept = sorted([record_of(clamp_bounds), record_of(clamp_of_equal_bounds), other_module])
    assert sorted(records.glob("*.lean")) == kept
    assert f"lilproof: deleted unused record {stale}\n" in capsys.readouterr().err


@needs_lean
def test_prune_keeps_records_when_a_proof_fails(records, capsys):
    stale = records / "test_records.clamp.renamed_theorem.0123456789abcdef.lean"
    stale.write_text("")

    status = prove_all([proof(clamp_bounds), proof(clamp_at_most_hi)], frozen=False, prune=True)

    assert status == 1
    assert stale.exists()
    err = capsys.readouterr().err
    assert "clamp_at_most_hi(lo=0, hi=-1, x=0) returns False" in err
    assert "no records were pruned" in err


@needs_lean
def test_frozen_lists_records_no_proof_used(records, capsys):
    _prove.run(proof(clamp_bounds), frozen=False)
    stale = records / "test_records.clamp.renamed_theorem.0123456789abcdef.lean"
    stale.write_text("")

    assert prove_all([proof(clamp_bounds)], frozen=True, prune=False) == 0

    assert stale.exists()
    err = capsys.readouterr().err
    assert str(stale) in err
    assert str(record_of(clamp_bounds)) not in err
