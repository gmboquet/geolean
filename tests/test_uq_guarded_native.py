from pathlib import Path

import pytest

from geolean.core import uq_guarded_native
from geolean.core.budget import Budget
from geolean.core.codec import raw_digest
from geolean.core.errors import VerificationError
from tools.replay_uq_guards import cases


def test_original_request_pin_precedes_guarded_proof_generation():
    _, profile, originals, _ = cases()[0]
    expected = raw_digest(originals["request"])
    changed = {**originals, "request": originals["request"] + b"\n"}
    with pytest.raises(VerificationError, match="UQ_REQUEST_IDENTITY"):
        uq_guarded_native.render_source(profile, changed, expected, budget=Budget())


def test_guarded_receipt_names_exact_scope_and_selected_profile():
    _, profile, originals, _ = cases()[2]
    pin = raw_digest(originals["request"])
    source, measured, scope = uq_guarded_native.render_source(profile, originals, pin, budget=Budget())
    assert "replay .globalMomentBound originals" in source
    assert measured == {role: raw_digest(raw) for role, raw in originals.items()}
    assert scope["law"]["model_premises"] == ["unit-support", "first-moment-one-half"]
    assert scope["evidence"]["assumptions"] == ["global-quadratic-residual-reference"]
    assert "selected_scope_authority selected_scope" in source
    assert "c.declaredLaw.sourceDigest = originals.lawDigest ∧ c.surrogate.Resolved" in source
    assert "theorem certified : ∃ c, selected = some c ∧ c.scope = scope ∧ c.Claim" in source
    failure, _, failure_scope = uq_guarded_native.render_source(
        profile, originals, pin, budget=Budget(), refusal=True,
    )
    assert failure_scope is None
    assert "theorem refused : selected.isNone = true" in failure


def _partitioned_originals():
    fixture = Path(__file__).parent / "fixtures/partitioned_dual"
    originals = {role: (fixture / "attained" / f"{role}.json").read_bytes()
                 for role in uq_guarded_native.PARTITIONED_ROLES}
    candidate = (fixture / "original/candidate.json").read_bytes()
    return originals, {"sha256": raw_digest(candidate), "bytes": len(candidate)}


def test_partitioned_guard_embeds_independent_candidate_and_all_originals():
    originals, candidate = _partitioned_originals()
    request_pin = raw_digest(originals["request"])
    source, measured = uq_guarded_native.render_partitioned_source(originals, request_pin, candidate, budget=Budget())
    assert measured == {role: {"sha256": raw_digest(data), "bytes": len(data)} for role, data in originals.items()}
    assert candidate["sha256"] in source
    assert "import GeoLean.UQ.PartitionedDualGuard" in source
    assert "selected_claim accepted" in source

    source, _ = uq_guarded_native.render_partitioned_source(
        originals, request_pin, candidate, budget=Budget(), refusal="invalidDual",
    )
    assert "theorem refused : selected = .error .invalidDual" in source
    assert "theorem certified" not in source


def test_partitioned_guard_rejects_missing_role_stale_request_and_invalid_proof_parameters():
    originals, candidate = _partitioned_originals()
    request_pin = raw_digest(originals["request"])
    render = uq_guarded_native.render_partitioned_source
    incomplete = {role: raw for role, raw in originals.items() if role != "witness"}
    with pytest.raises(VerificationError, match="UQ_ORIGINAL_ROLES"):
        render(incomplete, request_pin, candidate, budget=Budget())
    changed = {**originals, "request": originals["request"] + b"\n"}
    with pytest.raises(VerificationError, match="UQ_REQUEST_IDENTITY"):
        render(changed, request_pin, candidate, budget=Budget())
    with pytest.raises(VerificationError, match="UQ_CANDIDATE_IDENTITY"):
        render(originals, request_pin, {**candidate, "bytes": True}, budget=Budget())
    with pytest.raises(VerificationError, match="UQ_REFUSAL_CODE"):
        render(originals, request_pin, candidate, budget=Budget(), refusal="incorrect")
