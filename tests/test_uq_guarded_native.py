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
    assert "selected_sound selected_scope" in source
    failure, _, failure_scope = uq_guarded_native.render_source(
        profile, originals, pin, budget=Budget(), refusal=True,
    )
    assert failure_scope is None
    assert "theorem refused : selected.isNone = true" in failure
