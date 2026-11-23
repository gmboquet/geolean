import pytest

from geolean.core import shared_study_native
from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from test_e2e_forward_native import candidate, read
from test_shared_age_inverse_native import candidate_files, request_files


@pytest.fixture
def shared_study(candidate, request_files):
    forward, selected_forward = read(candidate)
    (path, inverse, request_pin), proof_request = request_files

    def replace(role, raw):
        entry = inverse["files"][role]
        (path.parent / entry["path"]).write_bytes(raw)
        entry["sha256"] = raw_digest(raw)

    def inverse_json(role):
        return decode((path.parent / inverse["files"][role]["path"]).read_bytes())

    protocol = decode(forward["execution"])["identity"]["digest"]
    replace("protocol", forward["execution"])
    context = inverse_json("observation_context")
    context["protocol"] = {"identity": protocol, "source_sha256": raw_digest(forward["execution"])}
    replace("observation_context", canonical(context))
    identification = inverse_json("identification")
    identification["protocol_digest"] = protocol
    replace("identification", canonical(identification))
    report = inverse_json("inverse_report")
    report["protocol_digest"] = protocol
    report["identification_sha256"] = raw_digest(canonical(identification))
    replace("inverse_report", canonical(report))
    inverse["exact_discrete_output"] = selected_forward["requested_fem_bounds"]["discreteOutput"]

    raw = canonical(inverse)
    path.write_bytes(raw)
    return (
        (path, raw_digest(raw), request_pin, forward, selected_forward["custody"],
         selected_forward["requested_fem_bounds"]),
        proof_request,
    )


def test_combined_goal_uses_the_identification_original_and_both_replays(shared_study):
    originals, request = shared_study
    source, measured = shared_study_native.render_source(*originals, budget=Budget(), proof_request=request)
    assert source.startswith("import GeoLean.Historical.SharedStudyIdentification\n")
    assert "SharedAgeCandidateInput.identificationBytes⟩" in source
    assert "def identificationBytes : List UInt8" in source
    assert "theorem sameFEMBounds" in source
    assert "exact ⟨checked, found, replay_sound found⟩" in source
    assert measured["forward"]["execution"] == measured["inverse"]["protocol"]
    assert measured["forward"]["request"] == measured["inverse"]["fem_request"]


def test_combined_goal_requires_identical_original_request_bytes(shared_study):
    originals, request = shared_study
    path, inventory_pin, request_pin, forward, custody, bounds = originals
    changed = {**forward, "request": forward["request"] + b"\n"}
    changed_inputs = (path, inventory_pin, request_pin, changed, custody, bounds)
    with pytest.raises(VerificationError) as failure:
        shared_study_native.render_source(*changed_inputs, budget=Budget(), proof_request=request)
    assert failure.value.code == "IDENTIFICATION_SHARED_ORIGINALS"

    source, measured = shared_study_native.render_source(
        *changed_inputs, budget=Budget(), proof_request=request, refusal=True,
    )
    assert "theorem refused : result = none := mismatched_originals_refused differentOriginals" in source
    assert "theorem certified" not in source
    assert measured["forward"]["request"] != measured["inverse"]["fem_request"]


def test_combined_goal_does_not_generate_refusal_from_a_matched_study(shared_study):
    originals, request = shared_study
    with pytest.raises(VerificationError) as failure:
        shared_study_native.render_source(*originals, budget=Budget(), proof_request=request, refusal=True)
    assert failure.value.code == "IDENTIFICATION_SHARED_ORIGINALS"


def test_combined_goal_requires_the_independently_selected_identification(shared_study):
    originals, request = shared_study
    with pytest.raises(VerificationError) as failure:
        shared_study_native.render_source(
            *originals, budget=Budget(), proof_request=request, expected_identification=raw_digest(b"other study"),
        )
    assert failure.value.code == "IDENTIFICATION_ORIGINAL_DIGEST"
