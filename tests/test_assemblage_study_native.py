import pytest

from geolean.core.assemblage_study_native import MODULE, REPORT_PREFIX, render_source
from geolean.core.budget import Budget, Limits
from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError


@pytest.fixture
def study_inputs():
    originals = {}

    def add(raw):
        digest = raw_digest(raw)
        originals[digest] = raw
        return {"sha256": digest, "bytes": len(raw)}

    packet = add(b"\x00\xff")
    acquisition = add(b"acquisition")
    genealogy = add(b"genealogy")
    selection = {
        "format": "geolean-original-assemblage-study/1",
        "packet": packet,
        "evidence": [genealogy, acquisition],
        "observation_register": add(b"register"),
        "chronology": {"sha256": raw_digest(b"chronology"), "bytes": 10},
        "assay": add(b"assay"),
        "acquisitions": [{"acquisition": acquisition, "genealogy": genealogy}],
        "ancestry": add(b"ancestry"),
        "exposure": {"sources": [], "families": ['a"b\\c']},
        "references": {
            role: {"stream": add(role.encode()), "upstream": []}
            for role in ("reference", "taphonomy", "classification")
        },
    }
    selection["references"]["genealogies"] = [add(b"reference genealogy")]
    return selection, originals


def generate(selection, originals, **kwargs):
    manifest = canonical(selection)
    return render_source(manifest, raw_digest(manifest), originals, **kwargs)


def test_renderer_keeps_exact_bytes_roles_and_original_order(study_inputs):
    selection, originals = study_inputs
    source, theorem = generate(selection, originals, budget=Budget())
    assert source.startswith(f"import {MODULE}\n")
    assert "def original0 : Document := ⟨[0,255]," in source
    assert "evidence := [original1, original2]" in source
    assert "acquisitions := [⟨original2, original1⟩]" in source
    assert 'exposure := ⟨[], ["a\\"b\\\\c"]⟩' in source
    assert f'#print axioms {theorem}' in source
    assert theorem.endswith(".accepted") and REPORT_PREFIX in source
    assert generate(selection, dict(reversed(tuple(originals.items()))), budget=Budget()) == (source, theorem)


def test_independent_approval_precedes_attachment_resolution(study_inputs):
    selection, _ = study_inputs
    manifest = canonical(selection)
    with pytest.raises(VerificationError, match="ASSEMBLAGE_MANIFEST_IDENTITY"):
        render_source(manifest, raw_digest(manifest + b" "), {}, budget=Budget())


@pytest.mark.parametrize(
    ("substitute", "reason"),
    [(None, "ASSEMBLAGE_ATTACHMENT_MISSING"), (b"\xff\x00", "ASSEMBLAGE_ATTACHMENT_IDENTITY"),
     (b"shortened", "ASSEMBLAGE_ATTACHMENT_IDENTITY")],
)
def test_rejects_missing_and_altered_originals(study_inputs, substitute, reason):
    selection, originals = study_inputs
    pin = selection["packet"]["sha256"]
    if substitute is None:
        del originals[pin]
    else:
        originals[pin] = substitute
    with pytest.raises(VerificationError, match=reason):
        generate(selection, originals, budget=Budget())


def test_rejects_conflicting_length_for_reused_attachment(study_inputs):
    selection, originals = study_inputs
    genealogy = selection["acquisitions"][0]["genealogy"]
    selection["acquisitions"][0]["genealogy"] = {**genealogy, "bytes": genealogy["bytes"] + 1}
    with pytest.raises(VerificationError, match="ASSEMBLAGE_ATTACHMENT_IDENTITY"):
        generate(selection, originals, budget=Budget())


def test_invalid_role_and_unowned_refusal_fail_before_proof(study_inputs):
    selection, originals = study_inputs
    with pytest.raises(VerificationError, match="ASSEMBLAGE_REFUSAL"):
        generate(selection, originals, budget=Budget(), refusal="by rfl")
    selection["references"]["foreign_role"] = selection["references"]["reference"]
    with pytest.raises(VerificationError, match="ASSEMBLAGE_MANIFEST_FIELDS"):
        generate(selection, originals, budget=Budget())


def test_only_fixed_refusal_templates_and_bounded_output(study_inputs):
    selection, originals = study_inputs
    source, theorem = generate(selection, originals, budget=Budget(), refusal="calibration_stale")
    assert ".error (.study (.calibration (.staleSupport _ _)))" in source
    assert theorem.endswith(".refused") and REPORT_PREFIX not in source
    with pytest.raises(VerificationError, match="KERNEL_SOURCE_BYTE_LIMIT"):
        generate(selection, originals, budget=Budget(Limits(bytes=2 * len(canonical(selection)))))
