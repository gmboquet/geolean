"""Controlled staging checks for a selected River R04 publication."""

from pathlib import Path

import pytest

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_river_r04_publication as river


_FIXTURES = Path(__file__).resolve().parent / "fixtures"
_PUBLICATION = _FIXTURES / "river_formation_r04_publication"
_MATERIALS = {
    "publication_selection": _PUBLICATION / "publication-selection.json",
    "proof_request": _PUBLICATION / "registered-proof-request.json",
    "projection_source": _PUBLICATION / "projection-source.py",
    "relief_request": _PUBLICATION / "signed-request.json",
    "clock": _FIXTURES / "river_formation_r04_relief/clock.json",
    "history": _PUBLICATION / "signed-history.json",
    "accelerated_candidate": _PUBLICATION / "signed-candidate.json",
    "relief_report": _PUBLICATION / "signed-report.json",
}


def selected_archive(root, *, unavailable=()):
    publication = root / "input" / river.MANIFEST
    objects = publication.parent / "objects"
    objects.mkdir(parents=True)
    raw = (_PUBLICATION / "publication.json").read_bytes()
    manifest = decode(raw)
    publication.write_bytes(raw)
    contents = {raw_digest(body): body for path in _MATERIALS.values() if (body := path.read_bytes())}
    for ref in manifest["files"].values():
        (publication.parent / ref["path"]).write_bytes(contents[ref["sha256"]])
    selection = canonical({
        "format": river.APPROVAL,
        "publication_sha256": raw_digest(raw),
        "selection_sha256": manifest["roles"]["publication_selection"],
        "proof_request_sha256": manifest["roles"]["proof_request"],
        "candidate": manifest["candidate"], "trust_snapshot": manifest["trust_snapshot"],
        "unavailable": list(unavailable),
    })
    approval = root / "approved.json"
    approval.write_bytes(selection)
    return publication, approval, raw_digest(selection), contents


def test_river_r04_staging_copies_exact_inputs_in_a_deterministic_driver(tmp_path):
    publication, approval, pin, contents = selected_archive(tmp_path)
    output = tmp_path / "prepared"
    prepared = river.stage_publication(publication, approval, pin, output)
    assert (output / river.MANIFEST).read_bytes() == publication.read_bytes()
    assert set(path.name for path in (output / "objects").iterdir()) == {pin[7:] for pin in contents}
    for pin, material in contents.items():
        assert (output / "objects" / pin[7:]).read_bytes() == material
    driver = (output / river.DRIVER).read_bytes()
    assert prepared["proof_source"]["sha256"] == raw_digest(driver)
    assert b"= some .openBound" in driver and b"decide +kernel" in driver
    assert prepared["kernel_checked"] is prepared["witness_authority_established"] is False
    second = tmp_path / "other"
    assert river.stage_publication(publication, approval, raw_digest(approval.read_bytes()), second) == prepared
    assert (second / river.DRIVER).read_bytes() == driver


@pytest.mark.parametrize("change", ["withdrawn", "contents", "tampered"])
def test_river_r04_staging_rejects_unapproved_objects_before_delivery(tmp_path, change):
    history = raw_digest(_MATERIALS["history"].read_bytes())
    unavailable = [history] if change == "withdrawn" else []
    publication, approval, pin, _ = selected_archive(tmp_path, unavailable=unavailable)
    objects = publication.parent / "objects"
    if change == "contents":
        (objects / "unexpected.json").write_bytes(b"{}")
    if change == "tampered":
        original = objects / history[7:]
        prior = original.read_bytes()
        original.write_bytes(prior[:-1] + b"]")
    output = tmp_path / "rejected"
    with pytest.raises(VerificationError, match=(
        "RIVER_R04_PUBLICATION_MANIFEST_ROLE" if change == "withdrawn" else "RIVER_R04_PUBLICATION_FILES"
    )):
        river.stage_publication(publication, approval, pin, output)
    assert not output.exists()
