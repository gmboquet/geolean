"""Check staging against controlled River R03 originals with a host-approved roster."""

from pathlib import Path

import pytest

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_river_r03_publication as river


_FIXTURE = Path(__file__).parent / "fixtures/river_r03_migration_originals"


def controlled_publication(root, *, change=None):
    path = root / "inputs" / river.MANIFEST
    objects = path.parent / "objects"
    objects.mkdir(parents=True)
    contents = {}

    def original(body):
        pin = raw_digest(body)
        contents[pin] = body
        return pin

    report = decode((_FIXTURE / "publication.json").read_bytes())
    if change == "shared-candidate-source":
        report["candidate"]["source_digest"] = report["candidate"]["build_digest"]
    if change == "aliased-registry":
        report["candidate"]["registry_digest"] = report["candidate"]["build_digest"]
    roles = {role: original((_FIXTURE / (role + ".json")).read_bytes()) for role in ("chart", "baseline", "forecast")}
    for role in ("review_selection", "trust_original", "protocol"):
        roles[role] = original(canonical({"controlled_original_role": role}))
    selected_candidate = dict(report["candidate"])
    if change == "foreign-formal-candidate":
        selected_candidate["source_digest"] = raw_digest(b"another formal request candidate")
    bound = ("bound-formal-candidate", "foreign-formal-candidate", "shared-candidate-source")
    original_candidate = selected_candidate if change in bound else None
    formal = {
        "format": "scicert-formal-proof-request/1", "case": "RIVER_FORMATION", "interface": "PILOT-RIVER_FORMATION-R03",
        "task_id": "PROOF-REQUEST-PILOT-RIVER_FORMATION-R03", "regime_cell": "bank_migration_avulsion_capture",
        "requested_handoff": river.HANDOFF, "scicert_intake_task": "GEOLEAN-IN-PILOT-RIVER_FORMATION-R03",
        "scope": {"installed_candidate": original_candidate},
    }
    if change == "foreign-formal-task":
        formal["task_id"] = "PROOF-REQUEST-PILOT-RIVER_FORMATION-R04"
    roles["formal_request"] = original(canonical(formal))
    archive = b"Controlled binary survey\x00\xff"
    roles["survey_archive"] = original(archive)
    report["survey_archive"].update(archive_sha256=roles["survey_archive"], archive_bytes=len(archive))
    report.update(protocol_sha256=roles["protocol"], selection_sha256=roles["review_selection"])
    for signer, receipt in report["attestations"].items():
        for field in ("attestation_sha256", "payload_sha256", "signature_sha256"):
            # These controlled values stand in for material already checked by an independent host.
            receipt[field] = original(f"Original fixture {signer} {field}".encode("ascii"))
    origins = [roles["survey_archive"]]
    followup = decode((_FIXTURE / "followup.json").read_bytes())
    centerlines = b"different projection" if change == "foreign-centerlines" else canonical(followup["lines_m"])
    report["survey_archive"]["centerlines_sha256"] = raw_digest(centerlines)
    roles["followup"] = original(canonical(dict(followup, origin_sha256s=origins)))
    request = decode((_FIXTURE / "request.json").read_bytes())
    roles["migration_request"] = original(canonical(dict(request, followup=roles["followup"], reserved_origin_sha256s=origins)))
    comparison = report["comparison"]
    comparison["request_sha256"] = roles["migration_request"]
    comparison["originals"]["followup"] = roles["followup"]
    comparison["origin_sha256s"]["followup"] = origins
    roles["authenticated_review"] = original(canonical(report))
    ordered = [roles[key] for key in ("migration_request", "chart", "baseline", "forecast", "followup")]
    manifest = {
        "format": river.PUBLICATION, "status": "AUTHENTICATED_MIGRATION_ORIGINALS_PREPARED",
        "regime": "bank_migration_avulsion_capture", "formal_request_task": "PROOF-REQUEST-PILOT-RIVER_FORMATION-R03",
        "formal_handoff": river.HANDOFF, "formal_intake": "GEOLEAN-IN-PILOT-RIVER_FORMATION-R03",
        "candidate": report["candidate"], "trust_snapshot_sha256": report["trust_snapshot_sha256"],
        "comparison_status": "ADVERSE" if change == "status" else "OPEN", "prospective": True,
        "roles": roles, "ordered_geometry": ordered, "attestations": report["attestations"],
        "survey_archive_projection": report["survey_archive"], "comparison_provider": report["comparison_provider"],
        "native_proof_established": False, "topology_qualification_established": False,
        "field_qualification_established": False,
        "formal_request_candidate_bound": original_candidate is not None or change == "false-bound-flag",
        "files": {pin: {"path": "objects/" + pin[7:], "sha256": pin, "bytes": len(body)} for pin, body in contents.items()},
    }
    raw = canonical(manifest)
    path.write_bytes(raw)
    for pin, body in contents.items():
        (objects / pin[7:]).write_bytes(body)
    if change == "archive":
        (objects / roles["survey_archive"][7:]).write_bytes(archive[::-1])
    elif change == "extra-file":
        (objects / "unexpected").write_bytes(b"new")
    candidate = dict(report["candidate"])
    if change == "candidate":
        candidate["source_digest"] = raw_digest(b"another independent candidate")
    approval = {
        "format": river.APPROVAL, "publication_sha256": raw_digest(raw), "candidate": candidate,
        "trust_snapshot": report["trust_snapshot_sha256"], "review_selection": roles["review_selection"],
        "formal_request": roles["formal_request"], "authenticated_review": roles["authenticated_review"],
        "unavailable": [roles["survey_archive"]] if change == "withdrawn" else [],
    }
    approval_path = root / "independently-approved.json"
    approval_raw = canonical(approval)
    approval_path.write_bytes(approval_raw)
    return path, approval_path, raw_digest(approval_raw), manifest


@pytest.mark.parametrize("change", (None, "bound-formal-candidate", "shared-candidate-source"))
def test_stage_river_migration_keeps_exact_selected_review_and_original_order(tmp_path, change):
    path, approval, pin, manifest = controlled_publication(tmp_path, change=change)
    output = tmp_path / "prepared"
    receipt = river.stage_publication(path, approval, pin, output)
    assert receipt["embedded_originals"] == manifest["ordered_geometry"] + [manifest["roles"]["authenticated_review"]]
    assert receipt["comparison_status"] == "OPEN" and receipt["kernel_checked"] is False
    assert receipt["formal_request_candidate_bound"] is (change is not None)
    if change == "shared-candidate-source":
        assert receipt["candidate"]["source_digest"] == receipt["candidate"]["build_digest"]
    assert receipt["custody_reauthenticated"] is receipt["topology_qualification_established"] is False
    assert receipt["originals"] == manifest["files"]
    assert receipt["staged_originals"].keys() == set(receipt["embedded_originals"])
    for original in receipt["embedded_originals"]:
        name = manifest["files"][original]["path"]
        assert (output / name).read_bytes() == (path.parent / name).read_bytes()
    assert set(entry.name for entry in (output / "objects").iterdir()) == {pin[7:] for pin in receipt["embedded_originals"]}
    source = (output / river.DRIVER).read_bytes()
    assert raw_digest(source) == receipt["proof_source"]["sha256"]
    assert b'comparisonStatus = some "OPEN"' in source and b"decide +kernel" in source
    assert river.stage_publication(path, approval, pin, tmp_path / "second") == receipt


@pytest.mark.parametrize(("change", "diagnostic"), (
    ("archive", "FILES"), ("extra-file", "FILES"), ("candidate", "MANIFEST"),
    ("status", "REVIEW"), ("withdrawn", "MANIFEST_ROLES"),
    ("foreign-formal-task", "FORMAL_REQUEST"), ("false-bound-flag", "FORMAL_CANDIDATE"),
    ("foreign-formal-candidate", "FORMAL_CANDIDATE"), ("foreign-centerlines", "CENTERLINES"),
    ("aliased-registry", "APPROVAL"),
))
def test_stage_river_migration_rejects_changed_material_and_scope(tmp_path, change, diagnostic):
    path, approval, pin, _ = controlled_publication(tmp_path, change=change)
    output = tmp_path / "refused"
    with pytest.raises(VerificationError, match="RIVER_R03_PUBLICATION_" + diagnostic):
        river.stage_publication(path, approval, pin, output)
    assert not output.exists()
