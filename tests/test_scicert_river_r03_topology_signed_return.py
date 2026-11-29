"""Check the detached topology return using controlled independent signing keys."""

import os
from pathlib import Path
import shutil

import pytest

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from test_scicert_river_r03_signed_return import _signature
from tools import prepare_scicert_river_r03_topology_signed_return as signing
from tools import replay_scicert_river_r03_topology_publication as runner


@pytest.fixture
def measured_replay():
    path = os.environ.get("GEOLEAN_TEST_RIVER_R03_TOPOLOGY_SIGNING_REPLAY")
    if not path:
        pytest.skip("Select the retained measured topology replay")
    return Path(path).resolve(strict=True)


def _pin(path):
    return raw_digest(path.read_bytes())


def _commit_inputs(root, replay, *, migration_wire=False):
    request = replay.parent / "request.json"
    source = Path(runner.__file__).absolute()
    registration = root / "commitment"
    commitment = signing.prepare_commitment(
        request, _pin(request), runner_path=source, runner_sha256=_pin(source), geolean_revision="a" * 40,
        approver="topology-approver", observer="topology-observer", reviewer="topology-reviewer", output=registration,
    )
    manifest = decode((replay / runner.topology.MANIFEST).read_bytes())
    registered = {
        "request_sha256": _pin(request), "publication_trust_sha256": manifest["roles"]["trust_original"],
        "geolean_revision": "a" * 40, "runner_sha256": _pin(source),
        "approver": "topology-approver", "observer": "topology-observer", "reviewer": "topology-reviewer",
    }
    assert commitment == {"format": "scicert-river-r03-geolean-topology-commitment/1", **registered}
    assert (registration / "commitment-payload.json").read_bytes() == canonical(commitment)
    assert (registration / "selected-request.json").read_bytes() == request.read_bytes()
    assert (registration / "selected-runner.py").read_bytes() == source.read_bytes()
    payload = (dict(commitment, format="scicert-river-r03-geolean-migration-commitment/1")
               if migration_wire else commitment)
    attestation, signature, approver_key = _signature(
        root, payload, subject=registered["request_sha256"], purpose="protocol-commitment",
        signer=registered["approver"], issued_at=15, seed=5,
    )
    registered_path = registration / "registration.json"
    return registered, {
        "registration": registered_path, "registration_sha256": _pin(registered_path),
        "commitment": attestation, "commitment_sha256": _pin(attestation), "commitment_signature": signature,
        "approver_public_key": approver_key, "replay": replay, "report_sha256": _pin(replay / "report.json"),
        "started_at": 20, "finished_at": 25, "observed_at": 29, "output": root / "observation",
    }


def _observe_and_prepare_review(root, replay, *, change=None):
    registered, inputs = _commit_inputs(root, replay)
    observed = signing.prepare_observation(**inputs)
    expected = {
        "format": "scicert-river-r03-geolean-topology-observation/1", **registered,
        "commitment_sha256": inputs["commitment_sha256"], "report_sha256": inputs["report_sha256"],
        "started_at": 20, "finished_at": 25,
    }
    assert observed == expected
    recorded = inputs["output"] / "observation-payload.json"
    assert recorded.read_bytes() == canonical(expected)
    signed = dict(observed, report_sha256=raw_digest(b"foreign report")) if change == "foreign-observation" else observed
    envelope, signature, observer_key = _signature(
        root, signed, subject=observed["report_sha256"], purpose="origin", signer=observed["observer"],
        issued_at=29, seed=5 if change == "observer-alias" else 6,
    )
    review_inputs = {
        "observation_directory": inputs["output"], "registration_sha256": inputs["registration_sha256"],
        "observation_payload_sha256": _pin(recorded), "observation": envelope, "observation_sha256": _pin(envelope),
        "observation_signature": signature, "approver_public_key": inputs["approver_public_key"],
        "observer_public_key": observer_key,
    }
    review = root / "reviewed"
    body = signing.prepare_review(**review_inputs, reviewed_at=31, output=review)
    assert body == {**observed, "format": "scicert-river-r03-geolean-topology-review/1",
                    "observation_sha256": _pin(envelope)}
    assert (review / "review-payload.json").read_bytes() == canonical(body)
    return body, review_inputs, review


@pytest.mark.parametrize("change", (None, "reviewer-alias", "foreign-review"))
def test_topology_signed_return_uses_exact_original_review_wire(tmp_path, measured_replay, capsys, change):
    body, inputs, review = _observe_and_prepare_review(tmp_path, measured_replay)
    assert decode((review / "review-envelope-fields.json").read_bytes()) == {
        "subject": body["report_sha256"], "purpose": "review", "signer_id": body["reviewer"], "issued_at": 31,
        "payload": {"sha256": _pin(review / "review-payload.json"), "bytes": len(canonical(body)),
                    "media_type": "application/json"},
    }
    signed = dict(body, observation_sha256=raw_digest(b"foreign observation")) if change == "foreign-review" else body
    envelope, signature, reviewer_key = _signature(
        tmp_path, signed, subject=body["report_sha256"], purpose="review", signer=body["reviewer"],
        issued_at=31, seed=6 if change == "reviewer-alias" else 7,
    )
    output = tmp_path / "signed-return"
    options = {
        **inputs, "review_directory": review, "review_payload_sha256": _pin(review / "review-payload.json"),
        "review": envelope, "review_sha256": _pin(envelope), "review_signature": signature,
        "reviewer_public_key": reviewer_key, "evaluation_time": 32, "output": output,
    }
    if change:
        diagnostic = "SIGNER_ALIAS" if change == "reviewer-alias" else "review attestation payload"
        with pytest.raises(VerificationError, match=diagnostic):
            signing.assemble_return(**options)
        assert not output.exists()
        return

    command = ["assemble-return"]
    for name, value in options.items():
        command.extend(("--" + name.replace("_", "-"), str(value)))
    assert signing.main(command) == 0
    result = output / "return-selection.json"
    expected = {**body, "format": "scicert-river-r03-geolean-topology-return-selection/1",
                "review_sha256": _pin(envelope)}
    assert result.read_bytes() == canonical(expected)
    assert capsys.readouterr().out.strip() == _pin(result)
    assert (output / "report.json").read_bytes() == (measured_replay / "report.json").read_bytes()
    originals = {
        "commitment-attestation.json": inputs["observation_directory"] / "commitment-attestation.json",
        "commitment-signature": inputs["observation_directory"] / "commitment-signature",
        "commitment-payload.json": tmp_path / "commitment" / "commitment-payload.json",
        "observation-attestation.json": inputs["observation"],
        "observation-payload.json": inputs["observation_directory"] / "observation-payload.json",
        "observation-signature": inputs["observation_signature"],
        "review-attestation.json": envelope, "review-payload.json": review / "review-payload.json",
        "review-signature": signature,
    }
    for name, original in originals.items():
        assert (output / name).read_bytes() == original.read_bytes()


@pytest.mark.parametrize(("change", "diagnostic"), (
    ("changed-sidecar", "BINARY_CHANGED"), ("widened-scope", "TOPOLOGY_SIGNING_REPORT"),
    ("migration-commitment", "commitment attestation payload"),
))
def test_topology_observer_refuses_changed_replay_before_preparing_statement(
    tmp_path, measured_replay, change, diagnostic,
):
    registered, options = _commit_inputs(tmp_path, measured_replay, migration_wire=change == "migration-commitment")
    if change != "migration-commitment":
        copy = tmp_path / "changed-replay"
        shutil.copytree(measured_replay, copy)
        report_path = copy / "report.json"
        report = decode(report_path.read_bytes())
        if change == "changed-sidecar":
            sidecar = copy / next(iter(report["binary_encodings"].values()))["path"]
            sidecar.write_bytes(sidecar.read_bytes()[::-1])
        else:
            report["field_qualification_established"] = True
            report_path.write_bytes(canonical(report))
        options.update(replay=copy, report_sha256=_pin(report_path))
        with pytest.raises(VerificationError, match=diagnostic):
            signing._check_replay(copy, options["report_sha256"], registered)
    with pytest.raises(VerificationError, match=diagnostic):
        signing.prepare_observation(**options)
    assert not options["output"].exists()


@pytest.mark.parametrize(("change", "diagnostic"), (
    ("foreign-observation", "observation attestation payload"),
    ("observer-alias", "SIGNER_ALIAS"),
))
def test_topology_reviewer_rejects_rebound_observation(tmp_path, measured_replay, change, diagnostic):
    with pytest.raises(VerificationError, match=diagnostic):
        _observe_and_prepare_review(tmp_path, measured_replay, change=change)
    assert not (tmp_path / "reviewed").exists()
