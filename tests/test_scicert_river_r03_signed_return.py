"""Exercise original commitment and observation signing bodies without SciCert execution."""

import os
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import pytest

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_river_r03_signed_return as signing
from tools import replay_scicert_river_r03_publication as runner
from tools.replay_fixed_campaign import ATTESTATION_DOMAIN
from test_scicert_river_r03_replay_runner import _request, _write_request


def _prepare_commitment(root, request_path, *, request_pin=None):
    source = Path(runner.__file__).absolute()
    result = root / "commitment-prepared"
    request_pin = request_pin or raw_digest(request_path.read_bytes())
    runner_pin = raw_digest(source.read_bytes())
    output = signing.prepare_commitment(
        request_path, request_pin, runner_path=source, runner_sha256=runner_pin,
        geolean_revision="a" * 40, approver="geolean-approver", observer="lean-observer", reviewer="release-reviewer",
        output=result,
    )
    fields = {
        "format": "scicert-river-r03-geolean-migration-commitment/1",
        "request_sha256": request_pin, "publication_trust_sha256": output["publication_trust_sha256"],
        "geolean_revision": "a" * 40, "runner_sha256": runner_pin,
        "approver": "geolean-approver", "observer": "lean-observer", "reviewer": "release-reviewer",
    }
    assert output == fields and (result / "commitment-payload.json").read_bytes() == canonical(fields)
    assert (result / "selected-request.json").read_bytes() == request_path.read_bytes()
    assert (result / "selected-runner.py").read_bytes() == source.read_bytes()
    return result, fields


def _signature(root, body, *, subject, purpose, signer, issued_at, seed, corrupt=False):
    private = Ed25519PrivateKey.from_private_bytes(bytes([seed]) * 32)
    raw = canonical(body)
    stub = {"subject": subject, "purpose": purpose, "signer_id": signer, "issued_at": issued_at}
    message = canonical({**stub, "payload_sha256": raw_digest(raw)})
    detached = private.sign(ATTESTATION_DOMAIN + message)
    if corrupt:
        detached = bytes([detached[0] ^ 1]) + detached[1:]
    envelope = {
        **stub, "payload": {"sha256": raw_digest(raw), "bytes": len(raw), "media_type": "application/json"},
        "signature": {"sha256": raw_digest(detached), "bytes": len(detached),
                      "media_type": "application/octet-stream"},
    }
    signature, attestation = root / (purpose + ".sig"), root / (purpose + ".json")
    signature.write_bytes(detached)
    attestation.write_bytes(canonical(envelope))
    return attestation, signature, private.public_key().public_bytes_raw().hex()


def _commit(root, body, *, issued_at, corrupt=False):
    return _signature(root, body, subject=body["request_sha256"], purpose="protocol-commitment",
                      signer=body["approver"], issued_at=issued_at, seed=1, corrupt=corrupt)


def _observe(root, registration, commitment, signature, key, replay):
    registered = registration / "registration.json"
    output = root / "observation-prepared"
    report = replay / "report.json"
    return signing.prepare_observation(
        registered, raw_digest(registered.read_bytes()), commitment=commitment,
        commitment_sha256=raw_digest(commitment.read_bytes()), commitment_signature=signature,
        approver_public_key=key, replay=replay, report_sha256=raw_digest(report.read_bytes()),
        started_at=20, finished_at=25, observed_at=29, output=output,
    )


def _controlled_replay(request, request_pin, replay, environment, monkeypatch, *, extra_audit=False):
    audit_log = "".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                        for name in runner.river.DECLARATIONS)
    if extra_audit:
        audit_log += "'Foreign.theorem' does not depend on any axioms\n"
    obj = b"controlled proof-object fixture"

    def compile_fixture(selected, paths, environment, driver, source, **kwargs):
        driver.with_suffix(".olean").write_bytes(obj)
        return obj, audit_log.encode()

    monkeypatch.setattr(runner, "compile_approved", compile_fixture)
    return runner.replay(request, request_pin, replay, environment)


@pytest.mark.parametrize(("change", "diagnostic"), (
    ("exact", None), ("late", "CHRONOLOGY"), ("corrupt-signature", "Invalid River R03 commitment signature"),
    ("foreign-order", "REPORT"), ("foreign-proof-object", "REPORT"), ("changed-followup", "GEOMETRY"),
    ("extra-audit", "AUDIT"),
))
def test_prepare_river_r03_keeps_only_originals_selected_by_the_commitment(tmp_path, monkeypatch, change, diagnostic):
    selected, manifest, environment = _request(tmp_path)
    request, _ = _write_request(tmp_path, selected)
    registration, body = _prepare_commitment(tmp_path, request)
    assert body["publication_trust_sha256"] == manifest["roles"]["trust_original"]
    commitment, signature, key = _commit(
        tmp_path, body, issued_at=20 if change == "late" else 15, corrupt=change == "corrupt-signature",
    )

    replay = tmp_path / "replayed"
    report = _controlled_replay(request, body["request_sha256"], replay, environment, monkeypatch,
                                extra_audit=change == "extra-audit")
    if change == "foreign-order":
        report["embedded_originals"].reverse()
        (replay / "report.json").write_bytes(canonical(report))
    if change == "foreign-proof-object":
        (replay / Path(runner.river.DRIVER).with_suffix(".olean")).write_bytes(b"foreign object")
    if change == "changed-followup":
        path = manifest["files"][manifest["roles"]["followup"]]["path"]
        (replay / path).write_bytes(b"wrong followup")
    if diagnostic:
        with pytest.raises((VerificationError, ValueError), match=diagnostic):
            _observe(tmp_path, registration, commitment, signature, key, replay)
        assert not (tmp_path / "observation-prepared").exists()
        return

    observed = _observe(tmp_path, registration, commitment, signature, key, replay)
    assert observed == {
        **body, "format": "scicert-river-r03-geolean-migration-observation/1",
        "commitment_sha256": raw_digest(commitment.read_bytes()), "report_sha256": raw_digest(canonical(report)),
        "started_at": 20, "finished_at": 25,
    }
    output = tmp_path / "observation-prepared"
    payload = canonical(observed)
    assert (output / "observation-payload.json").read_bytes() == payload
    assert decode((output / "observation-envelope-fields.json").read_bytes()) == {
        "subject": observed["report_sha256"], "purpose": "origin", "signer_id": "lean-observer", "issued_at": 29,
        "payload": {"sha256": raw_digest(payload), "bytes": len(payload), "media_type": "application/json"},
    }
    assert (output / "report.json").read_bytes() == (replay / "report.json").read_bytes()
    assert (output / "commitment-signature").read_bytes() == signature.read_bytes()
    assert not any("observation-attestation" in path.name for path in output.iterdir())


def test_prepare_river_r03_observation_from_the_retained_measured_control(tmp_path, capsys):
    path = os.environ.get("GEOLEAN_TEST_RIVER_R03_SIGNING_REPLAY")
    if not path:
        pytest.skip("Select the existing measured River R03 controlled replay")
    replay = Path(path).resolve(strict=True)
    request = replay.parent / "request.json"
    registration, body = _prepare_commitment(tmp_path, request)
    commitment, signature, key = _commit(tmp_path, body, issued_at=15)
    registered = registration / "registration.json"
    proof_file = replay / "report.json"
    output = tmp_path / "measured-prepared"
    assert signing.main([
        "prepare-observation", "--registration", str(registered),
        "--registration-sha256", raw_digest(registered.read_bytes()),
        "--commitment", str(commitment), "--commitment-sha256", raw_digest(commitment.read_bytes()),
        "--commitment-signature", str(signature), "--approver-public-key", key, "--replay", str(replay),
        "--report-sha256", raw_digest(proof_file.read_bytes()),
        "--started-at", "20", "--finished-at", "25", "--observed-at", "29", "--output", str(output),
    ]) == 0
    payload = (output / "observation-payload.json").read_bytes()
    assert decode(payload)["report_sha256"] == raw_digest(proof_file.read_bytes())
    assert capsys.readouterr().out.strip() == raw_digest(payload)
    proof = decode((replay / "report.json").read_bytes())
    assert proof["comparison_status"] == "OPEN" and proof["kernel_checked"] is True


def _detached_inputs(root, replay, *, change=None):
    request = replay.parent / "request.json"
    registration, body = _prepare_commitment(root, request)
    commitment, signature, approver = _commit(root, body, issued_at=15)
    observed = _observe(root, registration, commitment, signature, approver, replay)
    observation_directory = root / "observation-prepared"
    signed = dict(observed, finished_at=24) if change == "foreign-observer-body" else observed
    issued_at = {"premature-observer": 24, "changed-observer-time": 30}.get(change, 29)
    observation, observation_signature, observer = _signature(
        root, signed, subject=observed["report_sha256"], purpose="origin", signer=observed["observer"],
        issued_at=issued_at, seed=1 if change == "observer-alias" else 2,
    )
    return observed, {
        "observation_directory": observation_directory,
        "registration_sha256": raw_digest((registration / "registration.json").read_bytes()),
        "observation_payload_sha256": raw_digest((observation_directory / "observation-payload.json").read_bytes()),
        "observation": observation, "observation_sha256": raw_digest(observation.read_bytes()),
        "observation_signature": observation_signature, "approver_public_key": approver, "observer_public_key": observer,
    }


@pytest.fixture
def measured_replay():
    path = os.environ.get("GEOLEAN_TEST_RIVER_R03_SIGNING_REPLAY")
    if not path:
        pytest.skip("Select the existing measured River R03 controlled replay")
    return Path(path).resolve(strict=True)


@pytest.fixture
def controlled_review_replay(tmp_path, monkeypatch):
    root = tmp_path / "selected"
    root.mkdir()
    selected, _, environment = _request(root)
    request, request_pin = _write_request(root, selected)
    replay = root / "replayed"
    _controlled_replay(request, request_pin, replay, environment, monkeypatch)
    return replay


def _complete_review(root, observed, inputs, *, change=None):
    output = root / "review-prepared"
    review_body = signing.prepare_review(**inputs, reviewed_at=32, output=output)
    expected = {**observed, "format": "scicert-river-r03-geolean-migration-review/1",
                "observation_sha256": inputs["observation_sha256"]}
    assert (output / "review-payload.json").read_bytes() == canonical(expected)
    assert review_body == expected
    signed = (dict(review_body, observation_sha256=raw_digest(b"another observation"))
              if change == "swapped-observer" else review_body)
    attestation, signature, reviewer = _signature(
        root, signed, subject=review_body["report_sha256"], purpose="review", signer=review_body["reviewer"],
        issued_at=28 if change == "premature-review" else 32, seed=2 if change == "reviewer-alias" else 3,
        corrupt=change == "corrupt-review",
    )
    return review_body, {
        **inputs, "review_directory": output, "review_payload_sha256": raw_digest(canonical(review_body)),
        "review": attestation, "review_sha256": raw_digest(attestation.read_bytes()), "review_signature": signature,
        "reviewer_public_key": reviewer, "evaluation_time": 33, "output": root / "assembled",
    }


def test_assemble_return_preserves_exact_signed_river_migration_originals(tmp_path, measured_replay, capsys):
    observed, inputs = _detached_inputs(tmp_path, measured_replay)
    review_body, selection_inputs = _complete_review(tmp_path, observed, inputs)
    review_draft = decode((selection_inputs["review_directory"] / "review-envelope-fields.json").read_bytes())
    assert review_draft == {
        "subject": observed["report_sha256"], "purpose": "review", "signer_id": observed["reviewer"], "issued_at": 32,
        "payload": {"sha256": selection_inputs["review_payload_sha256"], "bytes": len(canonical(review_body)),
                    "media_type": "application/json"},
    }

    argv = ["assemble-return"]
    for name, value in selection_inputs.items():
        argv.extend(("--" + name.replace("_", "-"), str(value)))
    assert signing.main(argv) == 0
    selection_raw = (selection_inputs["output"] / "return-selection.json").read_bytes()
    expected = {**review_body, "format": "scicert-river-r03-geolean-migration-return-selection/1",
                "review_sha256": selection_inputs["review_sha256"]}
    assert selection_raw == canonical(expected)
    assert capsys.readouterr().out.strip() == raw_digest(selection_raw)
    output = selection_inputs["output"]
    assert (output / "report.json").read_bytes() == (measured_replay / "report.json").read_bytes()
    files = {
        "commitment-attestation.json": inputs["observation_directory"] / "commitment-attestation.json",
        "commitment-signature": inputs["observation_directory"] / "commitment-signature",
        "commitment-payload.json": tmp_path / "commitment-prepared" / "commitment-payload.json",
        "observation-attestation.json": inputs["observation"],
        "observation-payload.json": inputs["observation_directory"] / "observation-payload.json",
        "observation-signature": inputs["observation_signature"],
        "review-attestation.json": selection_inputs["review"],
        "review-payload.json": selection_inputs["review_directory"] / "review-payload.json",
        "review-signature": selection_inputs["review_signature"],
    }
    for name, original in files.items():
        assert (output / name).read_bytes() == original.read_bytes()


@pytest.mark.parametrize(("change", "diagnostic"), (
    ("foreign-observer-body", "River R03 observation attestation payload"),
    ("premature-observer", "CHRONOLOGY"), ("changed-observer-time", "DRAFT"), ("observer-alias", "SIGNER_ALIAS"),
))
def test_prepare_review_rejects_rebound_river_observer(tmp_path, controlled_review_replay, change, diagnostic):
    _, inputs = _detached_inputs(tmp_path, controlled_review_replay, change=change)
    output = tmp_path / "refused-review"
    with pytest.raises(VerificationError, match=diagnostic):
        signing.prepare_review(**inputs, reviewed_at=32, output=output)
    assert not output.exists()


@pytest.mark.parametrize(("change", "diagnostic"), (
    ("swapped-observer", "River R03 review attestation payload"),
    ("premature-review", "CHRONOLOGY"), ("corrupt-review", "Invalid River R03 review signature"),
    ("reviewer-alias", "SIGNER_ALIAS"),
))
def test_assemble_return_refuses_wrong_river_review_signature(tmp_path, controlled_review_replay, change, diagnostic):
    observed, inputs = _detached_inputs(tmp_path, controlled_review_replay)
    _, options = _complete_review(tmp_path, observed, inputs, change=change)
    with pytest.raises((VerificationError, ValueError), match=diagnostic):
        signing.assemble_return(**options)
    assert not options["output"].exists()
