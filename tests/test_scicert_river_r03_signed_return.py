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


def _commit(root, body, *, issued_at, corrupt=False):
    private = Ed25519PrivateKey.from_private_bytes(bytes(range(32)))
    raw = canonical(body)
    stub = {"subject": body["request_sha256"], "purpose": "protocol-commitment", "signer_id": body["approver"],
            "issued_at": issued_at}
    message = canonical({**stub, "payload_sha256": raw_digest(raw)})
    detached = private.sign(ATTESTATION_DOMAIN + message)
    if corrupt:
        detached = bytes([detached[0] ^ 1]) + detached[1:]
    envelope = {
        **stub, "payload": {"sha256": raw_digest(raw), "bytes": len(raw), "media_type": "application/json"},
        "signature": {"sha256": raw_digest(detached), "bytes": len(detached),
                      "media_type": "application/octet-stream"},
    }
    signature, commitment = root / "approver.sig", root / "approved-original.json"
    signature.write_bytes(detached)
    commitment.write_bytes(canonical(envelope))
    return commitment, signature, private.public_key().public_bytes_raw().hex()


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

    audit_log = "".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                        for name in runner.river.DECLARATIONS)
    if change == "extra-audit":
        audit_log += "'Foreign.theorem' does not depend on any axioms\n"
    obj = b"controlled proof-object fixture"

    def compile_fixture(selected, paths, environment, driver, source, **kwargs):
        driver.with_suffix(".olean").write_bytes(obj)
        return obj, audit_log.encode()

    monkeypatch.setattr(runner, "compile_approved", compile_fixture)
    replay = tmp_path / "replayed"
    report = runner.replay(request, body["request_sha256"], replay, environment)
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
