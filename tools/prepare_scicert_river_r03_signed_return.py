#!/usr/bin/env python3
"""Prepare and assemble detached River R03 replay signing material."""

import argparse
from collections import Counter
from contextlib import suppress
from dataclasses import dataclass
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_audit import audit
from tools import prepare_scicert_river_r03_publication as river
from tools import replay_scicert_river_r03_publication as runner
from tools.approved_publication_replay import _MAX_LOG, _MAX_PROOF, read_original
from tools.replay_fixed_campaign import verify_signature


REGISTRATION = "geolean-river-r03-migration-unsigned-registration/1"
COMMITMENT = "scicert-river-r03-geolean-migration-commitment/1"
OBSERVATION = "scicert-river-r03-geolean-migration-observation/1"
REVIEW = "scicert-river-r03-geolean-migration-review/1"
SELECTION = "scicert-river-r03-geolean-migration-return-selection/1"
_SIGNERS = ("approver", "observer", "reviewer")
_REGISTERED = ("request_sha256", "publication_trust_sha256", "geolean_revision", "runner_sha256", *_SIGNERS)
_OBSERVED = (*_REGISTERED, "commitment_sha256", "report_sha256", "started_at", "finished_at")
_SUBJECTS = ("review_selection", "formal_request", "authenticated_review")
_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:/-]{0,127}")
_AX_DECLARATION = re.compile(r"^'(\S+)' (?:depends on axioms: |does not depend on any axioms)", re.M)
_CODE = "RIVER_R03_MIGRATION_SIGNING"


@dataclass(frozen=True)
class _Wire:
    registration: str
    commitment: str
    observation: str
    review: str
    selection: str
    report: str
    open_flags: tuple[str, ...]
    code: str


_MIGRATION = _Wire(
    REGISTRATION, COMMITMENT, OBSERVATION, REVIEW, SELECTION, runner.REPORT_FORMAT,
    ("custody_reauthenticated", "topology_qualification_established", "field_qualification_established"), _CODE,
)


def _raw(path, pin, limit=runner._META.bytes, code=_CODE + "_ORIGINAL"):
    require(river._pin(pin), code)
    raw = read_original(Path(path).absolute(), limit, code)
    require(raw_digest(raw) == pin, code, str(path))
    return raw


def _document(raw, code):
    value = decode(raw, runner._META)
    require(type(value) is dict and canonical(value, runner._META) == raw, code)
    return value


def _registered(value, *, _wire=_MIGRATION):
    code = _wire.code + "_REGISTRATION"
    river._fields(value, ("format", *_REGISTERED), code)
    pins = tuple(value[key] for key in ("request_sha256", "publication_trust_sha256", "runner_sha256"))
    signers = [value[name] for name in _SIGNERS]
    require(value["format"] == _wire.registration and all(map(river._pin, pins)) and len(set(pins)) == 3
            and type(value["geolean_revision"]) is str and re.fullmatch(r"[0-9a-f]{40}", value["geolean_revision"])
            and all(type(signer) is str and _ID.fullmatch(signer) for signer in signers)
            and len(set(signers)) == len(_SIGNERS), code)
    return {key: value[key] for key in _REGISTERED}


def _write_packet(output, contents, *, prefix=_CODE):
    output = Path(output)
    require(not output.exists() and not output.is_symlink(), prefix + "_OUTPUT")
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".river-r03-signing-", dir=output.parent) as scratch:
        stage = Path(scratch) / "packet"
        stage.mkdir(mode=0o700)
        for name, raw in contents.items():
            (stage / name).write_bytes(raw)
        output.mkdir(mode=0o700)
        try:
            stage.rename(output)
        except OSError:
            with suppress(OSError):
                output.rmdir()
            raise


def prepare_commitment(request, request_sha256, *, runner_path, runner_sha256, geolean_revision,
                       approver, observer, reviewer, output):
    """Prepare the unsigned commitment before a prospective run begins."""
    request_raw, selected, paths = runner._select(Path(request).absolute(), request_sha256)
    require(not Path(output).resolve().is_relative_to(paths["publication"].parent), _CODE + "_OUTPUT")
    runner_raw = _raw(runner_path, runner_sha256)
    with TemporaryDirectory(prefix="river-r03-precommit-") as scratch:
        prepared, _, _ = runner._restage(selected, paths, Path(scratch).resolve() / "prepared")
        require(prepared["formal_request_candidate_bound"] is True, _CODE + "_CANDIDATE")
    for role, limit in (("proof_environment", runner.MAX_MANIFEST), ("import_inventory", runner.IMPORT_LIMITS.bytes)):
        _raw(paths[role], selected[role]["sha256"], limit)
    original_manifest = _raw(paths["publication"], selected["publication"]["sha256"])
    manifest = _document(original_manifest, _CODE + "_PUBLICATION")
    registration = {
        "format": REGISTRATION, "request_sha256": request_sha256, "geolean_revision": geolean_revision,
        "publication_trust_sha256": manifest["roles"]["trust_original"], "runner_sha256": runner_sha256,
        "approver": approver, "observer": observer, "reviewer": reviewer,
    }
    commitment = {"format": COMMITMENT, **_registered(registration)}
    _write_packet(output, {
        "registration.json": canonical(registration), "commitment-payload.json": canonical(commitment),
        "selected-request.json": request_raw, "selected-runner.py": runner_raw,
    })
    return commitment


def _unsigned_fields(payload, *, subject, purpose, signer, issued_at):
    return {
        "subject": subject, "purpose": purpose, "signer_id": signer, "issued_at": issued_at,
        "payload": {"sha256": raw_digest(payload), "bytes": len(payload), "media_type": "application/json"},
    }


def _check_detached(envelope_path, envelope_pin, signature, *, payload, subject, purpose,
                    signer, public_key, earliest, latest, role, prefix=_CODE):
    code = prefix + "_" + role.upper()
    require(type(public_key) is str and re.fullmatch(r"[0-9a-f]{64}", public_key), code)
    raw = _raw(envelope_path, envelope_pin, code=code)
    envelope = _document(raw, code)
    river._fields(envelope, ("subject", "purpose", "signer_id", "issued_at", "payload", "signature"), code)
    issued_at = envelope["issued_at"]
    require(type(issued_at) is int and earliest <= issued_at <= latest, prefix + "_CHRONOLOGY")
    signature_ref = river._fields(envelope["signature"], ("sha256", "media_type", "bytes"), code)
    signature_raw = _raw(signature, signature_ref["sha256"], 64, code)
    require(len(signature_raw) == signature_ref["bytes"] == 64, code)
    issuer = {"public_key": public_key, "purposes": [purpose], "valid_from": earliest, "valid_until": latest}
    try:
        verify_signature((raw, payload, signature_raw), subject=subject, purpose=purpose, signer=signer,
                         issuer=issuer, latest=latest, label="River R03 " + role)
    except ValueError as error:
        raise VerificationError(code, str(error)) from error
    return raw, signature_raw, issued_at


def _commitment_payload(registered, *, _wire=_MIGRATION):
    return canonical({"format": _wire.commitment, **registered})


def _check_commitment(registered, envelope_path, envelope_pin, signature, public_key, started_at, *,
                      _wire=_MIGRATION):
    raw, detached, _ = _check_detached(
        envelope_path, envelope_pin, signature, payload=_commitment_payload(registered, _wire=_wire),
        subject=registered["request_sha256"], purpose="protocol-commitment", signer=registered["approver"],
        public_key=public_key, earliest=0, latest=started_at - 1, role="commitment", prefix=_wire.code,
    )
    return raw, detached


def _check_replay(replay, report_pin, registered):
    code = _CODE + "_REPORT"
    request = _document(_raw(replay / "replay-request.json", registered["request_sha256"], code=code), code)
    river._fields(request, ("format", "task_id", "audit_declarations", *runner._REFS, *runner._PINS), code)
    require((request["format"], request["task_id"], request["audit_declarations"])
            == (runner.REQUEST_FORMAT, runner.HANDOFF, list(river.DECLARATIONS)), code)
    binding = {role + "_sha256": river._fields(request[role], ("path", "sha256"), code)["sha256"]
               for role in runner._REFS}
    binding.update((role, request[role]) for role in runner._PINS)
    report_raw = _raw(replay / "report.json", report_pin, code=code)
    report = _document(report_raw, code)

    approval_path = replay / "approval.json"
    _, approval = river._approval(approval_path, binding["approval_sha256"])
    manifest_raw = _raw(replay / river.MANIFEST, binding["publication_sha256"], code=code)
    manifest = river._manifest(manifest_raw, approval)
    roles = manifest["roles"]
    embedded = [*manifest["ordered_geometry"], roles["authenticated_review"]]
    require(roles["trust_original"] == registered["publication_trust_sha256"]
            and manifest["formal_request_candidate_bound"] is True, code)
    expected = {
        "format": runner.REPORT_FORMAT, "task_id": runner.HANDOFF, "status": "COMPLETED", "exit_code": 0,
        "request_sha256": registered["request_sha256"], **binding,
        "candidate": manifest["candidate"], "trust_snapshot": manifest["trust_snapshot_sha256"],
        **{name + "_sha256": roles[name] for name in _SUBJECTS},
        "formal_request_candidate_bound": True, "embedded_originals": embedded,
        "comparison_status": manifest["comparison_status"], "audit_declarations": list(river.DECLARATIONS),
        "kernel_checked": True, "custody_reauthenticated": False,
        "topology_qualification_established": False, "field_qualification_established": False,
    }
    river._fields(report, (*expected, "proof_object_sha256", "axiom_log_sha256"), code)
    require(canonical({key: report[key] for key in expected}, runner._META) == canonical(expected, runner._META), code)
    for role, filename, maximum in (
        ("preparation", "preparation.json", runner._META.bytes),
        ("proof_environment", "proof-environment.json", runner.MAX_MANIFEST),
        ("import_inventory", "import-inventory.json", runner.IMPORT_LIMITS.bytes),
        ("proof_source", river.DRIVER, runner._META.bytes),
        ("proof_object", Path(river.DRIVER).with_suffix(".olean"), _MAX_PROOF),
    ):
        _raw(replay / filename, report[role + "_sha256"], maximum, code)
    for pin in embedded:
        entry = manifest["files"][pin]
        geometry = _raw(replay / entry["path"], pin, entry["bytes"], _CODE + "_GEOMETRY")
        require(len(geometry) == entry["bytes"], _CODE + "_GEOMETRY", pin)
    log = _raw(replay / "axioms.log", report["axiom_log_sha256"], _MAX_LOG, code).decode("utf-8")
    require(Counter(_AX_DECLARATION.findall(log)) == Counter(river.DECLARATIONS)
            and all(row["passed"] for row in audit(log, river.DECLARATIONS).values()), _CODE + "_AUDIT")
    return report_raw


def prepare_observation(registration, registration_sha256, *, commitment, commitment_sha256, commitment_signature,
                        approver_public_key, replay, report_sha256, started_at, finished_at, observed_at, output,
                        _wire=_MIGRATION, _replay_check=_check_replay):
    """Reopen an existing replay and prepare an unsigned observer body after commitment."""
    code = _wire.code + "_CHRONOLOGY"
    require(all(type(time) is int for time in (started_at, finished_at, observed_at))
            and 0 < started_at <= finished_at <= observed_at, code)
    replay = Path(replay).resolve(strict=True)
    require(replay.is_dir() and not Path(output).resolve().is_relative_to(replay), _wire.code + "_OUTPUT")
    raw = _raw(registration, registration_sha256, code=_wire.code + "_REGISTRATION")
    registered = _registered(_document(raw, _wire.code + "_REGISTRATION"), _wire=_wire)
    pins = (registered["request_sha256"], registered["runner_sha256"], registered["publication_trust_sha256"],
            registration_sha256, commitment_sha256, report_sha256)
    require(all(map(river._pin, pins)) and len(set(pins)) == len(pins), _wire.code + "_ORIGINAL_ROLES")
    envelope, signature = _check_commitment(registered, commitment, commitment_sha256, commitment_signature,
                                           approver_public_key, started_at, _wire=_wire)
    report = _replay_check(replay, report_sha256, registered)
    observed = {
        "format": _wire.observation, **registered, "commitment_sha256": commitment_sha256, "report_sha256": report_sha256,
        "started_at": started_at, "finished_at": finished_at,
    }
    payload = canonical(observed)
    signing_fields = _unsigned_fields(payload, subject=report_sha256, purpose="origin",
                                     signer=registered["observer"], issued_at=observed_at)
    _write_packet(output, {
        "registration.json": raw, "commitment-attestation.json": envelope, "commitment-signature": signature,
        "report.json": report, "observation-payload.json": payload,
        "observation-envelope-fields.json": canonical(signing_fields),
    }, prefix=_wire.code)
    return observed


def _distinct(values, code):
    require(len(set(values)) == len(values), code)


def _match_draft(directory, name, expected, *, prefix=_CODE):
    code = prefix + "_DRAFT"
    draft = read_original(directory / name, runner._META.bytes, code)
    require(draft == canonical(expected), code, name)


def _observed_materials(directory, registration_pin, payload_pin, *, observation, observation_pin,
                        observation_signature, approver_public_key, observer_public_key, latest, _wire=_MIGRATION):
    code = _wire.code + "_OBSERVATION"
    require(type(latest) is int and latest > 0, _wire.code + "_CHRONOLOGY")
    _distinct((approver_public_key, observer_public_key), _wire.code + "_SIGNER_ALIAS")
    directory = Path(directory).resolve(strict=True)
    registration = _raw(directory / "registration.json", registration_pin, code=code)
    registered = _registered(_document(registration, code), _wire=_wire)
    payload = _raw(directory / "observation-payload.json", payload_pin, code=code)
    document = river._fields(_document(payload, code), ("format", *_OBSERVED), code)
    require(document["format"] == _wire.observation and all(document[key] == registered[key] for key in _REGISTERED), code)
    observed = {key: document[key] for key in _OBSERVED}
    begin, end = observed["started_at"], observed["finished_at"]
    require(type(begin) is type(end) is int and 0 < begin <= end <= latest, _wire.code + "_CHRONOLOGY")
    pins = [registration_pin, payload_pin, observation_pin, observed["commitment_sha256"], observed["report_sha256"],
            registered["request_sha256"], registered["runner_sha256"], registered["publication_trust_sha256"]]
    require(all(map(river._pin, pins)), _wire.code + "_ORIGINAL_ROLES")
    _distinct(pins, _wire.code + "_ORIGINAL_ROLES")
    committed, commitment_signature = _check_commitment(
        registered, directory / "commitment-attestation.json", observed["commitment_sha256"],
        directory / "commitment-signature", approver_public_key, begin, _wire=_wire,
    )
    subject = observed["report_sha256"]
    envelope, detached, issued_at = _check_detached(
        observation, observation_pin, observation_signature, payload=payload, subject=subject, purpose="origin",
        signer=registered["observer"], public_key=observer_public_key, earliest=end, latest=latest, role="observation", prefix=_wire.code,
    )
    draft = _unsigned_fields(payload, subject=subject, purpose="origin", signer=registered["observer"],
                             issued_at=issued_at)
    _match_draft(directory, "observation-envelope-fields.json", draft, prefix=_wire.code)

    code = _wire.code + "_REPORT"
    report = _raw(directory / "report.json", subject, code=code)
    report_fields = _document(report, code)
    status = ("format", "task_id", "status", "request_sha256")
    require(tuple(report_fields.get(key) for key in status)
            == (_wire.report, runner.HANDOFF, "COMPLETED", registered["request_sha256"])
            and report_fields.get("formal_request_candidate_bound") is report_fields.get("kernel_checked") is True
            and all(report_fields.get(key) is False for key in _wire.open_flags), code)
    originals = {
        "registration.json": registration, "report.json": report,
        "commitment-payload.json": _commitment_payload(registered, _wire=_wire),
        "commitment-attestation.json": committed, "commitment-signature": commitment_signature,
        "observation-payload.json": payload, "observation-attestation.json": envelope, "observation-signature": detached,
    }
    _distinct([registered[key] for key in ("request_sha256", "runner_sha256", "publication_trust_sha256")]
              + [raw_digest(raw) for raw in originals.values()], _wire.code + "_ORIGINAL_ROLES")
    return {**observed, "observation_sha256": observation_pin}, originals, issued_at


def prepare_review(observation_directory, registration_sha256, observation_payload_sha256, *,
                   observation, observation_sha256, observation_signature, approver_public_key,
                   observer_public_key, reviewed_at, output, _wire=_MIGRATION):
    """Check the returned observer signature and write the unsigned reviewer material."""
    directory = Path(observation_directory).resolve(strict=True)
    require(not Path(output).resolve().is_relative_to(directory), _wire.code + "_OUTPUT")
    observed, _, _ = _observed_materials(
        directory, registration_sha256, observation_payload_sha256, observation=observation,
        observation_pin=observation_sha256, observation_signature=observation_signature,
        approver_public_key=approver_public_key, observer_public_key=observer_public_key, latest=reviewed_at, _wire=_wire,
    )
    body = {"format": _wire.review, **observed}
    payload = canonical(body)
    fields = _unsigned_fields(payload, subject=observed["report_sha256"], purpose="review",
                              signer=observed["reviewer"], issued_at=reviewed_at)
    _write_packet(output, {"review-payload.json": payload, "review-envelope-fields.json": canonical(fields)},
                  prefix=_wire.code)
    return body


def assemble_return(observation_directory, registration_sha256, observation_payload_sha256, *,
                    observation, observation_sha256, observation_signature, approver_public_key, observer_public_key,
                    review_directory, review_payload_sha256, review, review_sha256, review_signature,
                    reviewer_public_key, evaluation_time, output, _wire=_MIGRATION):
    """Assemble SciCert's selection from independently returned detached signatures."""
    observation_directory, review_directory = (Path(path).resolve(strict=True)
                                               for path in (observation_directory, review_directory))
    output_path = Path(output).resolve()
    require(not output_path.is_relative_to(observation_directory) and not output_path.is_relative_to(review_directory),
            _wire.code + "_OUTPUT")
    _distinct((approver_public_key, observer_public_key, reviewer_public_key), _wire.code + "_SIGNER_ALIAS")
    observed, originals, observation_time = _observed_materials(
        observation_directory, registration_sha256, observation_payload_sha256, observation=observation,
        observation_pin=observation_sha256, observation_signature=observation_signature,
        approver_public_key=approver_public_key, observer_public_key=observer_public_key, latest=evaluation_time, _wire=_wire,
    )
    code = _wire.code + "_REVIEW"
    payload = _raw(review_directory / "review-payload.json", review_payload_sha256, code=code)
    require(payload == canonical({"format": _wire.review, **observed}), code)
    envelope, signature, issued_at = _check_detached(
        review, review_sha256, review_signature, payload=payload, subject=observed["report_sha256"],
        purpose="review", signer=observed["reviewer"], public_key=reviewer_public_key,
        earliest=observation_time, latest=evaluation_time, role="review", prefix=_wire.code,
    )
    fields = _unsigned_fields(payload, subject=observed["report_sha256"], purpose="review",
                              signer=observed["reviewer"], issued_at=issued_at)
    _match_draft(review_directory, "review-envelope-fields.json", fields, prefix=_wire.code)
    selection = {"format": _wire.selection, **observed, "review_sha256": review_sha256}
    originals.update({
        "return-selection.json": canonical(selection), "review-payload.json": payload,
        "review-attestation.json": envelope, "review-signature": signature,
    })
    _distinct([observed[key] for key in ("request_sha256", "runner_sha256", "publication_trust_sha256")]
              + [raw_digest(raw) for raw in originals.values()], _wire.code + "_ORIGINAL_ROLES")
    _write_packet(output, originals, prefix=_wire.code)
    return selection


def main(argv=None, *, _operations=None, _description=__doc__):
    parser = argparse.ArgumentParser(description=_description)
    commands = parser.add_subparsers(dest="command", required=True)
    commit = commands.add_parser("prepare-commitment")
    observe = commands.add_parser("prepare-observation")
    review = commands.add_parser("prepare-review")
    assemble = commands.add_parser("assemble-return")
    for name in ("request", "output"):
        commit.add_argument(f"--{name}", required=True, type=Path)
    commit.add_argument("--runner", dest="runner_path", required=True, type=Path)
    for name in ("request-sha256", "runner-sha256", "geolean-revision", *_SIGNERS):
        commit.add_argument(f"--{name}", required=True)
    for name in ("registration", "commitment", "commitment-signature", "replay", "output"):
        observe.add_argument(f"--{name}", required=True, type=Path)
    for name in ("registration-sha256", "commitment-sha256", "approver-public-key", "report-sha256"):
        observe.add_argument(f"--{name}", required=True)
    for name in ("started-at", "finished-at", "observed-at"):
        observe.add_argument(f"--{name}", required=True, type=int)
    for command in (review, assemble):
        for name in ("observation-directory", "observation", "observation-signature", "output"):
            command.add_argument(f"--{name}", required=True, type=Path)
        for name in ("registration-sha256", "observation-payload-sha256", "observation-sha256",
                     "approver-public-key", "observer-public-key"):
            command.add_argument(f"--{name}", required=True)
    review.add_argument("--reviewed-at", required=True, type=int)
    for name in ("review-directory", "review", "review-signature"):
        assemble.add_argument(f"--{name}", required=True, type=Path)
    for name in ("review-payload-sha256", "review-sha256", "reviewer-public-key"):
        assemble.add_argument(f"--{name}", required=True)
    assemble.add_argument("--evaluation-time", required=True, type=int)
    operations = {"prepare-commitment": prepare_commitment, "prepare-observation": prepare_observation,
                  "prepare-review": prepare_review, "assemble-return": assemble_return}
    arguments = vars(parser.parse_args(argv))
    operation = (_operations or operations)[arguments.pop("command")]
    try:
        body = operation(**arguments)
        print(raw_digest(canonical(body)))
    except (VerificationError, OSError, ValueError, RuntimeError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
