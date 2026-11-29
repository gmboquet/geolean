#!/usr/bin/env python3
"""Prepare exact River R03 replay commitment and observer signing bodies."""

import argparse
from collections import Counter
from contextlib import suppress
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
_SIGNERS = ("approver", "observer", "reviewer")
_REGISTERED = ("request_sha256", "publication_trust_sha256", "geolean_revision", "runner_sha256", *_SIGNERS)
_SUBJECTS = ("review_selection", "formal_request", "authenticated_review")
_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:/-]{0,127}")
_AX_DECLARATION = re.compile(r"^'(\S+)' (?:depends on axioms: |does not depend on any axioms)", re.M)
_CODE = "RIVER_R03_MIGRATION_SIGNING"


def _raw(path, pin, limit=runner._META.bytes, code=_CODE + "_ORIGINAL"):
    require(river._pin(pin), code)
    raw = read_original(Path(path).absolute(), limit, code)
    require(raw_digest(raw) == pin, code, str(path))
    return raw


def _document(raw, code):
    value = decode(raw, runner._META)
    require(type(value) is dict and canonical(value, runner._META) == raw, code)
    return value


def _registered(value):
    code = _CODE + "_REGISTRATION"
    river._fields(value, ("format", *_REGISTERED), code)
    pins = tuple(value[key] for key in ("request_sha256", "publication_trust_sha256", "runner_sha256"))
    signers = [value[name] for name in _SIGNERS]
    require(value["format"] == REGISTRATION and all(map(river._pin, pins)) and len(set(pins)) == 3
            and type(value["geolean_revision"]) is str and re.fullmatch(r"[0-9a-f]{40}", value["geolean_revision"])
            and all(type(signer) is str and _ID.fullmatch(signer) for signer in signers)
            and len(set(signers)) == len(_SIGNERS), code)
    return {key: value[key] for key in _REGISTERED}


def _write_packet(output, contents):
    output = Path(output)
    require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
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


def _check_commitment(registered, envelope_path, envelope_sha256, signature, approver_public_key, started_at):
    code = _CODE + "_COMMITMENT"
    require(type(approver_public_key) is str and re.fullmatch(r"[0-9a-f]{64}", approver_public_key), code)
    raw = _raw(envelope_path, envelope_sha256, code=code)
    envelope = _document(raw, code)
    river._fields(envelope, ("subject", "purpose", "signer_id", "issued_at", "payload", "signature"), code)
    issuer_time = envelope["issued_at"]
    require(type(issuer_time) is int and 0 <= issuer_time < started_at, _CODE + "_CHRONOLOGY")
    signature_ref = river._fields(envelope["signature"], ("sha256", "media_type", "bytes"), code)
    signature_raw = _raw(signature, signature_ref["sha256"], 64, code)
    require(len(signature_raw) == 64, code)
    issuer = {"public_key": approver_public_key, "purposes": ["protocol-commitment"],
              "valid_from": 0, "valid_until": started_at - 1}
    payload = canonical({"format": COMMITMENT, **registered})
    verify_signature((raw, payload, signature_raw), subject=registered["request_sha256"], purpose="protocol-commitment",
                     signer=registered["approver"], issuer=issuer, latest=started_at - 1, label="River R03 commitment")
    return raw, signature_raw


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
                        approver_public_key, replay, report_sha256, started_at, finished_at, observed_at, output):
    """Reopen an existing replay and prepare an unsigned observer body after commitment."""
    code = _CODE + "_CHRONOLOGY"
    require(all(type(time) is int for time in (started_at, finished_at, observed_at))
            and 0 < started_at <= finished_at <= observed_at, code)
    replay = Path(replay).resolve(strict=True)
    require(replay.is_dir() and not Path(output).resolve().is_relative_to(replay), _CODE + "_OUTPUT")
    raw = _raw(registration, registration_sha256)
    registered = _registered(_document(raw, _CODE + "_REGISTRATION"))
    pins = (registered["request_sha256"], registered["runner_sha256"], registered["publication_trust_sha256"],
            registration_sha256, commitment_sha256, report_sha256)
    require(all(map(river._pin, pins)) and len(set(pins)) == len(pins), _CODE + "_ORIGINAL_ROLES")
    envelope, signature = _check_commitment(registered, commitment, commitment_sha256, commitment_signature,
                                           approver_public_key, started_at)
    report = _check_replay(replay, report_sha256, registered)
    observed = {
        "format": OBSERVATION, **registered, "commitment_sha256": commitment_sha256, "report_sha256": report_sha256,
        "started_at": started_at, "finished_at": finished_at,
    }
    payload = canonical(observed)
    signing_fields = {
        "subject": report_sha256, "purpose": "origin", "signer_id": registered["observer"], "issued_at": observed_at,
        "payload": {"sha256": raw_digest(payload), "bytes": len(payload), "media_type": "application/json"},
    }
    _write_packet(output, {
        "registration.json": raw, "commitment-attestation.json": envelope, "commitment-signature": signature,
        "report.json": report, "observation-payload.json": payload,
        "observation-envelope-fields.json": canonical(signing_fields),
    })
    return observed


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commit = commands.add_parser("prepare-commitment")
    observe = commands.add_parser("prepare-observation")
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
    arguments = vars(parser.parse_args(argv))
    operation = prepare_commitment if arguments.pop("command") == "prepare-commitment" else prepare_observation
    try:
        body = operation(**arguments)
        print(raw_digest(canonical(body)))
    except (VerificationError, OSError, ValueError, RuntimeError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
