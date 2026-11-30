#!/usr/bin/env python3
"""Prepare and assemble the exact Source-to-Reservoir replay return."""

import argparse
from collections import Counter
from contextlib import suppress
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_audit import audit
from geolean.core.proof_environment import MAX_MANIFEST
from tools.approved_publication_replay import _MAX_LOG, _MAX_PROOF, read_original
from tools import replay_scicert_source_reservoir_publication as runner
from tools.replay_fixed_campaign import verify_signature
from tools.render_time_geology_receiver_input import _pin


PREPARATION = "geolean-source-reservoir-return-preparation/1"
PREPARATION_PATH = "source-reservoir-geolean-return-preparation.json"
RETURN = "geolean-source-reservoir-return/1"
RETURN_PATH = "source-reservoir-geolean-return.json"
HANDOFF = "scicert-source-reservoir-geolean-handoff/1"
ATTESTATION = "geolean-source-reservoir-attestation/1"
_SIGNERS = {"origin": "origin_id", "review": "reviewer_id"}
_RESULT = ("context", "geolean_revision", "proof_environment_sha256", "compiler_sha256", "import_inventory_sha256",
           "upstream", "proof_source_sha256", "proof_object_sha256", "axiom_log_sha256", "remaining_premises")
_REPORT = ("format", "task_id", "status", "approval_sha256", *_RESULT, "claims", "field_qualification_established")
_RECEIPT = ("format", "task_id", "approval_sha256", "runner_sha256", "report_sha256", *_RESULT, "claims",
            "started_at", "completed_at", *_SIGNERS.values())
_PROOF_FILES = {
    "proof_source_sha256": ("proof.lean", _MAX_PROOF),
    "proof_object_sha256": ("proof.olean", _MAX_PROOF),
    "axiom_log_sha256": ("axioms.log", _MAX_LOG),
}
_CONTEXT = ("publication_sha256", "proof_request_sha256", "map_sha256", "candidate", "source_revision",
            "trust_snapshot_sha256", "transfer_request_sha256", "transfer_result_sha256", "well_release_sha256",
            "well_review_sha256", "conditional_link_status", "well_decisions", "endpoints")
_REVISION = re.compile(r"[0-9a-f]{40}")
_AUDIT = re.compile(r"^'(\S+)' (?:depends on axioms: |does not depend on any axioms)", re.M)
_CODE = "SOURCE_RESERVOIR_HANDOFF_RETURN"
LIMIT = runner.LIMITS.bytes


def _raw(path, pin, maximum=LIMIT):
    path = Path(path)
    resolved = path.parent.resolve(strict=True) / path.name
    raw = read_original(resolved, maximum, _CODE + "_ORIGINAL")
    require(raw_digest(raw) == _pin(pin), _CODE + "_ORIGINAL", str(path))
    return raw


def _document(raw):
    return runner._document(raw, "_HANDOFF")


def _keys(value, fields):
    return runner._keys(value, fields, "_HANDOFF")


def _canonical(value):
    return canonical(value, runner.LIMITS)


def _artifacts(approval, report):
    for path, role, limit in (
        ("proof-environment.json", "proof_environment_sha256", MAX_MANIFEST),
        ("import-inventory.json", "import_inventory_sha256", LIMIT),
    ):
        yield "approval", path, approval[role], limit
    for task in runner.UPSTREAM:
        for role, pin in approval["upstream"][task].items():
            yield "approval", f"upstream/{task}/{role}", pin, _MAX_PROOF
    for role, (path, limit) in _PROOF_FILES.items():
        yield "replay", path, report[role], limit
    for role in runner.SCIENTIFIC:
        yield "replay", f"statements/{role}", report["claims"][role]["statement_sha256"], LIMIT


def _validate_report(approval, approval_pin, report):
    _keys(report, _REPORT)
    require((report["format"], report["task_id"], report["status"], report["approval_sha256"]) ==
            (runner.REPORT, runner.TASK, "COMPLETED_LOCAL_KERNEL_REPLAY", approval_pin)
            and report["field_qualification_established"] is False, _CODE + "_REPORT")
    for role in ("geolean_revision", "proof_environment_sha256", "compiler_sha256", "import_inventory_sha256", "upstream"):
        require(report[role] == approval[role], _CODE + "_REPORT", role)
    context = _keys(report["context"], _CONTEXT)
    for key in ("publication_sha256", "proof_request_sha256", "map_sha256", "candidate", "trust_snapshot_sha256", "endpoints"):
        require(context[key] == approval[key], _CODE + "_CONTEXT", key)
    for key in ("transfer_request_sha256", "transfer_result_sha256", "well_release_sha256", "well_review_sha256"):
        _pin(context[key])
    require(context["well_release_sha256"] == approval["well_originals"]["release"]
            and context["well_review_sha256"] == approval["well_originals"]["review"]
            and type(context["source_revision"]) is str and _REVISION.fullmatch(context["source_revision"])
            and context["conditional_link_status"] in ("OPEN", "REJECTED"), _CODE + "_CONTEXT")
    decisions = _keys(context["well_decisions"], ("burial_m", "oil_kg_c", "gas_kg_c"))
    require(all(value in ("WITHIN_TOLERANCE", "OUTSIDE_TOLERANCE", "UNRESOLVED") for value in decisions.values())
            and ("OUTSIDE_TOLERANCE" not in decisions.values() or context["conditional_link_status"] == "REJECTED")
            and report["remaining_premises"] == list(runner.PREMISES), _CODE + "_CONTEXT")
    _keys(report["claims"], runner.SCIENTIFIC)
    claims = {}
    for role, declaration in runner.SCIENTIFIC.items():
        row = _keys(report["claims"][role], ("declaration", "statement_sha256", "printed", "axioms", "passed"))
        require(row["declaration"] == declaration and row["printed"] is True and row["passed"] is True,
                _CODE + "_CLAIM", role)
        claims[role] = {"declaration": declaration, "statement_sha256": _pin(row["statement_sha256"])}
    return claims


def _validate_checks(report, stored):
    imports = _keys(_document(stored[report["import_inventory_sha256"]]),
                    ("format", "proof_environment_sha256", "compiler_sha256", "modules"))
    require(imports["format"] == runner.IMPORTS and imports["proof_environment_sha256"] == report["proof_environment_sha256"]
            and imports["compiler_sha256"] == report["compiler_sha256"] and type(imports["modules"]) is dict
            and bool(imports["modules"]), _CODE + "_IMPORTS")
    log = stored[report["axiom_log_sha256"]].decode("utf-8")
    expected_audits = (*runner.SCIENTIFIC.values(), *runner.LEMMA_AUDITS)
    audits = audit(log, expected_audits)
    require(Counter(_AUDIT.findall(log)) == Counter(expected_audits)
            and all(row["passed"] for row in audits.values()), _CODE + "_AUDIT")
    for role, declaration in runner.SCIENTIFIC.items():
        claim = report["claims"][role]
        require(all(claim[field] == value for field, value in audits[declaration].items()), _CODE + "_AUDIT", role)
        expected = {"format": "geolean-source-reservoir-claim/1", "task_id": runner.TASK,
                    "context": report["context"], "declaration": declaration, "role": role,
                    "remaining_premises": report["remaining_premises"]}
        require(stored[claim["statement_sha256"]] == _canonical(expected), _CODE + "_STATEMENT", role)


def _receipt(approval_pin, runner_pin, report_pin, report, claims, started_at, completed_at, origin_id, reviewer_id):
    require(type(started_at) is int and type(completed_at) is int
            and 0 < started_at <= completed_at < 2**63, _CODE + "_CLOCK")
    require(all(type(issuer) is str and issuer.isascii() and issuer.isprintable() and issuer.strip()
                and len(issuer) <= runner.LIMITS.string_chars for issuer in (origin_id, reviewer_id))
            and origin_id != reviewer_id, _CODE + "_ISSUERS")
    return {"format": HANDOFF, "task_id": runner.TASK, "approval_sha256": approval_pin, "runner_sha256": runner_pin,
            "report_sha256": report_pin, **{field: report[field] for field in _RESULT}, "claims": claims,
            "started_at": started_at, "completed_at": completed_at, "origin_id": origin_id, "reviewer_id": reviewer_id}


def _payloads(receipt_pin):
    return {role: _canonical({"format": ATTESTATION, "task_id": runner.TASK, "role": role,
                              "receipt_sha256": receipt_pin}) for role in _SIGNERS}


def _object_path(pin):
    return "objects/" + _pin(pin)[7:]


def _retain(stored, raw):
    pin = raw_digest(raw)
    require(pin not in stored, _CODE + "_ORIGINAL_ALIAS")
    stored[pin] = raw
    return pin


def _inventory(stored):
    return {pin: {"path": _object_path(pin), "sha256": pin, "bytes": len(raw)}
            for pin, raw in stored.items()}


def _write(output, filename, manifest, stored, *, extra=None):
    output = Path(output)
    parent = output.parent.resolve(strict=True)
    output = parent / output.name
    require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
    with TemporaryDirectory(prefix=".reservoir-handoff-", dir=parent) as scratch:
        staging = Path(scratch) / "handoff"
        staging.mkdir(mode=0o700)
        (staging / "objects").mkdir(mode=0o700)
        for pin, raw in stored.items():
            (staging / _object_path(pin)).write_bytes(raw)
        for name, raw in (extra or {}).items():
            (staging / name).write_bytes(raw)
        (staging / filename).write_bytes(_canonical(manifest))
        output.mkdir(mode=0o700)
        try:
            staging.rename(output)
        except OSError:
            with suppress(OSError):
                output.rmdir()
            raise


def prepare_handoff(*, approval, approval_sha256, runner_path, runner_sha256, replay, report_sha256,
                    started_at, completed_at, origin_id, reviewer_id, output):
    """Read only the approved replay products and prepare unsigned signing bodies."""
    approval_path = Path(approval)
    roots = {"approval": approval_path.parent, "replay": Path(replay).resolve(strict=True)}
    approval_raw = _raw(approval_path, approval_sha256)
    approved = runner._selection(approval_raw)
    report_raw = _raw(roots["replay"] / "report.json", report_sha256)
    report = _document(report_raw)
    claims = _validate_report(approved, approval_sha256, report)
    receipt = _receipt(approval_sha256, runner_sha256, report_sha256, report, claims,
                       started_at, completed_at, origin_id, reviewer_id)
    publication_raw = _raw(roots["approval"] / "publication" / runner.PUBLISHED, approved["publication_sha256"])
    _, _, timestamps = runner._publication(publication_raw, approved)
    require(timestamps[-1] <= started_at, _CODE + "_CLOCK")
    stored = {}
    for raw in (approval_raw, _raw(runner_path, runner_sha256, _MAX_PROOF), report_raw):
        _retain(stored, raw)
    for root, path, pin, limit in _artifacts(approved, report):
        _retain(stored, _raw(roots[root] / path, pin, limit))
    _validate_checks(report, stored)
    receipt_pin = _retain(stored, _canonical(receipt))
    requests = {}
    for role, payload in _payloads(receipt_pin).items():
        payload_pin = _retain(stored, payload)
        requests[role] = {"subject": receipt_pin, "purpose": role, "signer_id": receipt[_SIGNERS[role]],
                          "payload": _inventory({payload_pin: payload})[payload_pin]}
    manifest = {"format": PREPARATION, "task_id": runner.TASK, "receipt_sha256": receipt_pin,
                "originals": _inventory(stored)}
    _write(output, PREPARATION_PATH, manifest, stored, extra={"signing-requests.json": _canonical(requests)})
    return manifest


def _reopen(preparation, preparation_sha256):
    root = Path(preparation).resolve(strict=True)
    manifest = _keys(_document(_raw(root / PREPARATION_PATH, preparation_sha256)),
                     ("format", "task_id", "receipt_sha256", "originals"))
    require((manifest["format"], manifest["task_id"]) == (PREPARATION, runner.TASK)
            and type(manifest["originals"]) is dict, _CODE + "_PREPARATION")
    stored = {}

    def read(pin, maximum=LIMIT):
        path = _object_path(pin)
        ref = _keys(manifest["originals"][pin], ("path", "sha256", "bytes"))
        require(ref["path"] == path and ref["sha256"] == pin and type(ref["bytes"]) is int
                and 0 < ref["bytes"] <= maximum, _CODE + "_INVENTORY")
        raw = _raw(root / path, pin, ref["bytes"])
        require(len(raw) == ref["bytes"], _CODE + "_INVENTORY")
        _retain(stored, raw)
        return raw

    receipt_pin = manifest["receipt_sha256"]
    receipt = _keys(_document(read(receipt_pin)), _RECEIPT)
    require((receipt["format"], receipt["task_id"]) == (HANDOFF, runner.TASK), _CODE + "_RECEIPT")
    approval_pin, runner_pin, report_pin = (receipt[key] for key in ("approval_sha256", "runner_sha256", "report_sha256"))
    approved = runner._selection(read(approval_pin))
    read(runner_pin, _MAX_PROOF)
    report = _document(read(report_pin))
    claims = _validate_report(approved, approval_pin, report)
    require(receipt == _receipt(approval_pin, runner_pin, report_pin, report, claims,
                                receipt["started_at"], receipt["completed_at"], receipt["origin_id"],
                                receipt["reviewer_id"]), _CODE + "_RECEIPT")
    for _, _, pin, limit in _artifacts(approved, report):
        read(pin, limit)
    _validate_checks(report, stored)
    for payload in _payloads(receipt_pin).values():
        require(read(raw_digest(payload)) == payload, _CODE + "_PAYLOAD")
    require(stored.keys() == manifest["originals"].keys(), _CODE + "_INVENTORY")
    return receipt, receipt_pin, stored


def _detached(role, envelope_path, envelope_pin, signature_path, key, payload, receipt, receipt_pin, earliest, latest):
    raw = _raw(envelope_path, envelope_pin)
    envelope = _keys(_document(raw), ("subject", "purpose", "signer_id", "issued_at", "payload", "signature"))
    signature_pin = _keys(envelope["signature"], ("sha256", "bytes", "media_type"))["sha256"]
    signature = _raw(signature_path, signature_pin, 64)
    issued = envelope["issued_at"]
    require(type(issued) is int and earliest <= issued <= latest and len(signature) == 64, _CODE + "_CLOCK", role)
    verify_signature((raw, payload, signature), subject=receipt_pin, purpose=role,
                     signer=receipt[_SIGNERS[role]],
                     issuer={"public_key": key, "purposes": [role], "valid_from": earliest, "valid_until": latest},
                     latest=latest, label="Source-to-Reservoir " + role)
    return raw, signature, issued


def assemble_return(*, preparation, preparation_sha256, origin_attestation, origin_attestation_sha256,
                    origin_signature, origin_public_key, review_attestation, review_attestation_sha256,
                    review_signature, review_public_key, evaluation_time, output):
    """Authenticate externally returned signature originals and write the typed return inventory."""
    require(type(evaluation_time) is int and 0 < evaluation_time < 2**63, _CODE + "_CLOCK")
    require(all(type(key) is str and re.fullmatch(r"[0-9a-f]{64}", key)
                for key in (origin_public_key, review_public_key))
            and origin_public_key != review_public_key, _CODE + "_KEY_ALIAS")
    receipt, receipt_pin, stored = _reopen(preparation, preparation_sha256)
    payloads = _payloads(receipt_pin)
    origin, origin_bytes, originated = _detached(
        "origin", origin_attestation, origin_attestation_sha256, origin_signature, origin_public_key, payloads["origin"],
        receipt, receipt_pin, receipt["completed_at"], evaluation_time,
    )
    review, review_bytes, _ = _detached(
        "review", review_attestation, review_attestation_sha256, review_signature, review_public_key, payloads["review"],
        receipt, receipt_pin, originated, evaluation_time,
    )
    for raw in (origin, origin_bytes, review, review_bytes):
        _retain(stored, raw)
    manifest = {"format": RETURN, "task_id": runner.TASK, "receipt_sha256": receipt_pin,
                "origin_attestation_sha256": origin_attestation_sha256, "review_attestation_sha256": review_attestation_sha256,
                "originals": _inventory(stored)}
    _write(output, RETURN_PATH, manifest, stored)
    return manifest


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    prepare = commands.add_parser("prepare-handoff")
    assemble = commands.add_parser("assemble-return")
    prepare.add_argument("--runner", dest="runner_path", type=Path, required=True)
    for path in ("approval", "replay", "output"):
        prepare.add_argument("--" + path, type=Path, required=True)
    for value in ("approval-sha256", "runner-sha256", "report-sha256", "origin-id", "reviewer-id"):
        prepare.add_argument("--" + value, required=True)
    for clock in ("started-at", "completed-at"):
        prepare.add_argument("--" + clock, type=int, required=True)
    for path in ("preparation", "origin-attestation", "origin-signature", "review-attestation", "review-signature", "output"):
        assemble.add_argument("--" + path, type=Path, required=True)
    for value in ("preparation-sha256", "origin-attestation-sha256", "origin-public-key",
                  "review-attestation-sha256", "review-public-key"):
        assemble.add_argument("--" + value, required=True)
    assemble.add_argument("--evaluation-time", type=int, required=True)
    arguments = vars(parser.parse_args(argv))
    operation = {"prepare-handoff": prepare_handoff, "assemble-return": assemble_return}[arguments.pop("command")]
    try:
        print(raw_digest(_canonical(operation(**arguments))))
    except (OSError, ValueError, RuntimeError, VerificationError, KeyError, TypeError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
