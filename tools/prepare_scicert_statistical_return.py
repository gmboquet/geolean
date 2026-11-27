"""Prepare the detached signing bodies for a selected completed statistical replay."""

import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from geolean.core import coupled_coverage_handoff, owned_library
from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from tools import replay_scicert_statistical_publication as statistical
from tools.replay_fixed_campaign import verify_signature


_WIRE = "scicert-e2e-statistical-coverage-geolean"
_CODE = "SCICERT_STATISTICAL_RETURN"
_TASK = "GL-E2E-STATISTICAL-COVERAGE-HANDOFF"
_LIMITS = Limits(bytes=4 * 1024 * 1024, depth=32, nodes=96_000)
_CLAIMS = {
    "preflight": ("Preflight", "CoupledPublicationPreflightInput", "checked",
                  "∃ preflight, checkpoint = some preflight"),
    "publication": ("Proof", "CoupledWitnessedCoverageInput", "certified",
                    "∃ published, result = some published ∧ ∀ retain, published.Coverage retain"),
}


def _read(path, pin, maximum=_LIMITS.bytes):
    return coupled_coverage_handoff._read(Path(path), pin, maximum, _CODE + "_ORIGINAL")


def _signing_body(handoff_sha256, handoff, *, origin_attestation_sha256=None):
    body = {
        "format": f"{_WIRE}-origin/1", "handoff_sha256": handoff_sha256,
        "publication_sha256": handoff["publication_sha256"], "manifest_sha256": handoff["manifest_sha256"],
    }
    if origin_attestation_sha256 is not None:
        body.update(format=f"{_WIRE}-review/1", origin_attestation_sha256=origin_attestation_sha256)
    return canonical(body, _LIMITS)


def _original_claims(replay, manifest, cohort_pin):
    code = _CODE + "_PROOF"
    files = manifest["files"]
    report = json.loads(_read(replay / "report.json", files["report.json"]))
    preflight = report["preflight"]
    require(report["format"] == "geolean-coupled-witnessed-coverage-replay/1"
            and preflight["originals"] == manifest["study"]
            and all(report[key] == manifest[key] for key in ("selection", "campaign", "statistical_documents_sha256")),
            code)
    claims, statements = {}, {}
    for role, (label, namespace, name, proposition) in _CLAIMS.items():
        declaration = f"{namespace}.{name}"
        source = _read(replay / f"{label}.lean", files[f"{label}.lean"], statistical._MAX_ORIGINAL)
        obj = f"{label}.olean"
        _read(replay / obj, files[obj], statistical._MAX_ORIGINAL)
        record = preflight if role == "preflight" else report
        evidence = record["kernel_evidence"]
        require(record["theorem"] == declaration
                and all(evidence[key] is True for key in ("accepted", "kernel_checked", "per_input_kernel_proof"))
                and coupled_coverage_handoff.checker_identity(evidence) == manifest["checker"]
                and evidence["owned_library"]["manifest_sha256"] == cohort_pin
                and evidence["proof_source_sha256"] == files[f"{label}.lean"]
                and evidence["proof_object_sha256"] == files[obj]
                and evidence["input_audits"][declaration]["passed"] is True, code, role)
        header = f"theorem {name} : {proposition}"
        _, separator, after = source.partition(f"\nnamespace {namespace}\n".encode())
        original, end, _ = after.partition(f"\nend {namespace}\n".encode())
        require(bool(separator and end) and original.count(f"\n{header} :=".encode()) == 1, code + "_STATEMENT", role)
        statements[role] = f"namespace {namespace}\n{header}\nend {namespace}\n".encode()
        claims[role] = {"declaration": declaration, "statement_sha256": raw_digest(statements[role])}
    return claims, statements


def _owned_cohort(replay, imports_raw, checker):
    code = _CODE + "_IMPORTS"
    imports = decode(imports_raw, _LIMITS)
    require(type(imports) is dict and imports.keys() == {
        "format", "proof_environment_sha256", "compiler_sha256", "owned_library_manifest_sha256", "modules",
    } and imports["format"] == statistical.IMPORTS_FORMAT
            and imports_raw == canonical(imports, _LIMITS)
            and imports["proof_environment_sha256"] == checker["environment_sha256"]
            and imports["compiler_sha256"] == checker["compiler_sha256"], code)
    pin = imports["owned_library_manifest_sha256"]
    require(statistical._pin(pin), code)
    original = replay / "store" / "attachment" / pin[7:9] / pin[9:]
    raw = _read(original, pin, owned_library.METADATA_LIMITS.bytes)
    cohort = decode(raw, owned_library.METADATA_LIMITS)
    binding = cohort["binding"]
    pairs = {module: {"source_sha256": binding["sources"][module], "object_sha256": cohort["objects"][module]["sha256"]}
             for module in binding["modules"]}
    require(cohort["format"] == owned_library.FORMAT and raw == canonical(cohort, owned_library.METADATA_LIMITS)
            and raw_digest(canonical(binding, owned_library.METADATA_LIMITS)) == checker["library_binding_sha256"]
            and pairs and pairs == imports["modules"], code)
    return pin


def prepare_origin(args):
    """Bind the selected publication, request and replay into an unsigned origin packet."""
    code = _CODE + "_SELECTION"
    publication = statistical.read_publication(args.publication, args.publication_sha256, args.request_sha256)
    marker, replay = publication.marker, Path(args.replay)
    request = decode(publication.read("proof_request"), _LIMITS)
    require(request["format"] == "scicert-formal-proof-request/1"
            and request["task_id"] == statistical.REQUEST_TASK and request["requested_handoff"] == _TASK
            and request["proof_roots"] == {role: f"{namespace}.{name}"
                                           for role, (_, namespace, name, _) in _CLAIMS.items()}, code)
    premises = request["open_premises"]
    require(type(premises) is list and 0 < len(premises) <= 128
            and all(type(text) is str and 0 < len(text) <= 4096 and text.strip() == text for text in premises)
            and len(set(premises)) == len(premises)
            and marker["conditional_coverage_lower_if_warranted"] == "19/20", code)
    lineage = canonical({
        "format": "geolean-scicert-statistical-lineage/1",
        "publication_sha256": publication.sha256, "proof_request_sha256": args.request_sha256,
        "candidate": marker["candidate"], "source_commit": marker["source_commit"], "selection": marker["selection"],
    }, _LIMITS)
    _read(replay / "scicert-statistical-lineage.json", raw_digest(lineage), len(lineage))
    manifest = coupled_coverage_handoff.read_manifest(replay, args.manifest_sha256, marker["selection"], _LIMITS)
    require(manifest["campaign"] == marker["campaign"]
            and manifest["statistical_documents_sha256"] == marker["statistical_documents_sha256"], code)
    imports_raw = _read(replay / "imports.json", args.imports_sha256)
    cohort_pin = _owned_cohort(replay, imports_raw, manifest["checker"])
    require(re.fullmatch(r"[0-9a-f]{40}", args.geolean_revision) is not None
            and 0 <= args.started_at <= args.finished_at
            and args.origin_issuer and args.review_issuer and args.origin_issuer != args.review_issuer, code)
    claims, statements = _original_claims(replay, manifest, cohort_pin)
    handoff = {
        "format": f"{_WIRE}-handoff/1", "task_id": _TASK, "status": "COMPLETED",
        "candidate": marker["candidate"], "publication_sha256": publication.sha256,
        "geolean_revision": args.geolean_revision, "manifest_sha256": args.manifest_sha256,
        "checker": manifest["checker"], "claims": claims, "import_inventory_sha256": args.imports_sha256,
        "source_commit": marker["source_commit"], "protocol_identity": marker["protocol_identity"],
        "proof_request_sha256": args.request_sha256, "remaining_premises": premises,
        "conditional_coverage_lower_if_warranted": marker["conditional_coverage_lower_if_warranted"],
        "origin_issuer": args.origin_issuer, "review_issuer": args.review_issuer,
        "started_at": args.started_at, "finished_at": args.finished_at,
    }
    raw = canonical(handoff, _LIMITS)
    pin = raw_digest(raw)
    destination = Path(args.destination)
    require(not destination.exists() and not destination.is_symlink(), _CODE + "_OUTPUT_EXISTS")
    with TemporaryDirectory(prefix=".geolean-statistical-return-", dir=destination.parent) as directory:
        output = Path(directory) / "packet"
        output.mkdir()
        (output / "return.json").write_bytes(raw)
        (output / "origin-payload.json").write_bytes(_signing_body(pin, handoff))
        for role, statement in statements.items():
            (output / f"{role}-statement.txt").write_bytes(statement)
        require(not destination.exists() and not destination.is_symlink(), _CODE + "_OUTPUT_EXISTS")
        output.rename(destination)
    return {"status": "AWAITING_ORIGIN_SIGNATURE", "handoff_sha256": pin}


def prepare_review(args):
    """Bind the unsigned review body after verifying the selected origin signature."""
    raw = _read(args.handoff, args.handoff_sha256)
    handoff = decode(raw, _LIMITS)
    require(type(handoff) is dict and raw == canonical(handoff, _LIMITS)
            and handoff["format"] == f"{_WIRE}-handoff/1" and handoff["task_id"] == _TASK
            and handoff["status"] == "COMPLETED" and handoff["origin_issuer"] != handoff["review_issuer"]
            and re.fullmatch(r"[0-9a-f]{64}", args.origin_public_key) is not None
            and type(handoff["finished_at"]) is int and 0 <= handoff["finished_at"] <= args.evaluation_time,
            _CODE + "_ORIGIN")
    envelope_raw = _read(args.origin_attestation, args.origin_attestation_sha256)
    envelope = decode(envelope_raw, _LIMITS)
    signature = _read(args.origin_signature, envelope["signature"]["sha256"], 64)
    require(len(signature) == 64, _CODE + "_ORIGIN")
    issuer = {"public_key": args.origin_public_key, "purposes": ["origin"],
              "valid_from": handoff["finished_at"], "valid_until": args.evaluation_time}
    verify_signature((envelope_raw, _signing_body(args.handoff_sha256, handoff), signature),
                     subject=args.handoff_sha256, purpose="origin", signer=handoff["origin_issuer"],
                     issuer=issuer, latest=args.evaluation_time, label="statistical proof origin")
    payload = _signing_body(args.handoff_sha256, handoff, origin_attestation_sha256=args.origin_attestation_sha256)
    with Path(args.destination).open("xb") as output:
        output.write(payload)
    return {"status": "AWAITING_REVIEW_SIGNATURE", "review_payload_sha256": raw_digest(payload)}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    origin = commands.add_parser("prepare-origin")
    for name in ("publication", "replay", "destination"):
        origin.add_argument(f"--{name}", type=Path, required=True)
    for name in ("publication-sha256", "request-sha256", "manifest-sha256", "imports-sha256",
                 "geolean-revision", "origin-issuer", "review-issuer"):
        origin.add_argument(f"--{name}", required=True)
    for name in ("started-at", "finished-at"):
        origin.add_argument(f"--{name}", type=int, required=True)
    review = commands.add_parser("prepare-review")
    for name in ("handoff", "origin-attestation", "origin-signature", "destination"):
        review.add_argument(f"--{name}", type=Path, required=True)
    for name in ("handoff-sha256", "origin-attestation-sha256", "origin-public-key"):
        review.add_argument(f"--{name}", required=True)
    review.add_argument("--evaluation-time", type=int, required=True)
    args = parser.parse_args(argv)
    try:
        result = prepare_origin(args) if args.command == "prepare-origin" else prepare_review(args)
    except (VerificationError, OSError, RuntimeError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
