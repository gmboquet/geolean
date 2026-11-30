"""Verify retained W39 proof originals and stage an empirical or signed SciCert return."""

import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from geolean.core import owned_library, proof_environment
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_audit import audit_declaration
from geolean.core.store import ContentStore
from tools import prepare_scicert_w39_return as preparation
from tools.replay_fixed_campaign import AUDIT_DOMAIN, verify_signature


WIRE = preparation.WIRE
LIMITS = preparation.LIMITS
MAX_TOTAL = 512 * 1024 * 1024
CODE = "W39_RETURN_ASSEMBLY"
COMMAND_FIELDS = ("proof_environment_sha256", "compiler_sha256", "fixture_sha256", "proof_source_sha256",
                  "proof_object_sha256")
PROOF_FIELDS = (*COMMAND_FIELDS[1:], "import_inventory_sha256", "axiom_log_sha256", "command_sha256")
CONTEXT_FIELDS = (
    "check_id", "candidate", "source_commit", "profile", "publication_sha256", "proof_request_sha256",
    "original_inventory_sha256", "execution_sha256", "geolean_revision", "proof_environment_sha256",
    "claims", "upstream", "remaining_premises", "owned_imports",
)
APPROVAL_FIELDS = (
    "check_id", "publication_sha256", "candidate", "geolean_revision", "proof_environment_sha256",
    "claims", "upstream", "remaining_premises", "owned_imports",
)
_KEY = re.compile(r"[0-9a-f]{64}")
_ROLES = {"protocol-commitment", "risk-allocation", "origin", "review", "withdrawal"}


def _fields(value, names, label):
    require(type(value) is dict and value.keys() == set(names), CODE + "_" + label)
    return value


def _checked(raw, names, label, *, limits=LIMITS):
    value = _fields(decode(raw, limits), names, label)
    require(canonical(value, limits) == raw, CODE + "_" + label)
    return value


def _pin(value):
    return type(value) is str and preparation.SHA256.fullmatch(value) is not None


def _trust(path, pin, now, max_age):
    record = decode(preparation._read(path, pin, LIMITS.bytes), LIMITS)
    required = {"as_of", "expires_at", "issuers"}
    require(type(record) is dict and required <= record.keys() <= required | {"format", "withdrawn", "advisories"}
            and record.get("format", "scicert-trust-snapshot/0.1") == "scicert-trust-snapshot/0.1", CODE + "_TRUST")
    low, high, issuers = (record[name] for name in ("as_of", "expires_at", "issuers"))
    require(all(type(value) is int for value in (low, high, now, max_age)) and 0 <= low <= now <= high
            and 0 <= now - low <= max_age and type(issuers) is dict, CODE + "_TRUST")
    for name, issuer in issuers.items():
        _fields(issuer, ("public_key", "purposes", "valid_from", "valid_until"), "ISSUER")
        purposes, key = issuer["purposes"], issuer["public_key"]
        require(name and type(key) is str and _KEY.fullmatch(key) and type(purposes) is list
                and all(type(role) is str and role in _ROLES for role in purposes)
                and len(set(purposes)) == len(purposes) and type(issuer["valid_from"]) is int
                and type(issuer["valid_until"]) is int and 0 <= issuer["valid_from"] <= issuer["valid_until"],
                CODE + "_ISSUER", name)
    withdrawn, advisories = (record.get(name, []) for name in ("withdrawn", "advisories"))
    require(all(type(values) is list and all(type(value) is str for value in values)
                for values in (withdrawn, advisories)), CODE + "_TRUST")
    blocked = set(withdrawn) | set(advisories)
    canonical_snapshot = {"as_of": low, "expires_at": high, "issuers": issuers,
                          "withdrawn": sorted(set(withdrawn)), "advisories": sorted(set(advisories))}
    identity = raw_digest(AUDIT_DOMAIN + canonical(canonical_snapshot, LIMITS))
    require({identity, pin}.isdisjoint(blocked), CODE + "_RESTRICTED")
    return issuers, blocked, identity


def _attachment(root, pin, maximum, blocked):
    require(_pin(pin), CODE + "_ORIGINAL")
    require(pin not in blocked, CODE + "_RESTRICTED", pin)
    return preparation._read(root / "store" / "attachment" / pin[7:9] / pin[9:], pin, maximum)


def _signing_payload(handoff, pin, origin_attestation=None):
    role = "review" if origin_attestation is not None else "origin"
    statement = {"format": f"{WIRE}-{role}/1", "handoff_sha256": pin, "publication_sha256": handoff["publication_sha256"],
                 "replay_sha256": handoff["replay_sha256"]}
    if origin_attestation is not None:
        statement["origin_attestation_sha256"] = origin_attestation
    return canonical(statement, LIMITS)


def _load_replay(capture, capture_pin, blocked, evaluation_time):
    record = _checked(preparation._read(capture / "capture.json", capture_pin, LIMITS.bytes), (
        "format", "task_id", "status", "binding_sha256", "replay_sha256", "compiler_measurement_sha256", "observed_utc",
    ), "CAPTURE")
    require(record["format"] == preparation.CAPTURE and record["status"] in preparation.CAPTURE_STATUSES,
            CODE + "_CAPTURE")
    replay_pin = record["replay_sha256"]
    replay_raw = _attachment(capture, replay_pin, LIMITS.bytes, blocked)
    replay = decode(replay_raw, LIMITS)
    require(type(replay) is dict and type(replay.get("check_id")) is str
            and replay["check_id"] in preparation.CLAIMS, CODE + "_REPLAY")
    check = replay["check_id"]
    syntax = ("public_check_sha256",) if check == "W39-LANG01" else ()
    context_fields = (*CONTEXT_FIELDS, *syntax)
    _fields(replay, ("format", "status", "exit_code", "started_at", "finished_at", "named_axiom_audits",
                     *context_fields, *PROOF_FIELDS), "REPLAY")
    started, finished = replay["started_at"], replay["finished_at"]
    require(canonical(replay, LIMITS) == replay_raw and replay["format"] == f"{WIRE}-checked-replay/2"
            and replay["status"] == "COMPLETED" and type(replay["exit_code"]) is int and replay["exit_code"] == 0
            and type(started) is type(finished) is int and 0 < started <= finished <= evaluation_time
            and record["observed_utc"] == {"started_at": started, "finished_at": finished}
            and record["task_id"] == f"GL-{check}-HANDOFF"
            and all(type(replay[name]) is str and preparation.REVISION.fullmatch(replay[name])
                    for name in ("source_commit", "geolean_revision")), CODE + "_REPLAY")
    return record, replay, replay_raw, context_fields


def _protected_pins(handoff, record, blocked, *reserved):
    check = handoff["check_id"]
    syntax = ("public_check_sha256",) if check == "W39-LANG01" else ()
    candidate = _fields(handoff["candidate"], ("source_digest", "build_digest", "registry_digest"), "CANDIDATE")
    premises = handoff["remaining_premises"]
    require(type(premises) is list and 0 < len(premises) <= 128
            and all(type(line) is str and 0 < len(line) <= 4096 and line.strip() == line for line in premises)
            and len(set(premises)) == len(premises), CODE + "_PREMISES")
    owned = _fields(handoff["owned_imports"], ("manifest_sha256", "library_binding_sha256", "checker_build", "registry"),
                    "IMPORTS")
    claims = _fields(handoff["claims"], preparation.CLAIMS[check], "CLAIMS")
    for role, declaration in preparation.CLAIMS[check].items():
        row = _fields(claims[role], ("declaration", "statement_sha256"), "CLAIMS")
        require(row["declaration"] == declaration, CODE + "_CLAIMS", role)
    upstream = _fields(handoff["upstream"], preparation.UPSTREAM, "UPSTREAM")
    for row in upstream.values():
        _fields(row, ("handoff_sha256", "proof_root_sha256"), "UPSTREAM")
    protected = (*reserved, handoff["publication_sha256"], handoff["proof_environment_sha256"],
                 *dict.fromkeys((candidate["build_digest"], candidate["source_digest"])), candidate["registry_digest"],
                 *(handoff[field] for field in syntax), *owned.values(), *(row["statement_sha256"] for row in claims.values()),
                 *(pin for row in upstream.values() for pin in row.values()), handoff["replay_sha256"],
                 *(handoff[field] for field in PROOF_FIELDS))
    context_pins = tuple(handoff[key] for key in ("proof_request_sha256", "original_inventory_sha256", "execution_sha256"))
    retained_pins = (record["binding_sha256"], record["compiler_measurement_sha256"], *context_pins)
    require(all(map(_pin, (*protected, *retained_pins))) and len(set(protected)) == len(protected), CODE + "_ALIAS")
    require(blocked.isdisjoint((*protected, *retained_pins)), CODE + "_RESTRICTED")
    return set(protected)


def _load_packet(args, blocked, trust_identity):
    capture = args.capture.resolve(strict=True)
    origin = args.origin.resolve(strict=True)
    meta = _checked(preparation._read(origin / "origin-context.json", args.origin_context_sha256, LIMITS.bytes), (
        "format", "capture_sha256", "handoff_sha256", "origin_payload_sha256",
    ), "ORIGIN")
    require(meta["format"] == preparation.ORIGIN_CONTEXT, CODE + "_ORIGIN")
    record, replay, replay_raw, context_fields = _load_replay(
        capture, meta["capture_sha256"], blocked, args.evaluation_time
    )
    handoff_pin = meta["handoff_sha256"]
    handoff_raw = preparation._read(origin / "handoff.json", handoff_pin, LIMITS.bytes)
    handoff = _checked(handoff_raw, ("format", "status", "task_id", "replay_sha256", "origin_issuer", "review_issuer",
                                    *context_fields, *PROOF_FIELDS), "HANDOFF")
    require(handoff["format"] == f"{WIRE}-handoff/2" and handoff["status"] == "COMPLETED"
            and all(type(handoff[name]) is str and handoff[name] for name in ("origin_issuer", "review_issuer"))
            and all(record[name] == handoff[name] for name in ("task_id", "replay_sha256"))
            and all(replay[name] == handoff[name] for name in (*context_fields, *PROOF_FIELDS)), CODE + "_HANDOFF")
    origin_payload = preparation._read(origin / "origin-payload.json", meta["origin_payload_sha256"], LIMITS.bytes)
    require(origin_payload == _signing_payload(handoff, handoff_pin), CODE + "_ORIGIN")
    occupied = _protected_pins(handoff, record, blocked, handoff_pin, trust_identity,
                               meta["capture_sha256"], args.origin_context_sha256)
    return capture, record, handoff, handoff_pin, handoff_raw, replay, replay_raw, origin_payload, occupied


def _proof_originals(capture, handoff, replay, replay_raw, record, occupied, blocked):
    originals = {handoff["replay_sha256"]: replay_raw}
    total = len(replay_raw)

    def original(pin, maximum=preparation.MAX_ORIGINAL):
        nonlocal total
        raw = _attachment(capture, pin, min(maximum, MAX_TOTAL - total), blocked)
        originals[pin] = raw
        total += len(raw)
        return raw

    command = _checked(original(handoff["command_sha256"], LIMITS.bytes),
                       ("format", "argv", *COMMAND_FIELDS), "COMMAND")
    require(command["format"] == f"{WIRE}-command/1" and all(command[key] == handoff[key] for key in COMMAND_FIELDS)
            and type(command["argv"]) is list and 0 < len(command["argv"]) <= 256
            and all(type(arg) is str and len(arg) <= 4096 for arg in command["argv"]) and command["argv"][0].strip(),
            CODE + "_COMMAND")
    # The compiler measurement is retained in the capture package. The consumer takes the scoped command and replay.
    measurement = decode(_attachment(capture, record["compiler_measurement_sha256"], LIMITS.bytes, blocked), LIMITS)
    diagnostic_raw = original(handoff["axiom_log_sha256"], 2 * 1024 * 1024)
    require(type(measurement) is dict and measurement.get("kind") == "input"
            and measurement["argv"] == command["argv"] and measurement["returncode"] == 0
            and measurement["timed_out"] is False and measurement["compiler_sha256"] == command["compiler_sha256"]
            and measurement["source_sha256"] == command["proof_source_sha256"]
            and measurement["object_sha256"] == command["proof_object_sha256"]
            and measurement["environment_sha256"] == command["proof_environment_sha256"]
            and measurement["diagnostics_sha256"] == raw_digest(diagnostic_raw)
            and measurement["execution_sha256"] == raw_digest(canonical({key: value for key, value in measurement.items()
                                                                         if key != "execution_sha256"}, LIMITS)),
            CODE + "_MEASUREMENT")
    diagnostics = diagnostic_raw.decode("utf-8")
    require(replay["named_axiom_audits"] == {
        role: audit_declaration(diagnostics, row["declaration"]) for role, row in handoff["claims"].items()
    } and all(row["passed"] for row in replay["named_axiom_audits"].values()), CODE + "_AUDIT")
    env_raw = original(handoff["proof_environment_sha256"], proof_environment.MAX_MANIFEST)
    environment = decode(env_raw)
    proof_environment._metadata(environment)
    compiler = environment["inventory"][environment["compiler"]["relative_path"]]
    require(proof_environment.canonical(environment) == env_raw and compiler["sha256"] == handoff["compiler_sha256"]
            and 0 < compiler["bytes"] <= preparation.MAX_ORIGINAL
            and len(original(handoff["compiler_sha256"], compiler["bytes"])) == compiler["bytes"], CODE + "_ENVIRONMENT")
    original(handoff["proof_source_sha256"])
    original(handoff["proof_object_sha256"])
    for row in handoff["claims"].values():
        original(row["statement_sha256"], LIMITS.bytes)
    for row in handoff["upstream"].values():
        for pin in row.values():
            original(pin)

    context = {key: handoff[key] for key in CONTEXT_FIELDS}
    if handoff["check_id"] == "W39-LANG01":
        context["public_check_sha256"] = handoff["public_check_sha256"]
    require(original(handoff["fixture_sha256"], LIMITS.bytes) == canonical({"format": f"{WIRE}-fixture/2", **context}, LIMITS),
            CODE + "_FIXTURE")
    imports = _checked(original(handoff["import_inventory_sha256"], LIMITS.bytes), (
        "format", "proof_environment_sha256", "compiler_sha256", "owned_library_manifest_sha256", "modules",
    ), "IMPORTS")
    owned = handoff["owned_imports"]
    library_pin = owned["manifest_sha256"]
    library_raw = original(library_pin, owned_library.METADATA_LIMITS.bytes)
    library = owned_library._validate_metadata(decode(library_raw, owned_library.METADATA_LIMITS))
    binding, objects = library["binding"], library["objects"]
    pairs = {name: {"source_sha256": binding["sources"][name], "object_sha256": objects[name]["sha256"]}
             for name in binding["modules"]}
    require(imports["format"] == f"{WIRE}-imports/2" and imports["owned_library_manifest_sha256"] == library_pin
            and imports["proof_environment_sha256"] == handoff["proof_environment_sha256"] == binding["base_environment"]
            and imports["compiler_sha256"] == handoff["compiler_sha256"] == binding["compiler_sha256"]
            and all(owned[name] == binding[name] for name in ("checker_build", "registry"))
            and all(row["compiler"] == environment["compiler"]["version"] for row in library["compilations"])
            and canonical(library, owned_library.METADATA_LIMITS) == library_raw
            and raw_digest(canonical(binding, owned_library.METADATA_LIMITS)) == owned["library_binding_sha256"]
            and imports["modules"] == pairs, CODE + "_IMPORTS")
    source_pins = set(binding["sources"].values())
    object_pins = {entry["sha256"] for entry in objects.values()}
    require(source_pins.isdisjoint(occupied | object_pins) and object_pins.isdisjoint(occupied), CODE + "_ALIAS")
    for pin in sorted(source_pins):
        original(pin, owned_library.METADATA_LIMITS.bytes)
    for entry in objects.values():
        require(len(original(entry["sha256"], entry["bytes"])) == entry["bytes"], CODE + "_IMPORTS")
    occupied.update(source_pins | object_pins)
    return originals


def _issuer_dependencies(signer, issuer):
    key = issuer["public_key"]
    return {signer, "issuer:" + signer, key, "issuer-key:" + key, raw_digest(bytes.fromhex(key))}


def _authenticate(args, handoff_pin, signer, role, issuer, payload, earliest, blocked, occupied):
    pin = getattr(args, f"{role}_attestation_sha256")
    raw = preparation._read(getattr(args, f"{role}_attestation"), pin, LIMITS.bytes)
    envelope = _checked(raw, ("subject", "purpose", "signer_id", "issued_at", "payload", "signature"), "ATTESTATION")
    time = envelope["issued_at"]
    require(type(time) is int and earliest <= time <= args.evaluation_time
            and args.evaluation_time - time <= args.max_age, CODE + "_TIME", role)
    signature_pin = _fields(envelope["signature"], ("sha256", "bytes", "media_type"), "ATTESTATION")["sha256"]
    signature = preparation._read(getattr(args, f"{role}_signature"), signature_pin, 64)
    payload_pin = raw_digest(payload)
    ids = {pin, payload_pin, signature_pin}
    require(len(signature) == 64 and len(ids) == 3 and ids.isdisjoint(occupied), CODE + "_ALIAS", role)
    require(blocked.isdisjoint(ids | _issuer_dependencies(signer, issuer)), CODE + "_RESTRICTED", role)
    verify_signature((raw, payload, signature), subject=handoff_pin, purpose=role, signer=signer, issuer=issuer,
                     latest=args.evaluation_time, label=f"W39 {role}")
    occupied.update(ids)
    return time, {pin: raw, payload_pin: payload, signature_pin: signature}


def _authenticated_origin(args):
    issuers, blocked, trust_identity = _trust(args.trust_snapshot, args.trust_sha256, args.evaluation_time, args.max_age)
    capture, record, handoff, pin, raw, replay, replay_raw, payload, occupied = _load_packet(args, blocked, trust_identity)
    author, reviewer = (handoff[name] for name in ("origin_issuer", "review_issuer"))
    require(author != reviewer and author in issuers and reviewer in issuers
            and issuers[author]["public_key"] != issuers[reviewer]["public_key"]
            and "origin" in issuers[author]["purposes"] and "review" in issuers[reviewer]["purposes"],
            CODE + "_INDEPENDENCE")
    require(blocked.isdisjoint(_issuer_dependencies(reviewer, issuers[reviewer])), CODE + "_RESTRICTED", "review")
    originals = _proof_originals(capture, handoff, replay, replay_raw, record, occupied, blocked)
    auth_time, attested = _authenticate(args, pin, author, "origin", issuers[author], payload, replay["finished_at"],
                                        blocked, occupied)
    originals.update(attested)
    originals[pin] = raw
    review_payload = _signing_payload(handoff, pin, args.origin_attestation_sha256)
    return handoff, pin, auth_time, originals, review_payload, issuers[reviewer], blocked, occupied


def prepare_review(args):
    """Write the exact independent review body after authenticating the origin."""
    _, pin, _, _, payload, *_ = _authenticated_origin(args)
    with args.destination.open("xb") as stream:
        stream.write(payload)
    return {"status": "AWAITING_REVIEW_SIGNATURE", "handoff_sha256": pin, "review_payload_sha256": raw_digest(payload)}


def assemble(args):
    """Authenticate both roles before publishing the case approval and its exact proof closure."""
    handoff, pin, origin_time, originals, review_payload, reviewer, blocked, occupied = _authenticated_origin(args)
    _, review = _authenticate(args, pin, handoff["review_issuer"], "review", reviewer, review_payload, origin_time,
                              blocked, occupied)
    originals.update(review)
    approval = {"format": f"{WIRE}-approval/2", **{key: handoff[key] for key in APPROVAL_FIELDS},
                "handoff_sha256": pin, "origin_attestation_sha256": args.origin_attestation_sha256,
                "review_attestation_sha256": args.review_attestation_sha256}
    if handoff["check_id"] == "W39-LANG01":
        approval["public_check_sha256"] = handoff["public_check_sha256"]
    return _publish(args.destination, approval, originals, occupied, blocked,
                    status="FORMAL_RETURN_ASSEMBLED", handoff_sha256=pin)


def assemble_empirical(args):
    """Stage the host-pinned replay closure from a checked capture without signer inputs."""
    _, blocked, trust_identity = _trust(args.trust_snapshot, args.trust_sha256, args.evaluation_time, args.max_age)
    capture = args.capture.resolve(strict=True)
    record, replay, replay_raw, _ = _load_replay(capture, args.capture_sha256, blocked, args.evaluation_time)
    handoff = {**replay, "replay_sha256": record["replay_sha256"]}
    occupied = _protected_pins(handoff, record, blocked, trust_identity, args.capture_sha256)
    originals = _proof_originals(capture, handoff, replay, replay_raw, record, occupied, blocked)
    approval = {"format": f"{WIRE}-empirical-approval/1", "replay_sha256": record["replay_sha256"],
                **{key: replay[key] for key in APPROVAL_FIELDS}}
    if replay["check_id"] == "W39-LANG01":
        approval["public_check_sha256"] = replay["public_check_sha256"]
    return _publish(args.destination, approval, originals, occupied, blocked,
                    status="EMPIRICAL_RETURN_ASSEMBLED", replay_sha256=record["replay_sha256"])


def _publish(destination, approval, originals, occupied, blocked, *, status, **identity):
    raw = canonical(approval, LIMITS)
    approval_pin = raw_digest(raw)
    require(approval_pin not in occupied, CODE + "_ALIAS")
    require(approval_pin not in blocked, CODE + "_RESTRICTED")
    require(len(raw) + sum(map(len, originals.values())) <= MAX_TOTAL, CODE + "_LIMIT")
    target = destination.absolute()
    require(not target.exists() and not target.is_symlink(), CODE + "_OUTPUT_EXISTS")
    with TemporaryDirectory(prefix=".w39-formal-", dir=target.parent) as temporary:
        bundle = Path(temporary) / "formal"
        store = ContentStore(bundle / "store")
        for original in originals.values():
            store.put_attachment(original)
        (bundle / "approval.json").write_bytes(raw)
        require(not target.exists() and not target.is_symlink(), CODE + "_OUTPUT_EXISTS")
        bundle.rename(target)
    return {"status": status, "check_id": approval["check_id"], **identity,
            "approval_sha256": approval_pin, "intake_directory": f"w39/formal/{approval['check_id'].lower()}"}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("prepare-review", "assemble", "assemble-empirical"):
        command = commands.add_parser(name)
        for key in ("capture", "trust-snapshot", "destination"):
            command.add_argument(f"--{key}", type=Path, required=True)
        command.add_argument("--trust-sha256", required=True)
        for key in ("evaluation-time", "max-age"):
            command.add_argument(f"--{key}", type=int, required=True)
        if name == "assemble-empirical":
            command.add_argument("--capture-sha256", required=True)
            command.set_defaults(operation=assemble_empirical)
        else:
            for key in ("origin", "origin-attestation", "origin-signature"):
                command.add_argument(f"--{key}", type=Path, required=True)
            for key in ("origin-context-sha256", "origin-attestation-sha256"):
                command.add_argument(f"--{key}", required=True)
            command.set_defaults(operation=prepare_review if name == "prepare-review" else assemble)
        if name == "assemble":
            command.add_argument("--review-attestation", type=Path, required=True)
            command.add_argument("--review-attestation-sha256", required=True)
            command.add_argument("--review-signature", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        result = args.operation(args)
    except (VerificationError, OSError, ValueError, KeyError, TypeError, RuntimeError) as error:
        parser.exit(1, f"{error}\n")
    print(canonical(result, LIMITS).decode("ascii"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
