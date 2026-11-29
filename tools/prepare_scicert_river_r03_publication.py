#!/usr/bin/env python3
"""Stage an independently approved River R03 migration publication for Lean."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import stat
from tempfile import TemporaryDirectory

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from tools.prepare_scicert_oil_r02_publication import _read_file
from tools.prepare_scicert_river_r04_publication import _fields, _index, _open_directory, _pin


MANIFEST = "river-r03-migration-proof-inputs.json"
DRIVER = "RiverR03PublishedMigration.lean"
APPROVAL = "geolean-river-r03-migration-approval/1"
PREPARATION = "geolean-river-r03-migration-replay-preparation/1"
PUBLICATION = "scicert-river-r03-migration-proof-inputs/1"
HANDOFF = "GL-PILOT-RIVER_FORMATION-R03-HANDOFF"
_REQUEST = "PROOF-REQUEST-PILOT-RIVER_FORMATION-R03"
_INTAKE = "GEOLEAN-IN-PILOT-RIVER_FORMATION-R03"
_REGIME = "bank_migration_avulsion_capture"
DECLARATIONS = (
    "GeoLean.RiverFormation.R03.MigrationReceipt.receipt_exact",
    "GeoLean.RiverFormation.R03.MigrationReceipt.station_from_placement_contains",
    "GeoLean.RiverFormation.R03.MigrationReceipt.metrics_enclose",
    "GeoLean.RiverFormation.R03.MigrationReceipt.metrics_within_sound",
    "GeoLean.RiverFormation.R03.MigrationReceipt.metrics_adverse_sound",
    "GeoLean.RiverFormation.R03.MigrationPublication.Checked.reviewByteMeaning",
    "GeoLean.RiverFormation.R03.SelectedMigration.checkedMigrationReview",
)
_GEOMETRY = ("migration_request", "chart", "baseline", "forecast", "followup")
_LEAN_ROLES = (*_GEOMETRY, "authenticated_review")
_ROLES = (*_LEAN_ROLES, "formal_request", "review_selection", "trust_original", "protocol", "survey_archive")
_SIGNERS = ("protocol_commitment", "forecast_origin", "forecast_receipt", "survey_release")
_SIGNED_PINS = ("attestation_sha256", "payload_sha256", "signature_sha256")
_CANDIDATE = ("source_digest", "build_digest", "registry_digest")
_APPROVED = ("publication_sha256", "review_selection", "formal_request", "authenticated_review", "trust_snapshot")
_STATES = ("OPEN", "ADVERSE", "CONDITIONAL_WITHIN_LIMITS")
_META = Limits(bytes=4 * 1024 * 1024, depth=32, nodes=96_000)
_ARCHIVE_BYTES = 128 * 1024 * 1024
_CODE = "RIVER_R03_PUBLICATION"
_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:/-]{0,127}")


def _candidate_pins(candidate):
    source, build, registry = (candidate[key] for key in _CANDIDATE)
    return (source, registry) if source == build else (source, build, registry)


def _approval(path, pin):
    code = _CODE + "_APPROVAL"
    require(_pin(pin), code)
    folder = _open_directory(path.parent)
    try:
        raw = _read_file(folder, path.name, _META.bytes)
    finally:
        os.close(folder)
    require(raw_digest(raw) == pin, code)
    value = _fields(decode(raw, _META), ("format", *_APPROVED, "candidate", "unavailable"), code)
    require(value["format"] == APPROVAL and canonical(value, _META) == raw, code)
    candidate = _fields(value["candidate"], _CANDIDATE, code)
    require(all(map(_pin, candidate.values())), code)
    pins = [pin, *(value[key] for key in _APPROVED), *_candidate_pins(candidate)]
    unavailable = value["unavailable"]
    require(all(map(_pin, pins)) and len(set(pins)) == len(pins)
            and type(unavailable) is list and len(unavailable) <= 256 and all(map(_pin, unavailable))
            and unavailable == sorted(set(unavailable)) and set(unavailable).isdisjoint(pins), code)
    return raw, value


def _manifest(raw, approved):
    code = _CODE + "_MANIFEST"
    require(raw_digest(raw) == approved["publication_sha256"], code)
    expected = {
        "format": PUBLICATION, "status": "AUTHENTICATED_MIGRATION_ORIGINALS_PREPARED",
        "regime": _REGIME, "formal_request_task": _REQUEST, "formal_handoff": HANDOFF, "formal_intake": _INTAKE,
        "candidate": approved["candidate"], "trust_snapshot_sha256": approved["trust_snapshot"],
    }
    scope_flags = ("native_proof_established", "topology_qualification_established", "field_qualification_established")
    manifest = _fields(decode(raw, _META), (*expected, *scope_flags, "comparison_status", "prospective",
                         "formal_request_candidate_bound", "roles", "ordered_geometry", "attestations",
                         "survey_archive_projection", "comparison_provider", "files"), code)
    require(canonical(manifest, _META) == raw and all(manifest[key] == value for key, value in expected.items())
            and manifest["comparison_status"] in _STATES and type(manifest["prospective"]) is bool
            and type(manifest["formal_request_candidate_bound"]) is bool
            and all(manifest[key] is False for key in scope_flags), code)
    roles = _fields(manifest.get("roles"), _ROLES, code + "_ROLES")
    require(all(map(_pin, roles.values())) and all(roles[role] == approved[role] for role in
                ("formal_request", "review_selection", "authenticated_review"))
            and manifest.get("ordered_geometry") == [roles[role] for role in _GEOMETRY], code + "_ROLES")
    archive = _fields(manifest.get("survey_archive_projection"), (
        "archive_sha256", "archive_bytes", "layer", "projected_crs", "feature_ids", "empty_feature_ids",
        "centerlines_sha256",
    ), code + "_ARCHIVE")
    provider = manifest.get("comparison_provider")
    require(archive["archive_sha256"] == roles["survey_archive"] and _pin(archive["centerlines_sha256"])
            and type(archive["layer"]) is str and _ID.fullmatch(archive["layer"])
            and type(provider) is str and _ID.fullmatch(provider), code + "_ARCHIVE")
    signed = _fields(manifest.get("attestations"), _SIGNERS, code + "_ATTESTATIONS")
    pins = list(roles.values())
    for receipt in signed.values():
        _fields(receipt, ("issuer", "issued_at", *_SIGNED_PINS), code + "_ATTESTATIONS")
        pins.extend(receipt[key] for key in _SIGNED_PINS)
    outside = [approved["publication_sha256"], approved["trust_snapshot"], archive["centerlines_sha256"],
               *_candidate_pins(approved["candidate"])]
    require(all(map(_pin, pins)) and len(set(pins + outside)) == len(pins + outside)
            and set(approved["unavailable"]).isdisjoint(pins + outside), code + "_ROLES")
    files = _fields(manifest.get("files"), pins, code + "_FILES")
    total = 0
    for pin, ref in files.items():
        _fields(ref, ("path", "sha256", "bytes"), code + "_FILES")
        bound = _ARCHIVE_BYTES if pin == roles["survey_archive"] else _META.bytes
        require(ref["path"] == "objects/" + pin[7:] and ref["sha256"] == pin and type(ref["bytes"]) is int
                and 0 < ref["bytes"] <= bound, code + "_FILES", pin)
        total += ref["bytes"]
    require(total <= _ARCHIVE_BYTES + 48 * 1024 * 1024
            and files[roles["survey_archive"]]["bytes"] == archive["archive_bytes"], code + "_FILES")
    return manifest


def _formal_request(raw, manifest):
    code = _CODE + "_FORMAL_REQUEST"
    request = decode(raw, _META)
    expected = {"format": "scicert-formal-proof-request/1", "task_id": _REQUEST, "case": "RIVER_FORMATION",
                "regime_cell": _REGIME, "interface": "PILOT-RIVER_FORMATION-R03",
                "requested_handoff": HANDOFF, "scicert_intake_task": _INTAKE}
    require(type(request) is dict and all(request.get(key) == value for key, value in expected.items()), code)
    scope = request.get("scope")
    require(type(scope) is dict and "installed_candidate" in scope, code)
    candidate = scope["installed_candidate"]
    require((candidate is not None) is manifest["formal_request_candidate_bound"]
            and (candidate is None or candidate == manifest["candidate"]), _CODE + "_FORMAL_CANDIDATE")


def _measure_original(folder, name, size, pin):
    code = _CODE + "_FILES"
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    with os.fdopen(os.open(name, flags, dir_fd=folder), "rb") as stream:
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size == size, code, pin)
        remaining, observed = size, sha256()
        while remaining:
            chunk = stream.read(min(remaining, 1024 * 1024))
            require(bool(chunk), code, pin)
            observed.update(chunk)
            remaining -= len(chunk)
        require(not stream.read(1), code, pin)
        after = os.fstat(stream.fileno())
        attributes = ("st_dev", "st_ino", "st_mode", "st_nlink", "st_size", "st_mtime_ns", "st_ctime_ns")
        require(all(getattr(before, key) == getattr(after, key) for key in attributes)
                and "sha256:" + observed.hexdigest() == pin, code, pin)


def _read_publication(path, approved):
    code = _CODE + "_FILES"
    require(path.name == MANIFEST, code)
    package = _open_directory(path.parent)
    try:
        raw = _read_file(package, path.name, _META.bytes)
        manifest = _manifest(raw, approved)
        objects = _open_directory("objects", parent=package)
        try:
            roster = {pin[7:] for pin in manifest["files"]}
            require(set(os.listdir(package)) == {MANIFEST, "objects"} and set(os.listdir(objects)) == roster, code)
            roles = manifest["roles"]
            retained = {roles[role] for role in _LEAN_ROLES}
            formal_pin = roles["formal_request"]
            formal_size = manifest["files"][formal_pin]["bytes"]
            formal = _read_file(objects, formal_pin[7:], formal_size)
            require(len(formal) == formal_size and raw_digest(formal) == formal_pin, code, formal_pin)
            _formal_request(formal, manifest)
            inputs = {}
            for pin, ref in manifest["files"].items():
                size = ref["bytes"]
                if pin in retained:
                    body = _read_file(objects, pin[7:], size)
                    require(len(body) == size and raw_digest(body) == pin and body.isascii(), code, pin)
                    inputs[pin] = body
                elif pin != formal_pin:
                    _measure_original(objects, pin[7:], size, pin)
            require(set(os.listdir(package)) == {MANIFEST, "objects"} and set(os.listdir(objects)) == roster, code)
            followup = decode(inputs[roles["followup"]], _META)
            require(type(followup) is dict and type(followup.get("lines_m")) is list
                    and raw_digest(canonical(followup["lines_m"], _META))
                    == manifest["survey_archive_projection"]["centerlines_sha256"], _CODE + "_CENTERLINES")
            review = decode(inputs[roles["authenticated_review"]], _META)
            expected = {
                "format": "scicert-river-r03-authenticated-migration-review/2",
                "candidate": approved["candidate"], "protocol_sha256": manifest["roles"]["protocol"],
                "selection_sha256": approved["review_selection"], "trust_snapshot_sha256": approved["trust_snapshot"],
                "attestations": manifest["attestations"], "survey_archive": manifest["survey_archive_projection"],
                "comparison_provider": manifest["comparison_provider"], "status": manifest["comparison_status"],
            }
            require(type(review) is dict and all(review.get(key) == value for key, value in expected.items())
                    and review.get("prospective_forecast_issue_authenticated") is manifest["prospective"],
                    _CODE + "_REVIEW")
        finally:
            os.close(objects)
    finally:
        os.close(package)
    return raw, manifest, inputs


def _lean_source(manifest, approved):
    roles = manifest["roles"]
    archive = manifest["survey_archive_projection"]

    def literal(value):
        return '"' + value + '"'

    def original(role):
        pin = roles[role]
        return f'original "{pin}" (include_str "objects/{pin[7:]}")'

    originals = ", ".join(map(literal, manifest["ordered_geometry"]))
    candidate = ", ".join(literal(approved["candidate"][role]) for role in _CANDIDATE)
    unavailable = ", ".join(map(literal, approved["unavailable"]))
    prospective = "true" if manifest["prospective"] else "false"
    source = f'''import GeoLean.RiverFormation.R03.MigrationPublication

namespace GeoLean.RiverFormation.R03.SelectedMigration

open GeoLean.Wire MigrationOriginals MigrationPublication
set_option maxRecDepth 30000
set_option maxHeartbeats 72000000

private def original (pin content : String) : Original := ⟨pin, content.toList.map fun c => UInt8.ofNat c.toNat⟩

private def approval : Approval := {{
  originals := [{originals}]
  review := "{approved["authenticated_review"]}"
  selection := "{approved["review_selection"]}"
  protocol := "{roles["protocol"]}"
  trustSnapshot := "{approved["trust_snapshot"]}"
  candidate := ⟨{candidate}⟩
  archive := "{roles["survey_archive"]}"
  centerlines := "{archive["centerlines_sha256"]}"
  layer := "{archive["layer"]}"
  provider := "{manifest["comparison_provider"]}"
  prospective := {prospective}
  unavailable := [{unavailable}]
}}

private def documents : Documents := {{
  request := {original("migration_request")}
  chart := {original("chart")}
  baseline := {original("baseline")}
  forecast := {original("forecast")}
  followup := {original("followup")}
}}

private def comparisonStatus : Option String := do
  let checked ← check approval documents ({original("authenticated_review")}) {{}}
  let .object fields := checked.comparison | none
  let .string status ← Fields.field? fields "status" | none
  return status

theorem checkedMigrationReview : comparisonStatus = some "{manifest["comparison_status"]}" := by
  decide +kernel

end GeoLean.RiverFormation.R03.SelectedMigration

'''
    return (source + "".join(f"#print axioms {name}\n" for name in DECLARATIONS)).encode("utf-8")


def stage_publication(publication, approval, approval_sha256, output):
    """Verify the selected package and write a bounded native proof input directory."""
    output = Path(output)
    require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
    approval_raw, approved = _approval(Path(approval), approval_sha256)
    raw, manifest, contents = _read_publication(Path(publication), approved)
    source = _lean_source(manifest, approved)
    embedded = [manifest["roles"][role] for role in _LEAN_ROLES]
    receipt = {
        "format": PREPARATION, "status": "ORIGINALS_STAGED_FOR_KERNEL_REPLAY", "task_id": HANDOFF,
        "publication_sha256": approved["publication_sha256"], "approval_sha256": approval_sha256,
        "candidate": approved["candidate"], "trust_snapshot": approved["trust_snapshot"],
        "review_selection": approved["review_selection"], "formal_request": approved["formal_request"],
        "formal_request_candidate_bound": manifest["formal_request_candidate_bound"],
        "authenticated_review": approved["authenticated_review"], "comparison_status": manifest["comparison_status"],
        "proof_source": {"path": DRIVER, **_index(source)}, "originals": manifest["files"],
        "embedded_originals": embedded, "staged_originals": {pin: manifest["files"][pin] for pin in embedded},
        "audit_declarations": list(DECLARATIONS), "kernel_checked": False,
        "custody_reauthenticated": False, "topology_qualification_established": False,
        "field_qualification_established": False,
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".river-r03-prepare-", dir=output.parent) as temporary:
        stage = Path(temporary) / "prepared"
        objects = stage / "objects"
        objects.mkdir(parents=True)
        for pin, body in contents.items():
            (objects / pin[7:]).write_bytes(body)
        (stage / MANIFEST).write_bytes(raw)
        (stage / "approval.json").write_bytes(approval_raw)
        (stage / DRIVER).write_bytes(source)
        (stage / "preparation.json").write_bytes(canonical(receipt, _META))
        output.mkdir(mode=0o700)
        try:
            stage.rename(output)
        except OSError:
            output.rmdir()
            raise
    return receipt


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("publication", "approval", "output"):
        parser.add_argument(f"--{role}", type=Path, required=True)
    parser.add_argument("--approval-sha256", required=True)
    args = parser.parse_args(argv)
    try:
        receipt = stage_publication(args.publication, args.approval, args.approval_sha256, args.output)
        print(raw_digest(canonical(receipt, _META)))
    except (OSError, VerificationError, ValueError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
