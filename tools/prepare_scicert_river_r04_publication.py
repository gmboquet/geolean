#!/usr/bin/env python3
"""Stage the exact approved River R04 original files and their Lean replay driver."""

import argparse
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from tools.prepare_scicert_oil_r02_publication import _read_file


APPROVAL = "geolean-river-r04-relief-approval/1"
PUBLICATION = "scicert-river-r04-relief-proof-inputs/1"
PREPARATION = "geolean-river-r04-relief-replay-preparation/1"
MANIFEST = "river-r04-relief-proof-inputs.json"
DRIVER = "RiverR04PublishedRelief.lean"
TASK = "GL-PILOT-RIVER_FORMATION-R04-BIND-REQUEST"
DECLARATIONS = (
    "GeoLean.RiverFormation.R04.ReliefPublication.Checked.manifestByteMeaning",
    "GeoLean.RiverFormation.R04.ReliefPublication.Checked.formalRequestByteMeaning",
    "GeoLean.RiverFormation.R04.ReliefOriginals.Checked.encloses",
    "GeoLean.RiverFormation.R04.SelectedRelief.checkedRelief",
)
_ROLES = ("publication_selection", "proof_request", "projection_source", "relief_request", "clock",
          "history", "accelerated_candidate", "relief_report")
_CANDIDATE = ("source_digest", "build_digest", "registry_digest")
_APPROVAL_PINS = ("publication_sha256", "selection_sha256", "proof_request_sha256", "trust_snapshot")
_ACCURACY = {"WITHIN_TOLERANCE": ".within", "OPEN": ".openBound"}
_LIMITS = Limits(bytes=4 * 1024 * 1024, nodes=96_000, depth=32)
_META_BYTES = 65_536
_CODE = "RIVER_R04_PUBLICATION"
_PIN = re.compile(r"sha256:[0-9a-f]{64}")


def _pin(value):
    return type(value) is str and _PIN.fullmatch(value) is not None


def _fields(value, names, code):
    require(type(value) is dict and value.keys() == set(names), code)
    return value


def _index(raw):
    return {"sha256": raw_digest(raw), "bytes": len(raw)}


def _open_directory(path, *, parent=None):
    return os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY, dir_fd=parent)


def _read_approval(path, expected_sha256):
    code = _CODE + "_APPROVAL"
    require(_pin(expected_sha256), code)
    directory = _open_directory(path.parent)
    try:
        raw = _read_file(directory, path.name, _META_BYTES)
    finally:
        os.close(directory)
    require(raw_digest(raw) == expected_sha256, code)
    chosen = _fields(decode(raw, _LIMITS), ("format", *_APPROVAL_PINS, "candidate", "unavailable"), code)
    require(chosen["format"] == APPROVAL and canonical(chosen, _LIMITS) == raw, code)
    candidate = _fields(chosen["candidate"], _CANDIDATE, code)
    pins = [chosen[role] for role in _APPROVAL_PINS]
    unavailable = chosen["unavailable"]
    require(all(map(_pin, [*pins, *candidate.values()])) and len(set(pins)) == len(pins)
            and type(unavailable) is list and len(unavailable) <= 256
            and all(map(_pin, unavailable)) and unavailable == sorted(set(unavailable))
            and set(unavailable).isdisjoint([*pins, *candidate.values(), expected_sha256]), code)
    return chosen


def _manifest(raw, approval):
    code = _CODE + "_MANIFEST"
    require(raw_digest(raw) == approval["publication_sha256"], code)
    manifest = _fields(decode(raw, _LIMITS), (
        "format", "status", "regime", "formal_request_task", "formal_handoff", "formal_intake", "candidate",
        "trust_snapshot", "relief_accuracy_status", "roles", "files", "native_proof_established",
        "field_qualification_established",
    ), code)
    require(canonical(manifest, _LIMITS) == raw and manifest["format"] == PUBLICATION
            and manifest["status"] == "CONDITIONAL_RELIEF_ORIGINALS_PREPARED"
            and manifest["candidate"] == approval["candidate"]
            and manifest["trust_snapshot"] == approval["trust_snapshot"]
            and type(manifest["relief_accuracy_status"]) is str and manifest["relief_accuracy_status"] in _ACCURACY
            and manifest["native_proof_established"] is manifest["field_qualification_established"] is False, code)
    roles = _fields(manifest["roles"], _ROLES, code)
    pins = set()
    for pin in roles.values():
        require(_pin(pin) and pin not in pins, code + "_ROLE")
        pins.add(pin)
    require(roles["publication_selection"] == approval["selection_sha256"]
            and roles["proof_request"] == approval["proof_request_sha256"]
            and approval["publication_sha256"] not in pins and pins.isdisjoint(approval["unavailable"]), code + "_ROLE")
    files = _fields(manifest["files"], pins, code + "_FILES")
    total = len(raw)
    for pin, ref in files.items():
        _fields(ref, ("path", "sha256", "bytes"), code + "_FILES")
        require(ref["path"] == "objects/" + pin[7:] and ref["sha256"] == pin
                and type(ref["bytes"]) is int and ref["bytes"] > 0, code + "_FILES")
        total += ref["bytes"]
    require(total <= _LIMITS.bytes, code + "_BUDGET")
    return manifest


def _read_publication(path, approval):
    code = _CODE + "_FILES"
    require(path.name == MANIFEST, code)
    package = _open_directory(path.parent)
    try:
        raw = _read_file(package, MANIFEST, _META_BYTES)
        manifest = _manifest(raw, approval)
        objects = _open_directory("objects", parent=package)
        try:
            files = manifest["files"]
            expected = {pin[7:] for pin in files}
            require(set(os.listdir(package)) == {MANIFEST, "objects"} and set(os.listdir(objects)) == expected, code)
            contents = {}
            for pin, ref in files.items():
                body = _read_file(objects, pin[7:], ref["bytes"])
                require(len(body) == ref["bytes"] and raw_digest(body) == pin, code, pin)
                # Include_str transports UTF-8 encoded through a Lean String.
                body.decode("utf-8", errors="strict")
                contents[pin] = body
            require(set(os.listdir(package)) == {MANIFEST, "objects"} and set(os.listdir(objects)) == expected, code)
        finally:
            os.close(objects)
    finally:
        os.close(package)
    return raw, manifest, contents


def _lean_source(manifest, approval):
    def literal(value):
        return '"' + value + '"'

    def original(role):
        pin = manifest["roles"][role]
        return f'original "{pin}" (include_str "objects/{pin[7:]}")'

    candidate = ", ".join(literal(approval["candidate"][role]) for role in _CANDIDATE)
    unavailable = ", ".join(map(literal, approval["unavailable"]))
    source = f'''import GeoLean.RiverFormation.R04.ReliefPublication

namespace GeoLean.RiverFormation.R04.SelectedRelief

open ReliefPublication
set_option maxRecDepth 30000
set_option maxHeartbeats 72000000

private def original (pin content : String) : Original := ⟨pin, content.toUTF8.data.toList⟩

private def approval : Approval :=
  ⟨"{approval["publication_sha256"]}", "{approval["selection_sha256"]}", "{approval["proof_request_sha256"]}",
    ⟨{candidate}⟩, "{approval["trust_snapshot"]}", [{unavailable}]⟩

private def documents : Documents where
  manifest := original "{approval["publication_sha256"]}" (include_str "{MANIFEST}")
  selection := {original("publication_selection")}
  proofRequest := {original("proof_request")}
  projectionSource := {original("projection_source")}
  relief := {{
    request := {original("relief_request")}
    clock := {original("clock")}
    history := {original("history")}
    candidate := {original("accelerated_candidate")}
    report := {original("relief_report")}
  }}

#eval do
  match check approval documents {{}} with
  | .ok checked =>
    unless checked.relief.report.accuracy = ReliefOriginals.Accuracy{_ACCURACY[manifest["relief_accuracy_status"]]} do
      throw (IO.userError "The River R04 publication decision differs from the selected manifest")
    IO.println "River R04 exact publication matched: {manifest["relief_accuracy_status"]}"
  | .error _ => throw (IO.userError "The selected River R04 publication was rejected")

theorem checkedRelief :
    (match ReliefOriginals.check documents.relief.pins documents.relief {{}} with
     | .ok checked => some checked.report.accuracy
     | .error _ => none) = some {_ACCURACY[manifest["relief_accuracy_status"]]} := by
  decide +kernel

end GeoLean.RiverFormation.R04.SelectedRelief

'''
    source += "".join(f"#print axioms {name}\n" for name in DECLARATIONS)
    return source.encode("utf-8")


def stage_publication(publication, approval_path, approval_sha256, output):
    """Write a fresh replay input directory. No compiler is executed here."""
    output = Path(output)
    require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
    approval = _read_approval(Path(approval_path), approval_sha256)
    raw, manifest, contents = _read_publication(Path(publication), approval)
    source = _lean_source(manifest, approval)
    receipt = {
        "format": PREPARATION, "status": "ORIGINALS_STAGED_FOR_KERNEL_REPLAY", "task_id": TASK,
        "publication_sha256": approval["publication_sha256"], "approval_sha256": approval_sha256,
        "selection_sha256": approval["selection_sha256"], "proof_request_sha256": approval["proof_request_sha256"],
        "candidate": approval["candidate"], "trust_snapshot": approval["trust_snapshot"],
        "proof_source": {"path": DRIVER, **_index(source)}, "originals": manifest["files"],
        "audit_declarations": list(DECLARATIONS),
        "kernel_checked": False, "witness_authority_established": False, "field_qualification_established": False,
    }
    preparation = canonical(receipt, _LIMITS)
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".river-r04-prepare-", dir=output.parent) as temporary:
        stage = Path(temporary) / "prepared"
        objects = stage / "objects"
        objects.mkdir(parents=True)
        for pin, body in contents.items():
            (objects / pin[7:]).write_bytes(body)
        (stage / MANIFEST).write_bytes(raw)
        (stage / DRIVER).write_bytes(source)
        (stage / "preparation.json").write_bytes(preparation)
        require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
        stage.rename(output)
    return receipt


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("publication", "approval", "output"):
        parser.add_argument(f"--{role}", type=Path, required=True)
    parser.add_argument("--approval-sha256", required=True)
    args = parser.parse_args(argv)
    try:
        receipt = stage_publication(args.publication, args.approval, args.approval_sha256, args.output)
        print(raw_digest(canonical(receipt, _LIMITS)))
    except (OSError, VerificationError, ValueError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
