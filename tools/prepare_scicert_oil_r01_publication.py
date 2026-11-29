#!/usr/bin/env python3
"""Stage the owned Oil R01 arithmetic proof from a selected SciCert publication."""

import argparse
from contextlib import ExitStack, contextmanager
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
from tempfile import TemporaryDirectory

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require


MANIFEST = "oil-r01-originals.json"
FORMAT = "scicert-oil-r01-compositional-thermal-originals-publication/1"
SELECTION = "scicert-oil-r01-compositional-thermal-publication-selection/1"
PREPARATION = "geolean-oil-r01-original-proof-preparation/1"
PROOF_SOURCE = "OilR01Original.lean"
METHOD = "GeoLean.Oil.R01.OriginalThermalBalance"
NAMESPACE = "GeoLean.SciCertOilR01"
THEOREM = NAMESPACE + ".exact_original_report"
DECLARATIONS = (THEOREM, *(METHOD + "." + field for field in (
    "matches_report_sound", "Checked.original_projection", "residual_encloses", "absolute_upper_sound",
    "within_tolerance_sound",
)))
REQUEST_TASK = "PROOF-REQUEST-PILOT-OIL-R01"
WITNESS_TASK = "PILOT-OIL-R01-WITNESS"
FORMAL_TASK = "GL-PILOT-OIL-R01-HANDOFF"
INTAKE_TASK = "GEOLEAN-IN-PILOT-OIL-R01"
BIND_TASK = "GL-PILOT-OIL-R01-BIND-REQUEST"
_REGIME = "multiphase_compositional_and_thermal"
_UPSTREAM = ("GL-W38-PIL01", "GL-W48-PIL01", "GL-W51-PIL01")
_WITNESS_INPUTS = ("proof_request", "registration", "trace", "model", "well_controls")
_ROLES = (*_WITNESS_INPUTS, "producer_selection", "balance_source", "balance")
_EVIDENCE_FLAGS = ("original_execution_established", "native_kernel_checked", "field_authority_established",
                   "independent_reference_established", "physical_qualification_established")
_WIRE = {"selected_registration": "scicert-oil-r01-compositional-thermal-registration/1",
         "original_trace": "scicert-oil-r01-compositional-thermal-trace/1",
         "result": "scicert-oil-r01-compositional-thermal-balance/1"}
_OUTWARD = "OUTWARD_POSITIVE_INTERVAL_INTEGRALS"
_CODE = "OIL_R01_SCICERT_ORIGINALS"
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_LIMITS = Limits(bytes=4_194_304, depth=16, nodes=140_000, string_chars=32_768)
_META_BYTES = 65_536
_TOTAL_BYTES = 17 * 1024 * 1024
_FILE_IDENTITY = ("st_dev", "st_ino", "st_mode", "st_nlink", "st_size", "st_mtime_ns", "st_ctime_ns")


def _pin(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def _fields(value, names, code):
    require(type(value) is dict and value.keys() == set(names), code)
    return value


def _index(data):
    return {"bytes": len(data), "sha256": raw_digest(data)}


def _read_manifest(raw, publication_pin, request_pin, candidate_pin, selection_pin):
    code = _CODE + "_MANIFEST"
    pins = (publication_pin, request_pin, candidate_pin, selection_pin)
    require(all(map(_pin, pins)) and len(set(pins)) == len(pins)
            and type(raw) is bytes and 0 < len(raw) <= _META_BYTES and raw_digest(raw) == publication_pin, code)
    manifest = _fields(decode(raw, _LIMITS), (
        "format", "status", "case_id", "regime", "task_id", "proof_request_task", "formal_handoff", "formal_intake",
        "required_upstream_handoffs", "candidate_sha256", "selection_sha256", "scope", "window_s", "decision",
        "declared_target_sha256", "roles", *_EVIDENCE_FLAGS,
    ), code)
    require(canonical(manifest, _LIMITS) == raw
            and (manifest["format"], manifest["status"], manifest["case_id"], manifest["regime"], manifest["task_id"],
                 manifest["proof_request_task"], manifest["formal_handoff"], manifest["formal_intake"],
                 manifest["candidate_sha256"], manifest["selection_sha256"])
            == (FORMAT, "ORIGINALS_PREPARED", "OIL", _REGIME, WITNESS_TASK, REQUEST_TASK, FORMAL_TASK, INTAKE_TASK,
                candidate_pin, selection_pin)
            and manifest["required_upstream_handoffs"] == [value + "-HANDOFF" for value in _UPSTREAM]
            and all(manifest[flag] is False for flag in _EVIDENCE_FLAGS), code)
    roles = _fields(manifest["roles"], _ROLES, code + "_ROLES")
    for role, ref in roles.items():
        _fields(ref, ("sha256", "bytes"), code + "_ROLES")
        maximum = _LIMITS.bytes if role in ("trace", "model", "well_controls") else _META_BYTES
        require(_pin(ref["sha256"]) and type(ref["bytes"]) is int and 0 < ref["bytes"] <= maximum, code + "_ROLES", role)
    require(roles["proof_request"]["sha256"] == request_pin and roles["producer_selection"]["sha256"] == selection_pin
            and len({ref["sha256"] for ref in roles.values()}) == len(roles)
            and sum(ref["bytes"] for ref in roles.values()) <= _TOTAL_BYTES, code + "_ROLES")
    return manifest


def _original_ref(ref, code):
    ref = _fields(ref, ("path", "sha256"), code)
    require(_pin(ref["sha256"]) and type(ref["path"]) is str and 0 < len(ref["path"]) <= 1024
            and ref["path"].isascii() and ref["path"].isprintable() and "\\" not in ref["path"], code)
    path = PurePosixPath(ref["path"])
    require(path.parts and not path.is_absolute() and ".." not in path.parts and str(path) == ref["path"], code)
    return ref


def _request_and_selection(files, manifest):
    code = _CODE + "_REQUEST"
    roles = manifest["roles"]
    request = decode(files["proof_request"], _LIMITS)
    require(type(request) is dict and request.get("format") == "scicert-formal-proof-request/1"
            and request.get("task_id") == REQUEST_TASK and request.get("case") == "OIL"
            and request.get("regime_cell") == _REGIME and request.get("interface") == "PILOT-OIL-R01"
            and request.get("requested_handoff") == FORMAL_TASK and request.get("scicert_intake_task") == INTAKE_TASK
            and request.get("wire_formats") == _WIRE, code)
    scope, publication, upstream, builder = (request.get(role) for role in (
        "scope", "publication", "upstream_receipts", "source_builder",
    ))
    require(type(scope) is dict and scope.get("adopted_model_sha256") in (None, roles["model"]["sha256"])
            and scope.get("adopted_target_sha256") == manifest["declared_target_sha256"]
            and (manifest["declared_target_sha256"] is None or _pin(manifest["declared_target_sha256"]))
            and type(publication) is dict and publication.get("task") == WITNESS_TASK
            and type(upstream) is list and all(type(item) is dict and item.keys() == {"producer", "role"}
                                                and type(item["role"]) is str and item["role"] for item in upstream)
            and tuple(item["producer"] for item in upstream) == _UPSTREAM, code)
    source_name = "examples/pilots/oil/delivery/compositional_thermal_r01.py"
    source_declaration = "examples.pilots.oil.delivery.compositional_thermal_r01.evaluate_compositional_thermal"
    require(type(builder) is dict and builder.get("declaration") == source_declaration, code)
    source = builder.get("source")
    require(type(source) is dict and source.get("path") == source_name
            and all(source.get(key) == value for key, value in roles["balance_source"].items()), code + "_SOURCE")

    code = _CODE + "_SELECTION"
    selection = _fields(decode(files["producer_selection"], _LIMITS),
                        ("format", "candidate_sha256", "originals", "withheld_originals"), code)
    inputs = _fields(selection["originals"], _WITNESS_INPUTS, code)
    withheld = selection["withheld_originals"]
    require(selection["format"] == SELECTION and selection["candidate_sha256"] == manifest["candidate_sha256"]
            and type(withheld) is list and len(withheld) <= 64, code)
    require(all(_original_ref(ref, code)["sha256"] == roles[name]["sha256"] for name, ref in inputs.items()), code)
    refs = [*inputs.values(), *(_original_ref(ref, code) for ref in withheld)]
    require(len({ref["path"] for ref in refs}) == len({ref["sha256"] for ref in refs}) == len(refs)
            and {ref["sha256"] for ref in withheld}.isdisjoint(ref["sha256"] for ref in roles.values()), code)


def _same_support(files, manifest):
    code = _CODE + "_BALANCE"
    scope = _fields(manifest["scope"], ("compartment_id", "geometry_id", "frame", "time_epoch", "energy_reference_id"), code)
    window = manifest["window_s"]
    require(all(type(value) is str and value for value in scope.values()) and type(window) is list
            and len(window) == 2 and all(type(value) is str and value for value in window), code)
    registration, trace, report = (decode(files[role], _LIMITS) for role in ("registration", "trace", "balance"))
    require(all(type(doc) is dict for doc in (registration, trace, report))
            and (registration.get("format"), trace.get("format"), report.get("format"))
            == (_WIRE["selected_registration"], _WIRE["original_trace"], _WIRE["result"])
            and all(doc.get("scope") == scope and doc.get("window_s") == window
                    and doc.get("transfer_convention") == _OUTWARD for doc in (registration, trace, report)), code)
    pins = {role: manifest["roles"][role]["sha256"] for role in ("model", "well_controls", "trace")}
    require(all(registration.get(role + "_sha256") == pin for role, pin in pins.items())
            and report.get("originals") == pins and report.get("registration_sha256") == manifest["roles"]["registration"]["sha256"]
            and report.get("decision") == manifest["decision"] and manifest["decision"] in (
                "WITHIN_TOLERANCE", "OUTSIDE_TOLERANCE", "UNRESOLVED",
            ) and report.get("native_kernel_checked") is report.get("physical_qualification_established") is False, code)


def _object_path(pin):
    return f"store/attachment/{pin[7:9]}/{pin[9:]}"


def _lean_source(roles):
    registration, trace, report = (_object_path(roles[role]["sha256"]) for role in ("registration", "trace", "balance"))
    digest_fields = ",\n    ".join(f'{field} := "{roles[role]["sha256"]}"' for role, field in (
        ("registration", "registrationSha256"), ("model", "modelSha256"), ("well_controls", "wellControlsSha256"),
        ("trace", "traceSha256"),
    ))
    audits = "\n".join(f"#print axioms {name}" for name in DECLARATIONS)
    return f'''import {METHOD}

namespace {NAMESPACE}
open {METHOD}

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

private def registrationBytes := (include_str "{registration}").toUTF8.data.toList
private def traceBytes := (include_str "{trace}").toUTF8.data.toList
private def reportBytes := (include_str "{report}").toUTF8.data.toList
private def wireLimits : GeoLean.Wire.Limits := ⟨4194304, 16, 140000, 32768⟩
private def selected : Originals :=
  {{ {digest_fields} }}

theorem exact_original_report :
    matchesReport registrationBytes traceBytes reportBytes wireLimits selected = true := by
  decide +kernel

{audits}
end {NAMESPACE}
'''.encode("utf-8")


def prepare(raw, *, expected_publication, expected_request, expected_candidate, expected_selection, original):
    """Reopen independently selected original bytes and render the exact proof obligation."""
    manifest = _read_manifest(raw, expected_publication, expected_request, expected_candidate, expected_selection)
    roles = manifest["roles"]

    def reopen(role):
        ref = roles[role]
        data = original(ref["sha256"], ref["bytes"])
        require(type(data) is bytes and _index(data) == ref, _CODE + "_ORIGINAL", role)
        return data

    metadata = {role: reopen(role) for role in ("proof_request", "producer_selection")}
    _request_and_selection(metadata, manifest)
    files = {**metadata, **{role: reopen(role) for role in roles if role not in metadata}}
    _same_support(files, manifest)
    lean = _lean_source(roles)
    return {
        "format": PREPARATION, "status": "PROOF_SOURCE_PREPARED", "task_id": BIND_TASK,
        "publication_sha256": expected_publication, "request_sha256": expected_request,
        "candidate_sha256": expected_candidate, "selection_sha256": expected_selection,
        "proof_source": {"path": PROOF_SOURCE, **_index(lean)}, "originals": roles,
        "decision": manifest["decision"], "required_upstream_handoffs": manifest["required_upstream_handoffs"],
        "audit_declarations": list(DECLARATIONS), "kernel_checked": False, "field_authority_established": False,
    }, lean, {roles[role]["sha256"]: data for role, data in files.items()}


def _read_file(directory, name, limit):
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    with os.fdopen(os.open(name, flags, dir_fd=directory), "rb") as stream:
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and 0 < before.st_size <= limit,
                _CODE + "_FILE", name)
        raw = stream.read(before.st_size + 1)
        after = os.stat(name, dir_fd=directory, follow_symlinks=False)
        require(len(raw) == before.st_size
                and all(getattr(before, field) == getattr(after, field) for field in _FILE_IDENTITY),
                _CODE + "_FILE", name)
    return raw


@contextmanager
def _package(path, pins):
    require(path.name == MANIFEST, _CODE + "_PATH")
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY
    with ExitStack() as descriptors:
        def opened(name, parent=None):
            fd = os.open(name, flags, dir_fd=parent)
            descriptors.callback(os.close, fd)
            return fd

        package = opened(path.parent)
        raw = _read_file(package, MANIFEST, _META_BYTES)
        manifest = _read_manifest(raw, *pins)
        store = opened("store", package)
        attachments = opened("attachment", store)
        roster = {}
        for ref in manifest["roles"].values():
            pin = ref["sha256"]
            roster.setdefault(pin[7:9], set()).add(pin[9:])
        shards = {prefix: opened(prefix, attachments) for prefix in roster}

        def inventory():
            require(set(os.listdir(package)) == {MANIFEST, "store"} and set(os.listdir(store)) == {"attachment"}
                    and set(os.listdir(attachments)) == set(shards)
                    and all(set(os.listdir(descriptor)) == roster[prefix] for prefix, descriptor in shards.items()),
                    _CODE + "_INVENTORY")

        inventory()
        yield raw, lambda pin, size: _read_file(shards[pin[7:9]], pin[9:], size)
        inventory()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    for role in ("publication", "request", "candidate", "selection"):
        parser.add_argument(f"--{role}-sha256", required=True)
    args = parser.parse_args(argv)
    pins = (args.publication_sha256, args.request_sha256, args.candidate_sha256, args.selection_sha256)
    try:
        with _package(args.publication, pins) as (raw, original):
            report, lean, originals = prepare(raw, expected_publication=pins[0], expected_request=pins[1],
                                              expected_candidate=pins[2], expected_selection=pins[3], original=original)
        output = args.output.absolute()
        require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
        output.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".geolean-oil-r01-", dir=output.parent) as scratch:
            stage = Path(scratch) / "prepared"
            stage.mkdir()
            for pin, data in originals.items():
                destination = stage / _object_path(pin)
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(data)
            (stage / MANIFEST).write_bytes(raw)
            (stage / PROOF_SOURCE).write_bytes(lean)
            prepared = canonical(report, _LIMITS)
            (stage / "preparation.json").write_bytes(prepared)
            require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
            stage.rename(output)
        print(raw_digest(prepared))
    except (OSError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
