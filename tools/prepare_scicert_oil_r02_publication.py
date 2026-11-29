#!/usr/bin/env python3
"""Stage the GeoLean fracture-conductance proof for selected Oil R02 originals."""

import argparse
from contextlib import ExitStack, contextmanager
from fractions import Fraction
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
from tempfile import TemporaryDirectory

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require


MANIFEST = "oil-r02-originals.json"
FORMAT = "scicert-oil-r02-fracture-conductance-originals-publication/1"
SELECTION = "scicert-oil-r02-fracture-conductance-publication-selection/1"
PREPARATION = "geolean-oil-r02-original-proof-preparation/1"
PROOF_SOURCE = "OilR02Original.lean"
METHOD = "GeoLean.Oil.R02.FractureConductanceSource"
NAMESPACE = "GeoLean.SciCertOilR02"
DECLARATIONS = (NAMESPACE + ".exact_original_projection", *(METHOD + "." + name for name in (
    "replay_original_projection", "replay_original_stage_enclosure", "replay_original_stage_tolerance",
)))
REQUEST_TASK = "PROOF-REQUEST-PILOT-OIL-R02"
WITNESS_TASK = "PILOT-OIL-R02-WITNESS"
FORMAL_TASK = "GL-PILOT-OIL-R02-HANDOFF"
INTAKE_TASK = "GEOLEAN-IN-PILOT-OIL-R02"
BIND_TASK = "GL-PILOT-OIL-R02-BIND-REQUEST"
_REGIME = "heterogeneous_fractured_reservoirs"
_LAW = "FIXED_HORIZONTAL_SMOOTH_PARALLEL_PLATE_SINGLE_PHASE"
_UPSTREAM = ("GL-W38-PIL01", "GL-W48-PIL01", "GL-W51-PIL01")
_MODEL_ROLES = ("constitutive_model", "observation_calibration", "trace")
_WITNESS_ROLES = ("proof_request", "registration", *_MODEL_ROLES, "projection")
_ROLES = (*_WITNESS_ROLES, "producer_selection", "projection_source")
_FLAGS = ("original_execution_established", "native_kernel_checked", "field_authority_established",
          "independent_reference_established", "physical_qualification_established")
_WIRE = {
    "selected_registration": "scicert-oil-r02-fracture-conductance-registration/1",
    "original_trace": "scicert-oil-r02-fracture-conductance-trace/1",
    "result": "scicert-oil-r02-fracture-conductance-result/1",
}
_SCOPE = ("fracture_id", "segment_id", "frame_id", "time_epoch", "pressure_datum_id", "from_port_id", "to_port_id",
          "displacement_support_id", "flow_support_id", "fluid_phase_id")
_GEOMETRY = ("reference_aperture_m", "width_m", "length_m", "dynamic_viscosity_pa_s")
_OBSERVATIONS = ("pressure_from_pa", "pressure_to_pa", "normal_opening_m", "reported_flow_m3_s")
_BANDS = ("aperture_m", "pressure_drop_pa", "conductance_m3_per_pa_s", "expected_flow_m3_s",
          "reported_flow_m3_s", "flow_residual_m3_s")
_DECISIONS = {"WITHIN_TOLERANCE": ".within", "OUTSIDE_TOLERANCE": ".outside", "UNRESOLVED": ".unresolved"}
_STAGES = ("reference", "changed")
_LIMITS = Limits(bytes=1_048_576, depth=16, nodes=6400)
_META_BYTES = 65_536
_TOTAL_BYTES = 8 * _LIMITS.bytes
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:/-]{0,127}")
_RATIONAL = re.compile(r"(?:0|-?[1-9][0-9]*)/[1-9][0-9]*")
_CODE = "OIL_R02_SCICERT_ORIGINALS"
_FILE_IDENTITY = ("st_dev", "st_ino", "st_mode", "st_nlink", "st_size", "st_mtime_ns", "st_ctime_ns")


def _pin(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def _fields(value, names, code):
    require(type(value) is dict and value.keys() == set(names), code)
    return value


def _index(raw):
    return {"bytes": len(raw), "sha256": raw_digest(raw)}


def _read_manifest(raw, publication, request, candidate, selection):
    code = _CODE + "_MANIFEST"
    pins = (publication, request, candidate, selection)
    require(all(map(_pin, pins)) and len(set(pins)) == len(pins) and type(raw) is bytes
            and 0 < len(raw) <= _META_BYTES and raw_digest(raw) == publication, code)
    manifest = _fields(decode(raw, _LIMITS), (
        "format", "status", "case_id", "regime", "task_id", "proof_request_task", "formal_handoff", "formal_intake",
        "required_upstream_handoffs", "candidate_sha256", "selection_sha256", "scope", "stage_windows_s",
        "law", "decision", "declared_target_sha256", "roles", *_FLAGS,
    ), code)
    require(canonical(manifest, _LIMITS) == raw and (
        manifest["format"], manifest["status"], manifest["case_id"], manifest["regime"], manifest["task_id"],
        manifest["proof_request_task"], manifest["formal_handoff"], manifest["formal_intake"],
        manifest["candidate_sha256"], manifest["selection_sha256"], manifest["law"],
    ) == (FORMAT, "ORIGINALS_PREPARED", "OIL", _REGIME, WITNESS_TASK, REQUEST_TASK, FORMAL_TASK, INTAKE_TASK,
          candidate, selection, _LAW)
        and manifest["required_upstream_handoffs"] == [task + "-HANDOFF" for task in _UPSTREAM]
        and all(manifest[flag] is False for flag in _FLAGS), code)
    roles = _fields(manifest["roles"], _ROLES, code + "_ROLES")
    for role, ref in roles.items():
        _fields(ref, ("sha256", "bytes"), code + "_ROLES")
        maximum = _META_BYTES if role in ("proof_request", "producer_selection", "projection_source") else _LIMITS.bytes
        require(_pin(ref["sha256"]) and type(ref["bytes"]) is int and 0 < ref["bytes"] <= maximum,
                code + "_ROLES", role)
    digests = {ref["sha256"] for ref in roles.values()}
    require(len(digests) == len(roles) and publication not in digests
            and roles["proof_request"]["sha256"] == request and roles["producer_selection"]["sha256"] == selection
            and sum(ref["bytes"] for ref in roles.values()) <= _TOTAL_BYTES, code + "_ROLES")
    return manifest


def _original_ref(ref, code):
    ref = _fields(ref, ("path", "sha256"), code)
    text = ref["path"]
    require(_pin(ref["sha256"]) and type(text) is str and 0 < len(text) <= 1024 and text.isascii()
            and text.isprintable() and "\\" not in text, code)
    path = PurePosixPath(text)
    require(path.parts and not path.is_absolute() and ".." not in path.parts and str(path) == text, code)
    return ref


def _check_selection(raw, manifest):
    code = _CODE + "_SELECTION"
    selection = _fields(decode(raw, _LIMITS), ("format", "candidate_sha256", "originals", "withheld_originals"), code)
    inputs = _fields(selection["originals"], _WITNESS_ROLES, code)
    withheld = selection["withheld_originals"]
    roles = manifest["roles"]
    require(selection["format"] == SELECTION and selection["candidate_sha256"] == manifest["candidate_sha256"]
            and type(withheld) is list and len(withheld) <= 64, code)
    refs = [_original_ref(ref, code) for ref in (*inputs.values(), *withheld)]
    require(all(inputs[role]["sha256"] == roles[role]["sha256"] for role in inputs)
            and len({ref["path"] for ref in refs}) == len({ref["sha256"] for ref in refs}) == len(refs)
            and {ref["sha256"] for ref in withheld}.isdisjoint(
                {manifest["candidate_sha256"], *(ref["sha256"] for ref in roles.values())}), code)


def _check_request(raw, manifest):
    code = _CODE + "_REQUEST"
    request = decode(raw, _LIMITS)
    require(type(request) is dict and request.get("format") == "scicert-formal-proof-request/1"
            and request.get("task_id") == REQUEST_TASK and request.get("case") == "OIL"
            and request.get("regime_cell") == _REGIME and request.get("interface") == "PILOT-OIL-R02"
            and request.get("requested_handoff") == FORMAL_TASK and request.get("scicert_intake_task") == INTAKE_TASK
            and request.get("wire_formats") == _WIRE, code)
    scope, publisher, upstream, builder = (request.get(key) for key in (
        "scope", "publication", "upstream_receipts", "source_builder",
    ))
    target = manifest["declared_target_sha256"]
    roles = manifest["roles"]
    require(type(scope) is dict and {"adopted_model_sha256", "adopted_target_sha256"} <= scope.keys()
            and scope["adopted_model_sha256"] in (None, roles["constitutive_model"]["sha256"])
            and scope["adopted_target_sha256"] == target and (target is None or _pin(target))
            and type(publisher) is dict and publisher.get("task") == WITNESS_TASK and type(upstream) is list
            and all(type(item) is dict and item.keys() == {"producer", "role"} and type(item["role"]) is str
                    and item["role"] for item in upstream)
            and tuple(item["producer"] for item in upstream) == _UPSTREAM, code)
    require(type(builder) is dict and builder.get("declaration") ==
            "examples.pilots.oil.delivery.fracture_conductance_r02.evaluate_fracture_conductance", code + "_SOURCE")
    source = builder.get("source")
    require(type(source) is dict and source.get("path") == "examples/pilots/oil/delivery/fracture_conductance_r02.py"
            and type(source.get("bytes")) is int
            and all(source.get(key) == value for key, value in roles["projection_source"].items()), code + "_SOURCE")


def _rat(text, bits):
    code = _CODE + "_RATIONAL"
    require(type(text) is str and len(text) <= 2 * (bits * 30103 // 100000 + 2)
            and _RATIONAL.fullmatch(text) is not None, code)
    value = Fraction(text)
    require(f"{value.numerator}/{value.denominator}" == text
            and max(value.numerator.bit_length(), value.denominator.bit_length()) <= bits, code)
    return value


def _tuple(*values):
    return "⟨" + ", ".join(values) + "⟩"


def _lean_q(value):
    return f"({value.numerator} / {value.denominator})"


def _q(text, bits=256):
    return _lean_q(_rat(text, bits))


def _ordered_band(raw, bits):
    require(type(raw) is list and len(raw) == 2, _CODE + "_BAND")
    lower, upper = (_rat(text, bits) for text in raw)
    require(lower <= upper, _CODE + "_BAND")
    return lower, upper


def _lean_band(band):
    return _tuple(*map(_lean_q, band))


def _band(raw, bits=256):
    return _lean_band(_ordered_band(raw, bits))


def _decision(value):
    require(type(value) is str and value in _DECISIONS, _CODE + "_DECISION")
    return _DECISIONS[value]


def _stages(raw, render):
    rows = _fields(raw, _STAGES, _CODE + "_STAGES")
    return _tuple(*(render(rows[stage]) for stage in _STAGES))


def _observations(raw):
    row = _fields(raw, _OBSERVATIONS, _CODE + "_TRACE")
    return _tuple(*(_band(row[field]) for field in _OBSERVATIONS))


def _outcome(raw):
    abs_key, tol_key = "absolute_flow_residual_upper_m3_s", "flow_tolerance_m3_s"
    row = _fields(raw, (*_BANDS, abs_key, tol_key, "decision"), _CODE + "_PROJECTION")
    return _tuple(*(_band(row[key], 8192) for key in _BANDS), _q(row[abs_key], 8192), _q(row[tol_key]),
                  _decision(row["decision"]))


def _selected_support(manifest, registration):
    code = _CODE + "_SUPPORT"
    scope = _fields(manifest["scope"], _SCOPE, code)
    require(all(type(value) is str and _ID.fullmatch(value) is not None for value in scope.values())
            and scope["from_port_id"] != scope["to_port_id"], code)
    windows = _fields(manifest["stage_windows_s"], _STAGES, code)
    reference, changed = (_ordered_band(windows[stage], 256) for stage in _STAGES)
    require(reference[0] < reference[1] <= changed[0] < changed[1]
            and registration["scope"] == scope and registration["stage_windows_s"] == windows, code)
    return (_tuple(*(json.dumps(scope[key]) for key in _SCOPE)),
            _tuple(_lean_band(reference), _lean_band(changed)))


def _lean_source(manifest, publication, registration, trace, projection, *, support):
    roles = manifest["roles"]
    geometry = _fields(registration["geometry"], _GEOMETRY, _CODE + "_GEOMETRY")
    bands = [_ordered_band(geometry[key], 256) for key in _GEOMETRY]
    tolerance = _rat(registration["tolerance_m3_s"], 256)
    require(all(lower > 0 for lower, _ in bands) and tolerance >= 0, _CODE + "_GEOMETRY")
    scope, windows = support
    pins = _tuple(*(json.dumps(roles[role]["sha256"])
                    for role in ("constitutive_model", "observation_calibration", "trace")))
    registration_pin, trace_pin, projection_pin = (roles[role]["sha256"]
                                                     for role in ("registration", "trace", "projection"))
    arguments = (
        ("registrationBytes", registration_pin), ("traceBytes", trace_pin), ("projectionBytes", projection_pin),
    )
    declarations = "\n".join(f'private def {name} := bytes (include_str "{_object_path(pin)}")'
                             for name, pin in arguments)
    audits = "\n".join(f"#print axioms {name}" for name in DECLARATIONS)
    return f'''import {METHOD}
import GeoLean.Language.V1.Parser

namespace {NAMESPACE}
open {METHOD} GeoLean.Oil.R02.FractureConductance

/- Selected publication {publication}
   Proof request {roles["proof_request"]["sha256"]}
   Candidate {manifest["candidate_sha256"]}
   Producer selection {manifest["selection_sha256"]} -/

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

private def bytes := GeoLean.Language.V1.Parser.utf8Bytes
{declarations}
private def selected : Selection := ⟨"{registration_pin}", {pins}⟩
private def support : Scope := {scope}
private def windows : Stages Band := {windows}
private def registered : Registration :=
  ⟨support, windows, {_tuple(*map(_lean_band, bands))}, {_lean_q(tolerance)}, selected.originals⟩
private def traced : Trace :=
  ⟨support, windows, {_stages(trace["stages"], _observations)}⟩
private def reported : Result :=
  ⟨selected.registration, selected.originals, support, windows,
    {_stages(projection["stages"], _outcome)}, {_decision(projection["decision"])}⟩

private theorem originalRegistration :
    Wire.Fields.decodeBytes decodeRegistration registrationBytes wireLimits = some registered := by
  decide +kernel

private theorem originalTrace :
    Wire.Fields.decodeBytes decodeTrace traceBytes wireLimits = some traced := by
  decide +kernel

private theorem originalProjection :
    Wire.Fields.decodeBytes decodeResult projectionBytes wireLimits = some reported := by
  decide +kernel

private def checked : Checked selected registrationBytes traceBytes projectionBytes :=
  ⟨registered, traced, reported, originalRegistration, originalTrace, originalProjection,
    by decide +kernel, by decide +kernel⟩

theorem exact_original_projection :
    replay selected registrationBytes traceBytes projectionBytes = some checked :=
  replay_eq_some checked

{audits}
end {NAMESPACE}
'''.encode("utf-8")


def prepare(raw, *, expected_publication, expected_request, expected_candidate, expected_selection, original):
    """Check and copy the exact selected publication and render the kernel obligation."""
    manifest = _read_manifest(raw, expected_publication, expected_request, expected_candidate, expected_selection)
    roles = manifest["roles"]

    def reopen(role):
        ref = roles[role]
        payload = original(ref["sha256"], ref["bytes"])
        require(type(payload) is bytes and _index(payload) == ref, _CODE + "_ORIGINAL", role)
        return payload

    files = {"producer_selection": reopen("producer_selection")}
    _check_selection(files["producer_selection"], manifest)
    files["proof_request"] = reopen("proof_request")
    _check_request(files["proof_request"], manifest)
    files["registration"] = reopen("registration")
    registration = _fields(decode(files["registration"], _LIMITS), (
        "format", "law", "scope", "stage_windows_s", "geometry", "tolerance_m3_s", "originals",
    ), _CODE + "_REGISTRATION")
    pins = {role: roles[role]["sha256"] for role in _MODEL_ROLES}
    require(registration["format"] == _WIRE["selected_registration"] and registration["law"] == _LAW
            and registration["originals"] == pins, _CODE + "_REGISTRATION")
    support = _selected_support(manifest, registration)
    files.update({role: reopen(role) for role in ("trace", "projection")})
    trace = _fields(decode(files["trace"], _LIMITS), ("format", "scope", "stage_windows_s", "stages"), _CODE + "_TRACE")
    projection = _fields(decode(files["projection"], _LIMITS), (
        "format", "registration_sha256", "originals", "scope", "stage_windows_s", "law", "stages", "decision",
        "native_kernel_checked", "physical_qualification_established",
    ), _CODE + "_PROJECTION")
    require(trace["format"] == _WIRE["original_trace"] and projection["format"] == _WIRE["result"]
            and all(doc[key] == registration[key] for doc in (trace, projection) for key in ("scope", "stage_windows_s"))
            and (projection["registration_sha256"], projection["originals"], projection["law"], projection["decision"])
            == (roles["registration"]["sha256"], pins, _LAW, manifest["decision"])
            and projection["native_kernel_checked"] is projection["physical_qualification_established"] is False,
            _CODE + "_PROJECTION")
    source = _lean_source(manifest, expected_publication, registration, trace, projection, support=support)
    files.update({role: reopen(role) for role in roles if role not in files})
    report = {
        "format": PREPARATION, "status": "PROOF_SOURCE_PREPARED", "task_id": BIND_TASK,
        "publication_sha256": expected_publication, "request_sha256": expected_request,
        "candidate_sha256": expected_candidate, "selection_sha256": expected_selection,
        "proof_source": {"path": PROOF_SOURCE, **_index(source)}, "originals": roles,
        "scope": manifest["scope"], "stage_windows_s": manifest["stage_windows_s"], "law": _LAW,
        "declared_target_sha256": manifest["declared_target_sha256"],
        "decision": projection["decision"],
        "stage_decisions": {stage: projection["stages"][stage]["decision"] for stage in _STAGES},
        "required_upstream_handoffs": manifest["required_upstream_handoffs"], "audit_declarations": list(DECLARATIONS),
        "kernel_checked": False, "original_execution_established": False, "field_authority_established": False,
        "independent_reference_established": False,
        "physical_qualification_established": False,
    }
    return report, source, {roles[role]["sha256"]: payload for role, payload in files.items()}


def _object_path(pin):
    return f"store/attachment/{pin[7:9]}/{pin[9:]}"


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

        def verify_inventory():
            require(set(os.listdir(package)) == {MANIFEST, "store"} and set(os.listdir(store)) == {"attachment"}
                    and set(os.listdir(attachments)) == set(shards)
                    and all(set(os.listdir(fd)) == roster[prefix] for prefix, fd in shards.items()),
                    _CODE + "_INVENTORY")

        verify_inventory()
        yield raw, lambda pin, size: _read_file(shards[pin[7:9]], pin[9:], size)
        verify_inventory()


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
            report, source, originals = prepare(
                raw, expected_publication=pins[0], expected_request=pins[1], expected_candidate=pins[2],
                expected_selection=pins[3], original=original,
            )
        output = args.output.absolute()
        require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
        output.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".geolean-oil-r02-", dir=output.parent) as scratch:
            stage = Path(scratch) / "prepared"
            stage.mkdir()
            for pin, payload in originals.items():
                destination = stage / _object_path(pin)
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(payload)
            (stage / MANIFEST).write_bytes(raw)
            (stage / PROOF_SOURCE).write_bytes(source)
            prepared = canonical(report, _LIMITS)
            (stage / "preparation.json").write_bytes(prepared)
            require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
            stage.rename(output)
        print(raw_digest(prepared))
    except (ArithmeticError, OSError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
