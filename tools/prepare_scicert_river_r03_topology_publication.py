#!/usr/bin/env python3
"""Stage a selected River R03 dated topology publication for Lean replay."""

import argparse
from contextlib import ExitStack, suppress
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from tools import prepare_scicert_river_r03_publication as migration
from tools.prepare_scicert_oil_r02_publication import _read_file
from tools.prepare_scicert_river_r04_publication import _fields, _index, _open_directory, _pin


MANIFEST = "river-r03-topology-proof-inputs.json"
DRIVER = "RiverR03PublishedTopology.lean"
PUBLICATION = "scicert-river-r03-topology-proof-inputs/1"
APPROVAL = "geolean-river-r03-topology-approval/1"
PREPARATION = "geolean-river-r03-topology-replay-preparation/1"
HANDOFF = migration.HANDOFF
_CODE = "RIVER_R03_TOPOLOGY_PUBLICATION"
_META = migration._META
_MAX_ORIGINAL = 64 * 1024 * 1024
_ORDER = ("route_request", "chart", "forecast", "before", "after", "report")
_ROLES = ("formal_request", "publication_selection", "trust_original", "protocol", "charter", *_ORDER)
_REQUEST_PINS = ("chart_sha256", "forecast_sha256", "before_sha256", "after_sha256")
_APPROVAL_PINS = ("publication_sha256", "trust_snapshot", "formal_request", "publication_selection")
_NATIVE_PROTOCOL = "scicert-river-r03-topology-custody-protocol/3"
_NATIVE_REGISTRATION = "scicert-river-r03-survey-corridor-registration/2"
_PROJECTION_PIN = "centerline_projection_sha256"
SURVEY_MODULE = "GeoLean.RiverFormation.R03.SurveyCorridorOriginals"
SURVEY_PROTOCOL = "survey-custody-protocol.json"
SURVEY_DESIGN = "survey_projection_design_sha256"
_RESULT = {"SUPPORTED": "supported", "CONTRADICTED": "contradicted", "UNRESOLVED": "unresolved"}
DECLARATIONS = tuple("GeoLean.RiverFormation.R03.RouteOriginals.Checked." + name for name in (
    "inputByteMeaning", "reportByteMeaning", "reportedIssueSound", "reportedOutletBounds",
    "reportedOutcomeSound", "reportedBracketSound",
)) + ("GeoLean.RiverFormation.R03.SelectedTopology.checkedDatedTopology",)


def _approval(path, expected):
    code = _CODE + "_APPROVAL"
    require(_pin(expected), code)
    directory = _open_directory(path.parent)
    try:
        raw = _read_file(directory, path.name, _META.bytes)
    finally:
        os.close(directory)
    require(raw_digest(raw) == expected, code)
    approved = _fields(decode(raw, _META), ("format", *_APPROVAL_PINS, "candidate", "unavailable"), code)
    candidate = _fields(approved["candidate"], migration._CANDIDATE, code)
    require(approved["format"] == APPROVAL and canonical(approved, _META) == raw
            and all(map(_pin, candidate.values())), code)
    pins = [expected, *(approved[role] for role in _APPROVAL_PINS), *migration._candidate_pins(candidate)]
    unavailable = approved["unavailable"]
    require(all(map(_pin, pins)) and len(set(pins)) == len(pins) and type(unavailable) is list
            and len(unavailable) <= 256 and all(map(_pin, unavailable))
            and unavailable == sorted(set(unavailable)) and set(unavailable).isdisjoint(pins), code)
    return raw, approved


def _manifest(raw, approved):
    code = _CODE + "_MANIFEST"
    require(raw_digest(raw) == approved["publication_sha256"], code)
    fixed = {
        "format": PUBLICATION, "status": "AUTHENTICATED_TOPOLOGY_ORIGINALS_PREPARED",
        "regime": migration._REGIME, "formal_request_task": migration._REQUEST,
        "formal_handoff": HANDOFF, "formal_intake": migration._INTAKE,
        "candidate": approved["candidate"], "trust_snapshot_sha256": approved["trust_snapshot"],
    }
    manifest = _fields(decode(raw, _META), (*fixed, "formal_request_candidate_bound", "roles", "ordered_geometry",
        "supporting", "attestations", "files", "comparison_status", "native_proof_established",
        "field_qualification_established"), code)
    require(canonical(manifest, _META) == raw and all(manifest[key] == value for key, value in fixed.items())
            and manifest["formal_request_candidate_bound"] is True
            and manifest["native_proof_established"] is manifest["field_qualification_established"] is False
            and type(manifest["comparison_status"]) is str and manifest["comparison_status"] in _RESULT, code)
    roles = _fields(manifest["roles"], _ROLES, code + "_ROLES")
    require(all(map(_pin, roles.values())) and all(roles[role] == approved[role]
                for role in ("publication_selection", "formal_request"))
            and manifest["ordered_geometry"] == [roles[role] for role in _ORDER], code + "_ORDER")
    supporting = manifest["supporting"]
    require(type(supporting) is list and 0 < len(supporting) <= 72 and all(map(_pin, supporting))
            and supporting == sorted(set(supporting)), code + "_SUPPORTING")

    attested = _fields(manifest["attestations"], migration._SIGNERS, code + "_ATTESTATIONS")
    detached, signatures = [], []
    for item in attested.values():
        _fields(item, ("issuer", "issued_at", *migration._SIGNED_PINS), code + "_ATTESTATIONS")
        require(type(item["issuer"]) is str and migration._ID.fullmatch(item["issuer"])
                and type(item["issued_at"]) is int and 0 <= item["issued_at"], code + "_ATTESTATIONS")
        detached.extend(item[key] for key in migration._SIGNED_PINS)
        signatures.append(item["signature_sha256"])
    pins = [*roles.values(), *supporting, *detached]
    context = [approved["publication_sha256"], approved["trust_snapshot"],
               *migration._candidate_pins(approved["candidate"])]
    require(all(map(_pin, pins)) and len(set(pins + context)) == len(pins + context)
            and set(pins + context).isdisjoint(approved["unavailable"]), code + "_ROLES")
    files = _fields(manifest["files"], pins, code + "_FILES")
    for pin, ref in files.items():
        _fields(ref, ("path", "sha256", "bytes"), code + "_FILES")
        require(ref["path"] == "objects/" + pin[7:] and ref["sha256"] == pin and type(ref["bytes"]) is int
                and 0 < ref["bytes"] <= (_MAX_ORIGINAL if pin in supporting else _META.bytes)
                and (pin not in signatures or ref["bytes"] == 64), code + "_FILES", pin)
    footprint = sum(files[pin]["bytes"] for pin in [*manifest["ordered_geometry"], *supporting])
    require(footprint <= _MAX_ORIGINAL, code + "_LEAN_BUDGET")
    return manifest


def _document(raw, format_id, code):
    value = decode(raw, _META)
    require(type(value) is dict and value.get("format") == format_id, code)
    return value


def _check_route(manifest, contents, formal, protocol, selection):
    code = _CODE + "_ROUTE"
    roles = manifest["roles"]
    require(formal.get("endpoint") == ["channel_path_topology", "change_timing"], _CODE + "_FORMAL_SCOPE")
    expected_protocol = {
        "candidate": manifest["candidate"],
        **{role + "_sha256": roles[role] for role in ("formal_request", "charter", "chart", "before")},
    }
    native = type(protocol) is dict and protocol.get("format") == _NATIVE_PROTOCOL
    expected_selection = {
        "format": f"scicert-river-r03-topology-publication-selection/{2 if native else 1}",
        **{role + "_sha256": roles[role] for role in ("protocol", "route_request")},
        **{name: row["attestation_sha256"] for name, row in manifest["attestations"].items()},
    }
    require(type(protocol) is dict and all(protocol.get(key) == value for key, value in expected_protocol.items())
            and protocol.get("format") in (
                "scicert-river-r03-topology-custody-protocol/1", "scicert-river-r03-topology-custody-protocol/2", _NATIVE_PROTOCOL,
            )
            and type(selection) is dict and all(selection.get(key) == value for key, value in expected_selection.items()),
            code + "_CUSTODY_PINS")
    require(formal["scope"].get("survey_native_replay_required", False) is native, _CODE + "_FORMAL_SCOPE")
    projected = protocol["format"] != "scicert-river-r03-topology-custody-protocol/1"
    design_pin = protocol.get("survey_design_sha256")
    if projected:
        require(_pin(design_pin) and formal["scope"].get("survey_design_sha256") == design_pin,
                _CODE + "_FORMAL_SCOPE")
    else:
        require("survey_design_sha256" not in protocol and formal["scope"].get("survey_design_sha256") is None,
                _CODE + "_FORMAL_SCOPE")
    geometry = {name + "_sha256": roles[name] for name in ("chart", "forecast", "before", "after")}
    request = _document(contents[roles["route_request"]], "scicert-river-r03-route-comparison-request/2", code)
    require(all(request.get(key) == geometry[key] for key in _REQUEST_PINS), code)
    forecast = _document(contents[roles["forecast"]], "scicert-river-r03-route-forecast/2", code)
    model, information = (forecast.get(key) for key in ("model_sha256", "information_sha256"))
    supporting = set(manifest["supporting"])
    require(all(map(_pin, (model, information))) and model in supporting and information in supporting, code + "_SUPPORT")
    require(formal["scope"].get("adopted_model_sha256") == protocol.get("model_sha256") == model
            and formal["scope"].get("signed_charter_sha256") == roles["charter"], _CODE + "_FORMAL_SCOPE")
    chart = _document(contents[roles["chart"]], "scicert-river-r03-network-chart/1", code)
    require(chart.get("time_epoch") == protocol.get("time_epoch") and
            (forecast.get("issued_at_s"), forecast.get("valid_through_s"))
            == (protocol.get("issue_s"), protocol.get("horizon_s")), code + "_CLOCK")
    issue = _document(contents[information], "scicert-river-r03-route-as-of/1", code)
    issue_inputs = issue.get("inputs")
    require(type(issue_inputs) is list and 0 < len(issue_inputs) <= 64
            and all(type(row) is dict and row.keys() == {"sha256", "available_s"}
                    and _pin(row["sha256"]) for row in issue_inputs), code + "_ISSUE")
    input_pins = {row["sha256"] for row in issue_inputs}
    require(len(input_pins) == len(issue_inputs) and model in input_pins
            and input_pins <= supporting | {roles["chart"], roles["before"]}, code + "_ISSUE")
    if projected:
        require(design_pin in supporting and design_pin in input_pins and design_pin not in (model, information),
                code + "_SURVEY_DESIGN")
        design = _document(contents[design_pin], "scicert-river-r03-survey-corridors/1", code)
        require(design.get("chart_sha256") == roles["chart"]
                and design.get("projected_crs") == chart.get("horizontal_datum"), code + "_SURVEY_DESIGN")

    dependencies = {information, model, *input_pins}
    for name in ("before", "after"):
        survey = _document(contents[roles[name]], "scicert-river-r03-connectivity-snapshot/1", code)
        for key in ("survey_sha256", "survey_to_chart_sha256"):
            pin = survey.get(key)
            require(_pin(pin) and pin in supporting, code + "_SUPPORT")
            dependencies.add(pin)
        if projected:
            registration = _document(contents[survey["survey_to_chart_sha256"]],
                                     _NATIVE_REGISTRATION if native else "scicert-river-r03-survey-corridor-registration/1",
                                     code)
            require(registration.get("survey_design_sha256") == design_pin
                    and all(registration.get(key) == survey.get(key)
                            for key in ("survey_sha256", "acquired_s", "available_s")), code + "_SURVEY_REGISTRATION")
            if native:
                projection_pin = registration.get(_PROJECTION_PIN)
                require(_pin(projection_pin) and projection_pin in supporting, code + "_SURVEY_PROJECTION")
                projected_lines = _document(contents[projection_pin],
                                            "scicert-river-r03-survey-centerline-projection/1", code)
                require(projected_lines.get("survey_sha256") == survey["survey_sha256"],
                        code + "_SURVEY_PROJECTION")
                dependencies.add(projection_pin)
        if name == "after":
            release = {"snapshot_sha256": roles["after"], **{key: survey.get(key) for key in (
                "acquired_s", "available_s", "survey_sha256", "survey_to_chart_sha256",
            )}}
            if native:
                require(projection_pin not in input_pins, code + "_SURVEY_PROJECTION")
                release[_PROJECTION_PIN] = projection_pin
            require(selection.get("followup") == release, code + "_CUSTODY_PINS")
    require(dependencies - {roles["chart"], roles["before"]} == supporting, code + "_SUPPORT")
    report = _document(contents[roles["report"]], "scicert-river-r03-route-comparison/1", code)
    require(report.get("request_sha256") == roles["route_request"] and report.get("originals") == geometry
            and report.get("model_sha256") == model and report.get("comparison") == manifest["comparison_status"]
            and report.get("status") == "CONDITIONAL_TOPOLOGY_COMPARISON"
            and report.get("issued_information") == {"manifest_sha256": information, "input_sha256s": sorted(input_pins)},
            code + "_REPORT")


def _read_publication(path, approved):
    code = _CODE + "_FILES"
    require(path.name == MANIFEST, code)
    with ExitStack() as stack:
        directory = _open_directory(path.parent)
        stack.callback(os.close, directory)
        raw = _read_file(directory, MANIFEST, _META.bytes)
        manifest = _manifest(raw, approved)
        objects = _open_directory("objects", parent=directory)
        stack.callback(os.close, objects)
        expected = {pin[7:] for pin in manifest["files"]}
        require(set(os.listdir(directory)) == {MANIFEST, "objects"} and set(os.listdir(objects)) == expected, code)
        def read_object(pin):
            size = manifest["files"][pin]["bytes"]
            contents = _read_file(objects, pin[7:], size)
            require(_index(contents) == {"sha256": pin, "bytes": size}, code, pin)
            return contents

        headers = {manifest["roles"][role] for role in ("formal_request", "protocol", "publication_selection")}
        formal_raw, protocol_raw, selection_raw = (read_object(manifest["roles"][role])
                                                   for role in ("formal_request", "protocol", "publication_selection"))
        migration._formal_request(formal_raw, manifest)
        formal, protocol, selection = (decode(value, _META) for value in (formal_raw, protocol_raw, selection_raw))

        staged = set(manifest["ordered_geometry"] + manifest["supporting"])
        contents = {}
        for pin, ref in manifest["files"].items():
            if pin in staged:
                contents[pin] = read_object(pin)
            elif pin not in headers:
                migration._measure_original(objects, pin[7:], ref["bytes"], pin)
        require(set(os.listdir(directory)) == {MANIFEST, "objects"} and set(os.listdir(objects)) == expected, code)
    _check_route(manifest, contents, formal, protocol, selection)
    return raw, manifest, contents, protocol_raw


def _native_survey_scope(roles, original, protocol):
    if protocol["format"] != _NATIVE_PROTOCOL:
        return None, frozenset()
    archives = (decode(original(roles[name]), _META)["survey_sha256"] for name in ("before", "after"))
    return protocol["survey_design_sha256"], frozenset(archives)


def _lean_source(manifest, encodings, *, native_design=None, opaque_archives=()):
    def original(pin):
        if pin in opaque_archives:
            return f'⟨"{pin}", "{pin}".toUTF8.data.toList⟩'
        if pin in encodings:
            return f'⟨"{pin}", hexBytes (include_str "hex/{pin[7:]}").toList⟩'
        return f'⟨"{pin}", (include_str "objects/{pin[7:]}").toUTF8.data.toList⟩'

    rows = "\n".join(f'  {field} := {original(manifest["roles"][role])}' for field, role in
                     zip(("request", "chart", "forecast", "before", "after", "report"), _ORDER, strict=True))
    supporting = ",\n    ".join(map(original, manifest["supporting"]))
    pins = ",\n    ".join(f'"{pin}"' for pin in manifest["ordered_geometry"] + manifest["supporting"])
    byte_counts = ", ".join(str(len(pin) if pin in opaque_archives else manifest["files"][pin]["bytes"])
                            for pin in manifest["ordered_geometry"] + manifest["supporting"])
    verdict = _RESULT[manifest["comparison_status"]]
    native_import = f"import {SURVEY_MODULE}\n" if native_design is not None else ""
    native_gate = (
        f'  if !SurveyCorridorOriginals.check documents "{native_design}" then none else\n'
        if native_design is not None else ""
    )
    source = f'''import GeoLean.RiverFormation.R03.RouteOriginals
{native_import}
namespace GeoLean.RiverFormation.R03.SelectedTopology

open SnapshotEnclosure (Result)
open RouteOriginals

set_option maxRecDepth 30000
set_option maxHeartbeats 72000000

private def hexBytes : List Char → List UInt8
  | first :: last :: rest =>
    match GeoLean.Wire.hex first, GeoLean.Wire.hex last with
    | some high, some low => UInt8.ofNat (16 * high + low) :: hexBytes rest
    | _, _ => []
  | _ => []

private def documents : Documents := {{
{rows}
  supporting := [{supporting}]
}}

private def selected : List String :=
  [{pins}]

private def comparisonStatus : Option Result := do
  if documents.all.map (fun original => original.bytes.length) != [{byte_counts}] then none else
{native_gate}  match check selected documents {{}} with
  | .ok checked => if checked.report.issuedInformation.isSome then some checked.report.result else none
  | .error _ => none

theorem checkedDatedTopology : comparisonStatus = some .{verdict} := by
  decide +kernel

end GeoLean.RiverFormation.R03.SelectedTopology

'''
    return (source + "".join(f"#print axioms {name}\n" for name in DECLARATIONS)).encode("utf-8")


def _binary(raw):
    try:
        raw.decode("utf-8")
    except UnicodeDecodeError:
        return True
    # Keep control bytes out of the text include path even when valid UTF-8.
    return b"\x00" in raw


def stage_publication(publication, approval, approval_sha256, output):
    """Measure the approved original archive and stage the exact dated proof input."""
    output = Path(output)
    approval_raw, approved = _approval(Path(approval), approval_sha256)
    raw, manifest, contents, protocol_raw = _read_publication(Path(publication), approved)
    encodings = {pin: body.hex().encode("ascii") for pin, body in contents.items() if _binary(body)}
    native, archives = _native_survey_scope(manifest["roles"], contents.__getitem__, decode(protocol_raw, _META))
    source = _lean_source(manifest, encodings, native_design=native, opaque_archives=archives)
    receipt = {
        "format": PREPARATION, "status": "ORIGINALS_STAGED_FOR_KERNEL_REPLAY", "task_id": HANDOFF,
        "publication_sha256": approved["publication_sha256"], "approval_sha256": approval_sha256,
        "candidate": approved["candidate"], "trust_snapshot": approved["trust_snapshot"],
        "formal_request": approved["formal_request"], "publication_selection": approved["publication_selection"],
        "comparison_status": manifest["comparison_status"], "ordered_geometry": manifest["ordered_geometry"],
        "supporting": manifest["supporting"], "originals": manifest["files"],
        "staged_originals": {pin: manifest["files"][pin] for pin in contents},
        "binary_encodings": {pin: {"path": "hex/" + pin[7:], **_index(body)} for pin, body in encodings.items()},
        "proof_source": {"path": DRIVER, **_index(source)}, "audit_declarations": list(DECLARATIONS),
        "kernel_checked": False, "custody_reauthenticated": False, "field_qualification_established": False,
        **({SURVEY_DESIGN: native} if native is not None else {}),
    }
    require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".river-r03-topology-", dir=output.parent) as temporary:
        stage = Path(temporary) / "prepared"
        (stage / "objects").mkdir(parents=True)
        for pin, body in contents.items():
            (stage / "objects" / pin[7:]).write_bytes(body)
        if encodings:
            (stage / "hex").mkdir()
        for pin, body in encodings.items():
            (stage / "hex" / pin[7:]).write_bytes(body)
        for name, body in ((MANIFEST, raw), ("approval.json", approval_raw), (DRIVER, source),
                           ("preparation.json", canonical(receipt, _META))):
            (stage / name).write_bytes(body)
        if native is not None:
            (stage / SURVEY_PROTOCOL).write_bytes(protocol_raw)
        output.mkdir(mode=0o700)
        try:
            stage.rename(output)
        except OSError:
            with suppress(OSError):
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
