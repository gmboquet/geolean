#!/usr/bin/env python3
"""Stage the exact paired Oil R03 publication for GeoLean replay."""

import argparse
from contextlib import ExitStack, contextmanager
import json
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from tools.prepare_scicert_oil_r02_publication import _fields, _index, _object_path, _original_ref, _pin, _read_file


MANIFEST = "oil-r03-originals.json"
PREPARATION = "geolean-oil-r03-original-proof-preparation/1"
PROOF_SOURCE = "OilR03Original.lean"
FORMAT = "scicert-oil-r03-well-controls-originals-publication/1"
SELECTION = "scicert-oil-r03-well-controls-publication-selection/1"
BIND_TASK = "GL-PILOT-OIL-R03-BIND-REQUEST"
REQUEST_TASK = "PROOF-REQUEST-PILOT-OIL-R03"
WITNESS_TASK = "PILOT-OIL-R03-WITNESS"
FORMAL_TASK = "GL-PILOT-OIL-R03-HANDOFF"
INTAKE_TASK = "GEOLEAN-IN-PILOT-OIL-R03"
METHOD = "GeoLean.Oil.R03.WellControlSource"
NAMESPACE = "GeoLean.SciCertOilR03"
DECLARATIONS = (NAMESPACE + ".exact_original_projection", *(METHOD + "." + name for name in (
    "replay_original_projection", "replay_original_stage_residual", "replay_original_phase_effect",
)))
_CODE = "OIL_R03_SCICERT_ORIGINALS"
_REGIME = "changed_well_and_operating_controls"
_UPSTREAM = ("GL-W38-PIL01", "GL-W48-PIL01", "GL-W51-PIL01")
_MODEL_ROLES = ("schedule", "model", "calibration", "baseline", "changed")
_WITNESS = ("proof_request", "registration", *_MODEL_ROLES, "projection")
_ROLES = (*_WITNESS, "producer_selection", "projection_source")
_SUPPORT = ("scope", "issue_time_s", "window_s")
_FLAGS = ("original_execution_established", "native_kernel_checked", "field_authority_established",
          "independent_reference_established", "physical_qualification_established")
_WIRE = {key: "scicert-oil-r03-well-controls-" + name + "/1" for key, name in (
    ("selected_registration", "registration"), ("original_schedule", "schedule"),
    ("original_trace", "trace"), ("result", "result"),
)}
_SOURCE = "examples/pilots/oil/delivery/well_controls_r03.py"
_ADOPTED_DECLARATION = _SOURCE.removesuffix(".py").replace("/", ".") + ".evaluate_well_controls"
_DECISIONS = {"WITHIN_TOLERANCE": ".within", "OUTSIDE_TOLERANCE": ".outside", "UNRESOLVED": ".unresolved"}
_STAGE_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:/-]{0,127}")
_META = Limits(bytes=65_536, depth=12, nodes=8192)
_ORIGINAL = Limits(bytes=2_097_152, depth=16, nodes=145_000)


def _manifest(raw, publication, request, candidate, selection):
    code = _CODE + "_MANIFEST"
    pins = (publication, request, candidate, selection)
    require(all(map(_pin, pins)) and len(set(pins)) == len(pins) and type(raw) is bytes
            and 0 < len(raw) <= _META.bytes and raw_digest(raw) == publication, code)
    record = _fields(decode(raw, _META), (
        "format", "status", "case_id", "regime", "task_id", "proof_request_task", "formal_handoff",
        "formal_intake", "required_upstream_handoffs", "candidate_sha256", "selection_sha256", *_SUPPORT,
        "decision", "declared_target_sha256", "roles", *_FLAGS,
    ), code)
    require(canonical(record, _META) == raw and (
        record["format"], record["status"], record["case_id"], record["regime"], record["task_id"],
        record["proof_request_task"], record["formal_handoff"], record["formal_intake"],
        record["candidate_sha256"], record["selection_sha256"],
    ) == (FORMAT, "ORIGINALS_PREPARED", "OIL", _REGIME, WITNESS_TASK, REQUEST_TASK, FORMAL_TASK, INTAKE_TASK,
          candidate, selection)
        and record["required_upstream_handoffs"] == [task + "-HANDOFF" for task in _UPSTREAM]
        and all(record[flag] is False for flag in _FLAGS), code)
    roles = _fields(record["roles"], _ROLES, code + "_ROLES")
    for role, entry in roles.items():
        _fields(entry, ("bytes", "sha256"), code + "_ROLES")
        maximum = _ORIGINAL.bytes if role in (*_MODEL_ROLES, "projection") else _META.bytes
        require(_pin(entry["sha256"]) and type(entry["bytes"]) is int and 0 < entry["bytes"] <= maximum,
                code + "_ROLES", role)
    unique = {entry["sha256"] for entry in roles.values()}
    require(len(unique) == len(roles) and {publication, candidate}.isdisjoint(unique)
            and roles["proof_request"]["sha256"] == request and roles["producer_selection"]["sha256"] == selection,
            code + "_ROLES")
    return record


def _check_selection(raw, manifest):
    code = _CODE + "_SELECTION"
    roles = manifest["roles"]
    selected = _fields(decode(raw, _META), ("format", "candidate_sha256", "originals", "withheld_originals"), code)
    inputs = _fields(selected["originals"], _WITNESS, code)
    withheld = selected["withheld_originals"]
    require(selected["format"] == SELECTION and selected["candidate_sha256"] == manifest["candidate_sha256"]
            and type(withheld) is list and len(withheld) <= 64, code)
    refs = [_original_ref(ref, code) for ref in (*inputs.values(), *withheld)]
    require(all(inputs[role]["sha256"] == roles[role]["sha256"] for role in inputs)
            and len({ref["path"] for ref in refs}) == len({ref["sha256"] for ref in refs}) == len(refs)
            and {ref["sha256"] for ref in withheld}.isdisjoint(
                {manifest["candidate_sha256"], *(entry["sha256"] for entry in roles.values())}), code)


def _check_request(raw, manifest):
    code = _CODE + "_REQUEST"
    request = decode(raw, _META)
    require(type(request) is dict and (
        request.get("format"), request.get("task_id"), request.get("case"), request.get("regime_cell"),
        request.get("interface"), request.get("requested_handoff"), request.get("scicert_intake_task"),
        request.get("wire_formats"),
    ) == ("scicert-formal-proof-request/1", REQUEST_TASK, "OIL", _REGIME, "PILOT-OIL-R03", FORMAL_TASK,
          INTAKE_TASK, _WIRE), code)
    scope, publisher, upstream, builder = (request.get(key) for key in (
        "scope", "publication", "upstream_receipts", "source_builder",
    ))
    roles = manifest["roles"]
    target = manifest["declared_target_sha256"]
    require(type(scope) is dict and scope.get("adopted_model_sha256") in (None, roles["model"]["sha256"])
            and scope.get("adopted_target_sha256") == target and (target is None or _pin(target))
            and type(publisher) is dict and publisher.get("task") == WITNESS_TASK and type(upstream) is list
            and all(type(row) is dict and row.keys() == {"producer", "role"} and type(row["role"]) is str
                    and row["role"] for row in upstream)
            and tuple(row["producer"] for row in upstream) == _UPSTREAM, code)
    require(type(builder) is dict and builder.get("declaration") == _ADOPTED_DECLARATION, code + "_SOURCE")
    source = builder.get("source")
    require(type(source) is dict and source.get("path") == _SOURCE
            and type(source.get("bytes")) is int
            and all(source.get(key) == value for key, value in roles["projection_source"].items()), code + "_SOURCE")


def _outcome(value):
    require(type(value) is str and value in _DECISIONS, _CODE + "_DECISION")
    return _DECISIONS[value]


def _stage_decisions(projection):
    rows = projection.get("stages")
    require(type(rows) is list and 0 < len(rows) <= 64, _CODE + "_STAGES")
    decisions = {}
    for stage in rows:
        require(type(stage) is dict and type(stage.get("id")) is str and _STAGE_ID.fullmatch(stage["id"])
                and stage["id"] not in decisions, _CODE + "_STAGES")
        branches = _fields(stage.get("branches"), ("baseline", "changed"), _CODE + "_STAGES")
        row = {}
        for branch in ("baseline", "changed"):
            require(type(branches[branch]) is dict, _CODE + "_STAGES")
            decision = branches[branch].get("decision")
            _outcome(decision)
            row[branch] = decision
        decisions[stage["id"]] = row
    return decisions


def _lean_source(manifest, publication, stages):
    pins = {role: entry["sha256"] for role, entry in manifest["roles"].items()}
    documents = ",\n   ".join(f'bytes (include_str "{_object_path(pins[role])}")'
                              for role in ("registration", "schedule", "baseline", "changed", "projection"))
    rendered = ", ".join(f'({json.dumps(stage)}, {_outcome(row["baseline"])}, {_outcome(row["changed"])})'
                         for stage, row in stages.items())
    audits = "\n".join(f"#print axioms {declaration}" for declaration in DECLARATIONS)
    return f'''import {METHOD}
import GeoLean.Language.V1.Parser

namespace {NAMESPACE}
open {METHOD}

/- Publication {publication}
   Proof request {pins["proof_request"]}
   Candidate {manifest["candidate_sha256"]}
   Producer selection {pins["producer_selection"]} -/
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

private def bytes := GeoLean.Language.V1.Parser.utf8Bytes
private def documents : Documents :=
  ⟨{documents}⟩
private def selected : Selection :=
  ⟨"{pins["registration"]}",
    ⟨⟨"{pins["schedule"]}", "{pins["model"]}", "{pins["calibration"]}"⟩,
      "{pins["baseline"]}", "{pins["changed"]}"⟩⟩

-- The second tactic is reachable only for rejected input.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem exact_original_projection :
    (replay selected documents).map (fun checked => (
      checked.result.decision, checked.result.stages.map (fun row =>
        (row.name, row.branches.baseline.decision, row.branches.changed.decision)))) =
      some ({_outcome(manifest["decision"])}, [{rendered}]) := by
  -- Keep failed elaborator diagnostics from re-evaluating the full byte decoder.
  try decide +kernel
  all_goals fail "Oil R03 original projection replay rejected"

{audits}
end {NAMESPACE}
'''.encode("utf-8")


def prepare(raw, *, expected_publication, expected_request, expected_candidate, expected_selection, original):
    """Stage the exact selected bytes and a kernel-replay obligation for the retained projection."""
    manifest = _manifest(raw, expected_publication, expected_request, expected_candidate, expected_selection)
    roles = manifest["roles"]

    def reopen(role):
        entry = roles[role]
        payload = original(entry["sha256"], entry["bytes"])
        require(type(payload) is bytes and _index(payload) == entry, _CODE + "_ORIGINAL", role)
        return payload

    files = {"producer_selection": reopen("producer_selection")}
    _check_selection(files["producer_selection"], manifest)
    files["proof_request"] = reopen("proof_request")
    _check_request(files["proof_request"], manifest)
    files["registration"] = reopen("registration")
    registered = decode(files["registration"], _META)
    producer = {role: roles[role]["sha256"] for role in _MODEL_ROLES}
    require(type(registered) is dict and registered.get("format") == _WIRE["selected_registration"]
            and registered.get("originals") == producer
            and all(registered.get(key) == manifest[key] for key in _SUPPORT), _CODE + "_REGISTRATION")
    files["projection"] = reopen("projection")
    projection = decode(files["projection"], _ORIGINAL)
    require(type(projection) is dict and projection.get("format") == _WIRE["result"]
            and projection.get("registration_sha256") == roles["registration"]["sha256"]
            and projection.get("originals") == producer
            and all(projection.get(key) == manifest[key] for key in (*_SUPPORT, "decision"))
            and projection.get("native_kernel_checked") is projection.get("physical_qualification_established") is False,
            _CODE + "_PROJECTION")
    stages = _stage_decisions(projection)
    source = _lean_source(manifest, expected_publication, stages)
    files.update({role: reopen(role) for role in roles if role not in files})
    report = {
        "format": PREPARATION, "status": "PROOF_SOURCE_PREPARED", "task_id": BIND_TASK,
        "publication_sha256": expected_publication, "request_sha256": expected_request,
        "candidate_sha256": expected_candidate, "selection_sha256": expected_selection,
        "proof_source": {"path": PROOF_SOURCE, **_index(source)}, "originals": roles,
        **{key: manifest[key] for key in (*_SUPPORT, "declared_target_sha256", "decision", "required_upstream_handoffs")},
        "stage_decisions": stages, "audit_declarations": list(DECLARATIONS), "kernel_checked": False,
        **{flag: False for flag in _FLAGS if flag != "native_kernel_checked"},
    }
    return report, source, {roles[role]["sha256"]: payload for role, payload in files.items()}


@contextmanager
def _package(path, pins):
    require(path.name == MANIFEST, _CODE + "_PATH")
    roster = {}
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY
    with ExitStack() as descriptors:
        def opened(name, parent=None):
            fd = os.open(name, flags, dir_fd=parent)
            descriptors.callback(os.close, fd)
            return fd

        package = opened(path.parent)
        raw = _read_file(package, MANIFEST, _META.bytes)
        manifest = _manifest(raw, *pins)
        store = opened("store", package)
        attachments = opened("attachment", store)
        for entry in manifest["roles"].values():
            pin = entry["sha256"]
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
    names = ("publication", "request", "candidate", "selection")
    pins = {name: getattr(args, f"{name}_sha256") for name in names}
    try:
        with _package(args.publication, tuple(pins.values())) as (raw, original):
            report, source, originals = prepare(raw, original=original, **{"expected_" + k: v for k, v in pins.items()})
        output = args.output.absolute()
        require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
        output.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".geolean-oil-r03-", dir=output.parent) as scratch:
            stage = Path(scratch) / "prepared"
            stage.mkdir()
            for pin, payload in originals.items():
                destination = stage / _object_path(pin)
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(payload)
            (stage / MANIFEST).write_bytes(raw)
            (stage / PROOF_SOURCE).write_bytes(source)
            prepared = canonical(report, _META)
            (stage / "preparation.json").write_bytes(prepared)
            require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
            stage.rename(output)
        print(raw_digest(prepared))
    except (OSError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
