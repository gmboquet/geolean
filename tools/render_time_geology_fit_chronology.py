#!/usr/bin/env python3
"""Stage original fit-only Time-Geology chronology and receiver proof inputs."""

import argparse
import os
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.budget import Limits
from geolean.core.codec import decode
from geolean.core.wire_document_native import render_document
from tools.render_time_geology_receiver_input import (
    ARMS, LIMITS, MANIFEST, MAX_GENERATED, MAX_STAGED, PUBLICATION,
    _open_directory, _pin, _read, _selection, donor_contract,
)


MODULE = "GeoLean.Coupling.TimeGeologyFitChronology"
NAMESPACE = "TimeGeologyFitChronologyInput"
DECLARATION = NAMESPACE + ".receiverFitChronology"
_INPUT_LIMITS = Limits(bytes=1_048_576, depth=16, nodes=100_000, string_chars=512)
_REQUEST = "scicert-joint-chronology-request/1"
_CONTROL_ROLES = {"fit", "withheld", "tuned"}


def _read_object(manifest, objects, pin, byte_limit):
    pin = _pin(pin)
    key = pin.removeprefix("sha256:")
    ref = manifest["files"][pin]
    if (ref["sha256"] != pin or ref["path"] != "objects/" + key
            or type(ref["bytes"]) is not int or not 0 < ref["bytes"] <= byte_limit):
        raise ValueError("Chronology publication object differs from the selected inventory")
    return _read(objects, key, pin, ref["bytes"])


def _declarations(raw):
    request = decode(raw, _INPUT_LIMITS)
    keys = {"format", "request_id", "calibration", "model", "controls", "events", "contrasts"}
    if type(request) is not dict or request.keys() != keys or request["format"] != _REQUEST:
        raise ValueError("Unexpected paired chronology request")
    controls = request["controls"]
    if type(controls) is not list or not 0 < len(controls) <= 64:
        raise ValueError("Invalid declared chronology controls")
    roster = {}
    for row in controls:
        if (type(row) is not dict or row.keys() != {"id", "source", "role"}
                or type(row["id"]) is not str or row["id"] in roster
                or type(row["role"]) is not str or row["role"] not in _CONTROL_ROLES):
            raise ValueError("Invalid declared chronology control")
        roster[row["id"]] = (_pin(row["source"]), row["role"])
    if len({pin for pin, _ in roster.values()}) != len(roster):
        raise ValueError("Aliased declared chronology controls")
    return _pin(request["model"]), _pin(request["calibration"]), roster


def _receiver_pins(manifest):
    pins = {manifest["map_sha256"], manifest["proof_request_sha256"], manifest["w52"]["request_sha256"],
            manifest["transfer"]["receiver_registration_sha256"]}
    for row in manifest["endpoints"].values():
        if row["role"] == "upstream":
            pins.add(row[donor_contract().endpoint_key]["fit_forecast_sha256"])
        elif row["role"] == "downstream":
            pins.update(row["input_sha256s"].values())
        else:
            raise ValueError("Unexpected Time-Geology endpoint role")
    return pins


def _prepare_fit_selection(manifest, publication_pin, objects):
    if (manifest["format"], manifest["task_id"], manifest["status"]) != (
            PUBLICATION, "L-TIME-GEOLOGY-INPUTS", "ORIGINALS_PUBLISHED_AWAITING_GEOLEAN"):
        raise ValueError("Unrecognized Time-Geology publication")
    closure = manifest["w52"]["original_sha256s"]
    if type(closure) is not list:
        raise ValueError("Expected the exact W52 transfer original closure")
    closure = {_pin(pin) for pin in closure}
    raw_plan = _read_object(manifest, objects, manifest["w52"]["request_sha256"], LIMITS.bytes)
    plan = decode(raw_plan, LIMITS)
    if plan["format"] != "scicert-time-geology-transfer-request/2" or plan["chronologies"].keys() != set(ARMS):
        raise ValueError("Unexpected Time-Geology transfer plan")
    requests = [_pin(plan["chronologies"][role]) for role in ARMS]
    if len(set(requests)) != 2 or not set(requests) <= closure:
        raise ValueError("Invalid selected chronology pair")
    # Only the selected plan and two request envelopes are read before deriving the deny set.
    raw_requests = [_read_object(manifest, objects, pin, _INPUT_LIMITS.bytes) for pin in requests]
    (baseline, calibration, roster), (changed, common_curve, common_roster) = map(_declarations, raw_requests)
    if calibration != common_curve or roster != common_roster or baseline == changed:
        raise ValueError("Chronology requests differ in the shared control or calibration roster")
    fitted = [pin for pin, role in roster.values() if role == "fit"]
    denied = {pin for pin, role in roster.values() if role != "fit"}
    subjects = [baseline, changed, calibration, *fitted]
    selected_metadata = _receiver_pins(manifest)
    if (not fitted or len(set(subjects)) != len(subjects) or not set(subjects) <= closure
            or set(subjects + requests) & selected_metadata or set(subjects) & set(requests)):
        raise ValueError("Invalid exact fit original selection")
    if denied & (set(subjects + requests) | selected_metadata):
        raise ValueError("Withheld or tuned identity aliases a selected original")

    files = _selection(manifest, publication_pin, objects)
    source = f"import {MODULE}\n" + files["Proof.lean"].decode("utf-8") + f"\nnamespace {NAMESPACE}\n"
    source += "open GeoLean.Coupling.TimeGeologyReceiverInput (Original)\n"
    total = sum(len(raw) for name, raw in files.items() if name != "Proof.lean")

    def stage(name, pin, raw):
        nonlocal total, source
        total += len(raw)
        if total > MAX_STAGED:
            raise ValueError("Selected fit originals exceed the staging limit")
        source += render_document(name + "Document", raw, limits=_INPUT_LIMITS, source_limit=MAX_GENERATED - len(source))
        source += f'def {name} : Original := ⟨"{pin}", {name}DocumentBytes, {name}DocumentValue, {name}DocumentValid⟩\n'
        files[name + ".json"] = raw

    for role, pin, raw in zip(ARMS, requests, raw_requests, strict=True):
        stage(role + "Chronology", pin, raw)
    selected = []
    for index, pin in enumerate(subjects):
        name = f"fitOriginal{index}"
        stage(name, pin, _read_object(manifest, objects, pin, _INPUT_LIMITS.bytes))
        selected.append(name)
    source += f"""
def checked : Option Unit := do
  let (plan, _) ← TimeGeologyReceiverInput.registered
  let receiverArms ← TimeGeologyReceiverInput.projected
  {MODULE}.replay plan ⟨baselineChronology, changedChronology⟩ [{', '.join(selected)}] receiverArms

theorem receiverFitChronology : checked = some () := by decide +kernel
#print axioms receiverFitChronology
end {NAMESPACE}
"""
    files["Proof.lean"] = source.encode("utf-8")
    return files, denied


def select_replay_files(directory, publication_pin):
    root = _open_directory(directory)
    try:
        manifest = decode(_read(root, MANIFEST, publication_pin), LIMITS)
        objects = _open_directory("objects", root)
        try:
            files, _ = _prepare_fit_selection(manifest, publication_pin, objects)
            return files
        finally:
            os.close(objects)
    finally:
        os.close(root)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", type=Path, required=True)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    files = select_replay_files(args.publication, args.publication_sha256)
    args.output.mkdir()
    for name, raw in files.items():
        with (args.output / name).open("xb") as stream:
            stream.write(raw)


if __name__ == "__main__":
    main()
