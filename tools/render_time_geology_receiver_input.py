#!/usr/bin/env python3
"""Stage exact Time–Geology publication objects for GeoLean receiver replay."""

import argparse
import ast
import json
import os
import pkgutil
from pathlib import Path
import re
import stat
import sys
from types import SimpleNamespace

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.budget import Limits
from geolean.core.codec import decode, raw_digest
from geolean.core.wire_document_native import MODULE as WIRE_MODULE, render_document


MANIFEST = "time-geology-originals.json"
PUBLICATION = "scicert-time-geology-input-publication/1"
LIMITS = Limits(bytes=4 * 1024 * 1024, depth=20, nodes=180_000, string_chars=4096)
MAX_STAGED = 36 * 1024 * 1024
MAX_GENERATED = 64 * 1024 * 1024
ARMS = ("baseline", "changed")
PIN = re.compile(r"sha256:[0-9a-f]{64}")

# The donor profile belongs to the integration package, outside the generic
# library. Check the exact installed bytes before interpreting literal data.
# Neither the transfer request nor the endpoint may choose its own schema.
DONOR_PROFILE = "geolean/core/chronology_donor.py"
DONOR_SHA256 = "sha256:64b922aeafff936cde76396ef02e6741eedce80367ea97844107fd8273d6c0f5"


def donor_contract():
    try:
        raw = pkgutil.get_data("geolean.core", "chronology_donor.py")
    except OSError as exc:
        raise ValueError("Install the registered chronology donor profile for this replay") from exc
    if raw is None or raw_digest(raw) != DONOR_SHA256:
        raise ValueError("Missing or changed chronology donor profile")
    # Read the literal only. No imports or other code in a profile are run.
    return SimpleNamespace(**ast.literal_eval(raw.decode("ascii").split("PROFILE = ", 1)[1]))


def _lean_contract(donor):
    fields = (donor.case, donor.task, donor.regime, donor.forecast_format, donor.forecast_key,
              donor.registration_key, donor.registrations_key)
    return "def donor : DonorContract := ⟨" + ", ".join(map(json.dumps, fields)) + "⟩"


CLAIMS = """
def roles : Option (List GeoLean.Coupling.TimeGeologyRegimeRoster.Endpoint) := do
  let upstream :: receivers ← GeoLean.Coupling.TimeGeologyRegimeRoster.replay
    linkMap.pin linkMap.value formalRequest.value | none
  guard (upstream.caseId = donor.caseId ∧ upstream.nativeTask = donor.nativeTask)
  return receivers

def registered := roles.bind fun receivers =>
  registration donor linkMap.pin fitForecast.pin receivers transferPlan receiverRegistration

def selected := registered.bind fun (plan, slots) => selectOriginals plan slots published

def projected := do
  let (plan, slots) ← registered
  let imports ← selectOriginals plan slots published
  project plan fitForecast imports

private def aliasedReservoir : Option (List PublishedReceiver) := do
  let first :: second :: _ ← pure (published.filter fun row => row.caseId == "RESERVOIR_FORMATION") | none
  let changed := published.map fun row =>
    if row.caseId == second.caseId && row.regime == second.regime then
      {row with originals := {row.originals with baseline :=
        {first.originals.baseline with pin := row.originals.baseline.pin}}}
    else row
  return changed

def refusedAlias := do
  let (plan, slots) ← registered
  let changed ← aliasedReservoir
  selectOriginals plan slots changed

theorem receiverRegistrationRoster : (registered.map fun result => result.2.length) = some 6 := by
  decide +kernel

theorem receiverOriginalIdentity : (selected.map List.length) = some 6 := by
  decide +kernel

theorem receiverArmProjection : (projected.map List.length) = some 6 := by
  decide +kernel

theorem receiverRegimeAliasRefused : aliasedReservoir.isSome = true ∧ refusedAlias.isNone = true := by
  decide +kernel

#print axioms receiverRegistrationRoster
#print axioms receiverOriginalIdentity
#print axioms receiverArmProjection
#print axioms receiverRegimeAliasRefused
end TimeGeologyReceiverInput
"""


def _pin(pin):
    if type(pin) is not str or PIN.fullmatch(pin) is None:
        raise ValueError("Invalid publication digest")
    return pin


def _read(parent, filename, pin, size=None):
    fd = os.open(filename, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent)
    with os.fdopen(fd, "rb") as file:
        metadata = os.fstat(file.fileno())
        if not stat.S_ISREG(metadata.st_mode) or not 0 < metadata.st_size <= LIMITS.bytes:
            raise ValueError(f"Invalid original file: {filename}")
        raw = file.read(LIMITS.bytes + 1)
    if len(raw) != metadata.st_size or (size is not None and len(raw) != size) or raw_digest(raw) != _pin(pin):
        raise ValueError(f"Original identity differs: {filename}")
    return raw


def _open_directory(path, parent=None):
    return os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY, dir_fd=parent)


def _selection(manifest, publication_pin, object_directory):
    files = {}
    declarations = []
    staged_pins = set()
    total = 0
    generated = 0

    def stage(name, pin):
        nonlocal total, generated
        pin = _pin(pin)
        filename = pin.removeprefix("sha256:")
        entry = manifest["files"][pin]
        if (pin in staged_pins or entry["sha256"] != pin or entry["path"] != "objects/" + filename
                or type(entry["bytes"]) is not int or not 0 < entry["bytes"] <= LIMITS.bytes):
            raise ValueError(f"Invalid object inventory entry for {name}")
        total += entry["bytes"]
        if total > MAX_STAGED:
            raise ValueError("Selected replay inputs exceed the staging limit")
        raw = _read(object_directory, filename, pin, entry["bytes"])
        document = decode(raw, LIMITS)
        syntax = render_document(name + "Document", raw, limits=LIMITS, source_limit=MAX_GENERATED - generated)
        generated += len(syntax)
        declarations.append(syntax)
        files[name + ".json"] = raw
        staged_pins.add(pin)
        declarations.append(
            f'def {name} : Original := ⟨"{pin}", {name}DocumentBytes, {name}DocumentValue, {name}DocumentValid⟩'
        )
        return document

    if (manifest["format"], manifest["task_id"], manifest["status"]) != (
            PUBLICATION, "L-TIME-GEOLOGY-INPUTS", "ORIGINALS_PUBLISHED_AWAITING_GEOLEAN"):
        raise ValueError("Unrecognized Time-Geology publication")
    if any(manifest[key] is not False for key in ("geolean_handoff_bound", "field_qualification_established",
                                                  "independent_cross_pilot_requirement_met")):
        raise ValueError("Expected the original publication before formal intake")
    link_map = stage("linkMap", manifest["map_sha256"])
    stage("formalRequest", manifest["proof_request_sha256"])
    transfer = stage("transferPlan", manifest["w52"]["request_sha256"])
    stage("receiverRegistration", manifest["transfer"]["receiver_registration_sha256"])
    upstream = link_map["upstream"]
    downstream = link_map["downstream"]
    endpoints = manifest["endpoints"]
    if len(downstream) != 6 or {row["native_task"] for row in [upstream, *downstream]} != endpoints.keys():
        raise ValueError("Publication endpoint roster differs from the selected map")

    def endpoint(mapped, role):
        row = endpoints[mapped["native_task"]]
        if (row["case_id"], row["regime_cell"], row["role"], row["charter_task"], row["retained_original_role"]) != (
                mapped["pilot"], mapped["regime"], role, mapped["charter_task"], mapped["retained_original_role"]):
            raise ValueError(f"Publication endpoint differs: {mapped['native_task']}")
        return row

    donor = donor_contract()
    if (upstream["pilot"], upstream["native_task"]) != (donor.case, donor.task):
        raise ValueError("Unexpected registered chronology donor")
    forecast_pin = endpoint(upstream, "upstream")[donor.endpoint_key]["fit_forecast_sha256"]
    if transfer[donor.forecast_key] != forecast_pin:
        raise ValueError("Fit forecast differs from the selected transfer")
    stage("fitForecast", forecast_pin)
    published = []
    for index, mapped in enumerate(downstream):
        row = endpoint(mapped, "downstream")
        pins = row["input_sha256s"]
        if pins.keys() != set(ARMS):
            raise ValueError(f"Publication arms differ: {mapped['native_task']}")
        names = []
        for arm in ARMS:
            name = f"receiver{index}{arm.capitalize()}"
            stage(name, pins[arm])
            names.append(name)
        case = json.dumps(row["case_id"])
        regime = json.dumps(row["regime_cell"])
        published.append(f"⟨{case}, {regime}, ⟨{', '.join(names)}⟩⟩")
    source = "\n".join([
        "import GeoLean.Coupling.TimeGeologyReceiverInput", f"import {WIRE_MODULE}",
        "set_option maxRecDepth 100000", "set_option maxHeartbeats 200000000",
        "namespace TimeGeologyReceiverInput",
        "open GeoLean.Wire GeoLean.Coupling.TimeGeologyReceiverInput",
        f'def publicationPin : String := "{publication_pin}"', *declarations,
        "def published : List PublishedReceiver := [" + ",\n  ".join(published) + "]",
        _lean_contract(donor), CLAIMS,
    ])
    return {**files, "Proof.lean": source.encode("utf-8")}


def select_replay_files(directory, publication_pin):
    """Read only the selected receiver, registration, plan and fit originals."""
    root = _open_directory(directory)
    try:
        manifest = decode(_read(root, MANIFEST, publication_pin), LIMITS)
        objects = _open_directory("objects", root)
        try:
            return _selection(manifest, publication_pin, objects)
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
