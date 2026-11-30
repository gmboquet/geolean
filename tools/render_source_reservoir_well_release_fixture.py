#!/usr/bin/env python3
"""Stage calibrated well-release fixtures for development arithmetic only."""

import argparse
import json
import os
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.codec import decode
from geolean.core.wire_document_native import render_document
from tools.render_source_reservoir_original_charge import LIMITS, NAMESPACE, PREPARED
from tools.render_time_geology_receiver_input import MAX_GENERATED, MAX_STAGED, _open_directory, _pin, _read


MODULE = "GeoLean.Coupling.SourceReservoirWellRelease"
FORMAT = "geolean-development-source-reservoir-well-release/1"
SELECTION = "well-release-fixture.json"
ROLES = ("well", "method", "partition", "burial_calibration", "oil_calibration", "gas_calibration",
         "release", "observation", "worksheet", "review")
CLOCK_ROLES = ("protocol", "forecast", "release")


def stage_fixture(directory, publication_pin, selection_pin):
    """Use an explicitly selected development fixture with a synthetic release clock."""
    root = _open_directory(directory)
    try:
        finite = decode(_read(root, PREPARED, publication_pin), LIMITS)
        selected = decode(_read(root, SELECTION, selection_pin), LIMITS)
        if (set(selected) != {"format", "publication_sha256", "clock", "originals"}
                or selected["format"] != FORMAT or selected["publication_sha256"] != publication_pin
                or finite["format"] != "scicert-source-reservoir-geolean-preparation/1"
                or finite["adopted_wells_published"] is not False):
            raise ValueError("Expected explicitly selected development fixtures")
        originals = selected["originals"]
        clock = selected["clock"]
        if set(originals) != set(ROLES) or set(clock) != set(CLOCK_ROLES):
            raise ValueError("Development well fixture has the wrong original or clock roster")
        if any(set(clock[role]) != {"attestation_sha256", "at"} for role in CLOCK_ROLES):
            raise ValueError("Development well fixture has an incomplete clock")
        instants = [clock[role]["at"] for role in CLOCK_ROLES]
        attestations = [_pin(clock[role]["attestation_sha256"]) for role in CLOCK_ROLES]
        declared = [*map(_pin, originals.values()), *attestations]
        reserved = set(finite["transfer"]["original_sha256s"]) | {
            publication_pin, selection_pin, finite["transfer"]["request_sha256"], finite["transfer"]["result_sha256"],
        }
        if (any(type(instant) is not int for instant in instants)
                or not 0 <= instants[0] < instants[1] < instants[2] < 2**63
                or len(set(declared)) != len(declared) or reserved.intersection(declared)
                or originals["well"] != finite["roles"]["pending_well_protocol_sha256"]):
            raise ValueError("Development well fixture failed clock or original preflight")

        objects = _open_directory("objects", root)
        try:
            return render_release_sources(objects, finite, originals, attestations, instants)
        finally:
            os.close(objects)
    finally:
        os.close(root)


def render_release_sources(objects, finite, originals, attestations, instants, *, read_object=None,
                           authorize_release=None):
    # Candidate callers authorize the exact pinned release before either
    # payload is opened. Fixture callers only stage synthetic material.
    namespace = ("SourceReservoirDevelopmentWellInput" if authorize_release is None
                 else "SourceReservoirCandidateWellInput")
    source = (f"import Proof\nimport {MODULE}\nset_option maxRecDepth 100000\nset_option maxHeartbeats 200000000\n"
              f"namespace {namespace}\n"
              "open GeoLean.Coupling.TimeGeologyReceiverInput (Original)\n")
    read_object = read_object or _read
    total = 0
    staged = {}

    def stage(role):
        nonlocal source, total
        pin = originals[role]
        filename = pin.removeprefix("sha256:")
        ref = finite["files"][pin]
        if (ref["path"] != "objects/" + filename or ref["sha256"] != pin or type(ref["bytes"]) is not int
                or not 0 < ref["bytes"] <= LIMITS.bytes or total + ref["bytes"] > MAX_STAGED):
            raise ValueError(f"Invalid inventory bounds for development role {role}")
        raw = read_object(objects, filename, pin, ref["bytes"])
        total += len(raw)
        document = role.replace("_calibration", "Calibration") + "Document"
        source += render_document(document, raw, limits=LIMITS, source_limit=MAX_GENERATED - len(source))
        source += f'def {role} : Original := ⟨"{pin}", {document}Bytes, {document}Value, {document}Valid⟩\n'
        staged[role + ".json"] = raw
        return decode(raw, LIMITS)

    well = stage("well")
    if (well["measurement_method_sha256"] != originals["method"]
            or well["source_partition_sha256"] != originals["partition"]):
        raise ValueError("Development well protocol does not select the staged method and partition")
    method = stage("method")
    stage("partition")
    for quantity, role in zip(("burial_m", "oil_kg_c", "gas_kg_c"), ROLES[3:6], strict=True):
        if method["channels"][quantity]["calibration_sha256"] != originals[role]:
            raise ValueError(f"Development method selects a different calibration for {quantity}")
        stage(role)
    release = stage("release")
    if ((release["format"], release["request_sha256"], release["well_protocol_sha256"],
         release["forecast_attestation_sha256"], release["observation_sha256"], release["worksheet_sha256"]) !=
        ("scicert-source-reservoir-well-release/1", finite["transfer"]["request_sha256"], originals["well"],
         attestations[1], originals["observation"], originals["worksheet"])):
        if authorize_release is None:
            raise ValueError("Development release does not select both protected fixture payloads")
        raise ValueError("Selected release does not bind both protected originals")
    if authorize_release is not None:
        authorize_release(well)
    for role in ("observation", "worksheet", "review"):
        stage(role)

    literals = ", ".join([*(json.dumps(pin) for pin in attestations), *map(str, instants)])
    source += f"""
def selectedClock : {MODULE}.ReleaseClock := ⟨{literals}⟩

def selectedRelease : {MODULE}.Originals :=
  ⟨well, method, partition, ⟨burial_calibration, oil_calibration, gas_calibration⟩,
    release, observation, worksheet, review⟩

def result := {MODULE}.replay {NAMESPACE}.selected selectedClock selectedRelease

theorem checkedCalibratedWell : result.isSome = true := by decide +kernel
#print axioms checkedCalibratedWell
end {namespace}
"""
    staged["Well.lean"] = source.encode()
    return staged


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixture", type=Path, required=True)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--selection-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    staged = stage_fixture(args.fixture, args.publication_sha256, args.selection_sha256)
    args.output.mkdir()
    for name, raw in staged.items():
        with (args.output / name).open("xb") as stream:
            stream.write(raw)


if __name__ == "__main__":
    main()
