#!/usr/bin/env python3
"""Replay the archived shared-age declaration and its observation bindings."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from replay_e2e_affine_modes import AUDITS, NAMESPACE, ROOT, source_and_inputs
from replay_e2e_registered_posterior import compile_proof, trajectory_source
from geolean.core.codec import raw_digest
from geolean.core.wire_document_native import render_document

ALIGNMENT = ROOT / "tests/fixtures/e2e_shared_age/alignment.json"
ALIGNMENT_PIN = "sha256:bcd39ec20e88e865a78dfe7d303c724a90f894405412ee54d8c13ff35aabcf99"
TEMPLATE = ROOT / "tests/lean/support/RegisteredAgeDeclaration.lean.in"
METHOD = "GeoLean.Dynamics.ForcedSharedAgeSupport"
PROOF = "RegisteredAgeDeclaration"
ROOTS = tuple(f"{PROOF}.{name}" for name in (
    "alignmentValid", "preservedSharedAgeAxes", "registeredPrior", "registeredPartition",
    "fullContinuum", "substitutedReadoutsRefused", "absentAttachmentRefused",
    "firstOriginalClockRoundTrip", "zeroOriginalClockScaleRefused",
    "originalCalibrationReadingsSharedShift",
))


def proof_sources():
    raw = ALIGNMENT.read_bytes()
    if raw_digest(raw) != ALIGNMENT_PIN:
        raise ValueError("Archived shared-age declaration changed")
    observation_source, observations = source_and_inputs()
    _, trajectory = trajectory_source()
    pins = {
        "ALIGNMENT_SHA": ALIGNMENT_PIN,
        "AFFINE_SHA": trajectory["affine.json"],
        "CHRONOLOGY_SHA": observations["chronology"],
        "READOUT_SHA": observations["affine_observations"],
        "FORCING_SHA": trajectory["registration.json"],
    }
    declaration_source = TEMPLATE.read_text()
    for key, value in {"ALIGNMENT_DOCUMENT": render_document("alignment", raw), **pins}.items():
        declaration_source = declaration_source.replace(f"@{key}@", value)
    return observation_source, declaration_source, {"protocol": observations["protocol"], **pins}


def replay(lake, destination, seconds):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Replay destination already exists")
    deadline = monotonic() + seconds
    observations, declaration, pins = proof_sources()
    subprocess.run([lake, "build", "+" + METHOD], cwd=ROOT, check=True,
                   timeout=max(0, deadline - monotonic()))
    dependencies = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True,
                                           timeout=max(0, deadline - monotonic())).strip()
    compiler = subprocess.check_output([lake, "env", "lean", "--githash"], cwd=ROOT, text=True,
                                       timeout=max(0, deadline - monotonic())).strip()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-shared-age-registration-", dir=destination.parent) as scratch:
        output = Path(scratch) / "replay"
        output.mkdir()
        search_path = os.pathsep.join((str(output), dependencies))
        observation = compile_proof(lake, search_path, output, "ControlledAffineModes",
                                    observations, [f"{NAMESPACE}.{name}" for name in AUDITS], deadline)
        checked = compile_proof(lake, search_path, output, PROOF, declaration, ROOTS, deadline)
        report = {
            "format": "geolean-local-shared-age-registration/1",
            "scope": "Archived alignment, original observation axes, prior and registered continuum partition",
            "independent_host_approval": False,
            "candidate_protocol_attachment_established": False,
            "lean_commit": compiler,
            "inputs": pins,
            "proofs": {"ControlledAffineModes": observation, PROOF: checked},
        }
        (output / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        if destination.exists() or destination.is_symlink():
            raise RuntimeError("Replay destination appeared concurrently")
        output.rename(destination)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--destination", required=True, type=Path)
    parser.add_argument("--seconds", type=int, default=240, help="Total replay budget in seconds")
    args = parser.parse_args()
    lake = str(Path(args.lake).resolve()) if "/" in args.lake else args.lake
    report = replay(lake, args.destination.absolute(), args.seconds)
    print(json.dumps({"accepted": list(report["proofs"][PROOF]["audit"])}))


if __name__ == "__main__":
    main()
