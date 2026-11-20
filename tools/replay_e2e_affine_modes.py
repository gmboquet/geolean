#!/usr/bin/env python3
"""Check the archived two-mode affine posterior with the development Lake build."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from replay_e2e_observations import FIXTURES, ROOT, fixture
from geolean.core.budget import Budget
from geolean.core.codec import raw_digest
from geolean.core.lean_audit import audit
from geolean.core.observation_native import render_source

MODULE = "GeoLean.Statistics.E2EJointFittedModes"
NAMESPACE = "ControlledObservationInput"
REFERENCE_FIXTURE = "sha256:a90d0de2952e3dab26a25b01b096e8cba551d2af89ce19336c69f2b385539be9"
AUDITS = (
    "protocolValid", "contextValid", "fittedCertified", "originalModeRoster",
    "originalComponentRoster", "retainedNormalizes", "retainedNominalEnclosed",
    "confirmationCannotEnterFit",
)


def source_and_inputs():
    originals = fixture()
    affine = (FIXTURES / "affine_observations.csv").read_bytes()
    protocol = json.loads(originals.protocol)
    attachments = [row for row in protocol["inputs"] if row["id"] == "affine-observations"]
    if len(attachments) != 1 or (attachments[0]["sha256"], attachments[0]["bytes"]) != (
        raw_digest(affine), len(affine)
    ):
        raise ValueError("Archived affine observation input does not match the frozen protocol")

    reference_bytes = (FIXTURES / "affine_inverse_reference.json").read_bytes()
    reference_digest = raw_digest(reference_bytes)
    if reference_digest != REFERENCE_FIXTURE:
        raise ValueError("Archived affine inverse reference changed")
    reference = json.loads(reference_bytes)
    nominal = Fraction(reference["normalizer"])
    template = (ROOT / "tests/lean/support/ArchivedAffineModes.lean.in").read_text()
    for marker, value in (
        ("@AFFINE_CSV@", json.dumps(affine.decode("ascii"))),
        ("@NOMINAL_NUMERATOR@", str(nominal.numerator)),
        ("@NOMINAL_DENOMINATOR@", str(nominal.denominator)),
    ):
        template = template.replace(marker, value)
    proof = render_source(originals.protocol, originals.context, originals.chronology, originals.fossils,
                          originals.publication, budget=Budget(), fitted=True)
    return f"import {MODULE}\n" + proof + template, {
        **originals.identities(), "affine_observations": raw_digest(affine),
        "inverse_reference_fixture": reference_digest,
        "inverse_reference_source": reference["source_sha256"],
    }


def replay(lake, destination, seconds):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Replay destination already exists")
    source, inputs = source_and_inputs()
    subprocess.run([lake, "build", "+" + MODULE], cwd=ROOT, check=True)
    compiler = subprocess.check_output([lake, "env", "lean", "--githash"], cwd=ROOT, text=True).strip()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-affine-modes-", dir=destination.parent) as scratch:
        output = Path(scratch) / "replay"
        output.mkdir()
        proof = output / "Proof.lean"
        compiled = output / "Proof.olean"
        proof.write_bytes(source.encode("utf-8"))
        flags = ["-j", "1", "--tstack=65536"]
        command = [lake, "env", "lean", *flags, f"--root={output}", "-o", str(compiled), str(proof)]
        run = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, timeout=seconds)
        audits = audit(run.stdout, [f"{NAMESPACE}.{name}" for name in AUDITS])
        if run.returncode or not all(result["passed"] for result in audits.values()) or not compiled.is_file():
            raise RuntimeError(run.stdout)
        report = {
            "format": "geolean-retained-affine-posterior/1",
            "scope": "Archived affine age-mode normalizer and original fitted count products",
            "inputs": inputs,
            "lean_commit": compiler,
            "compiler_arguments": [*flags, "--root=<replay>", "-o", "<proof-object>", "<proof-source>"],
            "proof_source_sha256": raw_digest(proof.read_bytes()),
            "proof_object_sha256": raw_digest(compiled.read_bytes()),
            "audit": audits,
            "independent_host_approval": False,
        }
        (output / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        if destination.exists() or destination.is_symlink():
            raise ValueError("Replay destination appeared concurrently")
        output.rename(destination)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--destination", required=True, type=Path)
    parser.add_argument("--seconds", type=int, default=180)
    args = parser.parse_args()
    command = str(Path(args.lake).resolve()) if "/" in args.lake else args.lake
    report = replay(command, args.destination.absolute(), args.seconds)
    print(json.dumps({"accepted": list(report["audit"])}))


if __name__ == "__main__":
    main()
