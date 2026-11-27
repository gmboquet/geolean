#!/usr/bin/env python3
"""Check the archived two-mode affine posterior with the development Lake build."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools.replay_e2e_observations import FIXTURES, ROOT, fixture
from tools.replay_e2e_retained_history import HISTORY_DIGEST
from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.lean_audit import audit
from geolean.core.observation_native import render_source
from geolean.core.registered_fem_native import producer_source_digest
from geolean.core.wire_document_native import render_document

MODULE = "GeoLean.Statistics.E2EJointFittedModes"
CONTEXT_MODULE = "GeoLean.Statistics.E2EAffineContext"
PRODUCER_MODULE = "GeoLean.Statistics.E2EAffineProducer"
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


CONTEXT_AUDITS = (
    "exactAffineObservationContext", "changedAffineOutputUnitsRefused",
    "calendarClockSubstitutionRefused", "changedAffineReadingRefused",
)


def context_proof(inputs):
    originals = fixture()
    archive_path = FIXTURES.parent / "e2e_registered_fem" / "development-inputs.tar.gz"
    with tarfile.open(archive_path) as archive:
        affine_model = archive.extractfile("affine.json").read()
    context = decode(originals.context)
    source_sha = raw_digest(affine_model)
    attachments = [row for row in context["source"]["attachments"] if row["id"] == "affine-source"]
    if len(attachments) != 1 or (attachments[0]["sha256"], attachments[0]["bytes"]) != (
        source_sha, len(affine_model)
    ):
        raise ValueError("Archived affine model does not match the scientific context")
    model = producer_source_digest(decode(affine_model))
    if model != context["source"]["identity"]:
        raise ValueError("Archived affine model identity changed")
    identities = {
        "affine_source": source_sha,
        "normalized_model": model,
        "model_target": context["model_target"]["identity"],
        "observation_support": context["observation_support"]["identity"],
    }
    pins = (inputs["protocol"], source_sha, inputs["affine_observations"], model,
            identities["model_target"], identities["observation_support"])
    template = (ROOT / "tests/lean/support/ArchivedAffineContext.lean.in").read_text()
    template = template.replace("@CONTEXT_PINS@", ", ".join(map(json.dumps, pins)))
    template = template.replace("@AFFINE_MODEL@", json.dumps(affine_model.decode("ascii")))
    for marker, section, field, value in (
        ("CHANGED_OUTPUT_UNIT", "model_target", "output_unit", [1, 0, 0, 0, 0, 0, 0]),
        ("CHANGED_TIME_UNIT", "observation_support", "time_unit", "years_BP"),
        ("CHANGED_READOUT", "observation_support", "observations", None),
    ):
        changed = decode(originals.context)
        if field == "observations":
            changed[section][field][0]["values"][0] = "1/5"
        else:
            changed[section][field] = value
        raw = canonical(changed)
        identities[marker.lower()] = raw_digest(raw)
        template = template.replace(f"@{marker}@", json.dumps(raw.decode("ascii")))
    return template, identities


PRODUCER_AUDITS = (
    "exactProducerReadoutLaw", "changedProducerLawRefused", "changedProducerReadoutRefused",
)


def producer_proof():
    history = (FIXTURES.parent / "e2e_trajectory" / "retained-history.json").read_bytes()
    if raw_digest(history) != HISTORY_DIGEST:
        raise ValueError("Archived trajectory input changed")
    template = (ROOT / "tests/lean/support/ArchivedAffineProducer.lean.in").read_text()
    document = render_document("archivedProducer", history, source_limit=1_048_576)
    return template.replace("@ARCHIVED_HISTORY@", document)


def replay(lake, destination, seconds, *, producer=False):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Replay destination already exists")
    source, inputs = source_and_inputs()
    context, context_inputs = context_proof(inputs)
    source = f"import {CONTEXT_MODULE}\n" + source + context
    inputs.update(context_inputs)
    modules = [MODULE, CONTEXT_MODULE]
    expected_audits = (*AUDITS, *CONTEXT_AUDITS)
    scope = "Archived affine age modes, fitted observations and normalized model-time support"
    if producer:
        modules.append(PRODUCER_MODULE)
        source = f"import {PRODUCER_MODULE}\n" + source + producer_proof()
        expected_audits += PRODUCER_AUDITS
        inputs["producer_history"] = HISTORY_DIGEST
        scope += " with exact original producer readout laws"
    subprocess.run([lake, "build", *("+" + module for module in modules)], cwd=ROOT, check=True)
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
        audits = audit(run.stdout, [f"{NAMESPACE}.{name}" for name in expected_audits])
        if run.returncode or not all(result["passed"] for result in audits.values()) or not compiled.is_file():
            raise RuntimeError(run.stdout)
        report = {
            "format": "geolean-retained-affine-posterior/1",
            "scope": scope,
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
    parser.add_argument("--producer-context", action="store_true", help="Also replay the archived producer readouts")
    args = parser.parse_args()
    command = str(Path(args.lake).resolve()) if "/" in args.lake else args.lake
    report = replay(command, args.destination.absolute(), args.seconds, producer=args.producer_context)
    print(json.dumps({"accepted": list(report["audit"])}))


if __name__ == "__main__":
    main()
