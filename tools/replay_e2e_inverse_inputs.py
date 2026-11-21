#!/usr/bin/env python3
"""Resolve the archived shared-age inputs under a development registration."""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from replay_e2e_observations import FIXTURES, ROOT, fixture
from replay_e2e_registered_posterior import FLAGS, trajectory_documents
from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.lean_audit import audit
from geolean.core.observation_native import render_source

MODULE = "GeoLean.Dynamics.SharedAgeInverseInputs"
TEMPLATE = ROOT / "tests/lean/support/OriginalInverseInputs.lean.in"
ALIGNMENT = ROOT / "tests/fixtures/e2e_shared_age/alignment.json"
ALIGNMENT_SHA = "sha256:bcd39ec20e88e865a78dfe7d303c724a90f894405412ee54d8c13ff35aabcf99"
AUDITS = (
    "ControlledObservationInput.protocolValid",
    "ControlledObservationInput.contextValid",
    "ControlledObservationInput.fittedCertified",
    MODULE + ".resolve_sound",
    MODULE + ".replay_sound",
)


def inputs_and_proof():
    observations = fixture()
    documents, _ = trajectory_documents()
    alignment = ALIGNMENT.read_bytes()
    if raw_digest(alignment) != ALIGNMENT_SHA:
        raise ValueError("Archived alignment changed")
    readouts = (FIXTURES / "affine_observations.csv").read_bytes()
    protocol = decode(observations.protocol)
    for name, role, label, raw in (
        ("upstream-fem-forcing", "registered-upstream-fem-forcing", "upstream_fem_forcing", documents["registration.json"]),
        ("shared-bp-age-alignment", "registered-shared-bp-acquisition-alignment", "shared_bp_age_alignment", alignment),
    ):
        protocol["inputs"].append({
            "id": name, "role": role, "origin": "controlled", "media_type": "application/json",
            "path": f"data/{label}.json", "bytes": len(raw), "sha256": raw_digest(raw),
        })
    protocol_id = raw_digest(b"scicert-core/0.2\0" + canonical({
        "format": "scicert-e2e-geoscience-protocol-identity/0.1",
        "protocol": {key: value for key, value in protocol.items() if key != "identity"},
    }))
    protocol["identity"]["digest"] = protocol_id
    protocol_raw = canonical(protocol)
    context = decode(observations.context)
    context["protocol"] = {"identity": protocol_id, "source_sha256": raw_digest(protocol_raw)}
    context_raw = canonical(context)
    changed = decode(documents["request.json"])
    changed["energy_error_bound"] = "3/1"
    inputs = {
        **documents, "alignment.json": alignment, "protocol.json": protocol_raw, "context.json": context_raw,
        "chronology.csv": observations.chronology, "fossils.csv": observations.fossils, "readouts.csv": readouts,
        "observation-publication.json": observations.publication, "changed-request.json": canonical(changed),
    }
    template = TEMPLATE.read_text()
    for key, pin in (
        ("PROTOCOL", protocol_id), ("ALIGNMENT", ALIGNMENT_SHA),
        ("PACKET", decode(documents["numerical.json"])["identities"]["packet_sha256"]),
        ("AFFINE", raw_digest(documents["affine.json"])), ("CHRONOLOGY", raw_digest(observations.chronology)),
        ("READOUTS", raw_digest(readouts)), ("REGISTRATION", raw_digest(documents["registration.json"])),
    ):
        template = template.replace(f"@{key}@", json.dumps(pin))
    observed = render_source(protocol_raw, context_raw, observations.chronology, observations.fossils,
                             observations.publication, budget=Budget(), fitted=True)
    return inputs, f"import {MODULE}\n" + observed + template


def replay(lake, destination, seconds):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Replay destination already exists")
    deadline = monotonic() + seconds
    inputs, source = inputs_and_proof()
    subprocess.run([lake, "build", "+" + MODULE], cwd=ROOT, check=True, timeout=max(0, deadline - monotonic()))
    compiler = subprocess.check_output([lake, "env", "lean", "--githash"], cwd=ROOT, text=True,
                                       timeout=max(0, deadline - monotonic())).strip()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-inverse-inputs-", dir=destination.parent) as scratch:
        output = Path(scratch) / "replay"
        output.mkdir()
        documents = Path(scratch) / "inputs"
        documents.mkdir()
        for name, raw in inputs.items():
            (documents / name).write_bytes(raw)
        proof = output / "OriginalInverseInputs.lean"
        proof.write_bytes(source.encode("utf-8"))
        run = subprocess.run([lake, "env", "lean", *FLAGS, f"--root={output}", "--run", str(proof), str(documents)],
                             cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                             timeout=max(0, deadline - monotonic()))
        declarations = audit(run.stdout, AUDITS)
        observed = [line for line in run.stdout.splitlines() if line.startswith(("Resolved ", "Refused "))]
        if run.returncode or len(observed) != 2 or not all(item["passed"] for item in declarations.values()):
            raise RuntimeError(run.stdout)
        report = {
            "format": "geolean-local-shared-age-original-input-resolution/1",
            "scope": "Archived FEM and observations under a development protocol with registered forcing and alignment.",
            "history_document_scope": "The archived trajectory is reused for roster and cell document resolution.",
            "lean_commit": compiler,
            "compiler_flags": FLAGS,
            "input_sha256": {name: raw_digest(raw) for name, raw in inputs.items()},
            "proof_source_sha256": raw_digest(proof.read_bytes()),
            "audit": declarations,
            "observed": observed,
            "full_inverse_report_replayed": False,
            "scicert_candidate_binding_established": False,
            "independent_host_approval": False,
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
    parser.add_argument("--seconds", type=int, default=360)
    args = parser.parse_args()
    lake = str(Path(args.lake).resolve()) if "/" in args.lake else args.lake
    result = replay(lake, args.destination.absolute(), args.seconds)
    print("\n".join(result["observed"]))


if __name__ == "__main__":
    main()
