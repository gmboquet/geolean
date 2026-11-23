#!/usr/bin/env python3
"""Replay original shared-age inputs and audit their exact Lean conclusion."""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from replay_e2e_observations import FIXTURES, ROOT, fixture
from replay_e2e_registered_posterior import FLAGS, trajectory_documents
from geolean.core.budget import Budget, Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.lean_audit import audit
from geolean.core.lean_bridge import LeanInstallation
from geolean.core.observation_native import render_source
from geolean.core.shared_age_inverse_native import replay as replay_candidate

MODULE = "GeoLean.Dynamics.SharedAgeInverseInputs"
TEMPLATE = ROOT / "tests/lean/support/OriginalInverseInputs.lean.in"
STUDY = "GeoLean.Historical.SharedStudyIdentification"
STUDY_TEMPLATE = ROOT / "tests/lean/support/OriginalStudyBinding.lean.in"
STUDY_AUDITS = (STUDY + ".mismatched_originals_refused", STUDY + ".replay_sound")
ALIGNMENT = ROOT / "tests/fixtures/e2e_shared_age/alignment.json"
ALIGNMENT_SHA = "sha256:bcd39ec20e88e865a78dfe7d303c724a90f894405412ee54d8c13ff35aabcf99"
AUDITS = (
    "ControlledObservationInput.protocolValid",
    "ControlledObservationInput.contextValid",
    "ControlledObservationInput.fittedCertified",
    MODULE + ".resolve_sound",
    MODULE + ".replay_sound",
)


def _study_binding(inputs):
    from replay_e2e_forward import check_endpoint_reference, inputs_and_proof as forward_fixture, publication

    archived, _, _ = forward_fixture()
    source = decode(archived["sourceProtocol"])
    protocol = decode(inputs["protocol.json"])
    registration = inputs["registration.json"]
    report = publication(source, protocol, decode(registration), decode(inputs["numerical.json"]),
                         raw_digest(registration))
    if check_endpoint_reference(report, source) != 8:
        raise ValueError("Missing independent forward terminal checks")
    inputs.update({"forward-source.json": archived["sourceProtocol"], "matched-forward.json": canonical(report),
                   "separate-execution.json": archived["executionProtocol"], "separate-forward.json": archived["forward"]})
    reservoir = report["reservoirs"]
    forcing = reservoir["registered_reservoir_forcing"]
    pins = (report["diffusion"]["model_sha256"], reservoir["reservoir_model_sha256"],
            forcing["registration_sha256"], forcing["fem_packet_sha256"], forcing["sampling_model_sha256"])
    return STUDY_TEMPLATE.read_text().replace("@FORWARD_PINS@", ", ".join(map(json.dumps, pins)))


def inputs_and_proof(*, check_forward_binding=False):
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
    binding = _study_binding(inputs) if check_forward_binding else ""
    template = template.replace("@FORWARD_BINDING@\n", binding)
    imports = f"import {MODULE}\n" + (f"import {STUDY}\n" if check_forward_binding else "")
    audits = "".join(f"\n#print axioms {name}\n" for name in STUDY_AUDITS) if check_forward_binding else ""
    return inputs, imports + observed + template + audits


def replay(lake, destination, seconds, *, check_forward_binding=False):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Replay destination already exists")
    deadline = monotonic() + seconds
    inputs, source = inputs_and_proof(check_forward_binding=check_forward_binding)
    build = STUDY if check_forward_binding else MODULE
    subprocess.run([lake, "build", "+" + build], cwd=ROOT, check=True, timeout=max(0, deadline - monotonic()))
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
        declarations = audit(run.stdout, AUDITS + (STUDY_AUDITS if check_forward_binding else ()))
        observed = [line for line in run.stdout.splitlines() if line.startswith(("Matched ", "Resolved ", "Refused "))]
        if (run.returncode or len(observed) != (4 if check_forward_binding else 2)
                or not all(item["passed"] for item in declarations.values())):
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
        if check_forward_binding:
            report["scope"] = "Original forward publication and inverse input resolution under one development protocol."
            report["forward_input_binding_checked"] = True
        (output / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        if destination.exists() or destination.is_symlink():
            raise RuntimeError("Replay destination appeared concurrently")
        output.rename(destination)
    return report


def candidate_replay(args):
    bundle = args.bundle.resolve()
    installation = LeanInstallation(
        bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
        environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
        expected_environment=args.expected, timeout=args.seconds, measure_compiler=True,
    )
    destination = args.destination.absolute()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-inverse-candidate-", dir=destination.parent) as scratch:
        output = Path(scratch) / "replay"
        report = replay_candidate(
            args.inventory, args.inventory_sha256, args.request_sha256, installation, output / "Proof.lean",
            budget=Budget(Limits(seconds=args.seconds)), proof_request=args.proof_request,
            forward_inventory=args.forward_inventory, expected_forward_inventory=args.forward_inventory_sha256,
        )
        (output / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        if destination.exists() or destination.is_symlink():
            raise RuntimeError("Replay destination appeared concurrently")
        output.rename(destination)
    print(json.dumps({"accepted": report["theorem"], "inventory_sha256": report["inventory_sha256"]}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", help="Lake executable for the archived development inputs")
    parser.add_argument("--inventory", type=Path, help="Path to the candidate's geolean-original-inputs.json")
    parser.add_argument("--inventory-sha256", help="Independently selected original inventory digest")
    parser.add_argument("--request-sha256", help="Independently selected proof request digest")
    parser.add_argument("--proof-request", type=Path, help="Original request file for checking the declared roles")
    parser.add_argument("--forward-inventory", type=Path, help="Original forward-original-inputs.json for the shared study")
    parser.add_argument("--forward-inventory-sha256", help="Independently selected forward inventory digest")
    parser.add_argument("--bundle", type=Path, help="Approved proof environment bundle")
    parser.add_argument("--expected", help="Independently selected environment manifest digest")
    parser.add_argument("--destination", required=True, type=Path)
    parser.add_argument("--seconds", type=int)
    parser.add_argument("--check-forward-binding", action="store_true",
                        help="Check the archived development forward publication against the resolved inverse data")
    args = parser.parse_args()
    args.seconds = args.seconds if args.seconds is not None else (1200 if args.inventory else 360)
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    if args.destination.exists() or args.destination.is_symlink():
        parser.error("Replay destination already exists")
    context = (args.inventory_sha256, args.request_sha256, args.bundle, args.expected)
    forward = (args.forward_inventory, args.forward_inventory_sha256)
    if args.inventory:
        if args.lake or args.check_forward_binding or not all(context):
            parser.error("Candidate replay requires --inventory-sha256, --request-sha256, --bundle and --expected")
        if any(forward) and (not all(forward) or not args.proof_request):
            parser.error("Shared-study matching requires --forward-inventory, --forward-inventory-sha256 and --proof-request")
        candidate_replay(args)
        return
    if any(context) or args.proof_request or any(forward):
        parser.error("Candidate replay options require --inventory")
    lake = args.lake or "lake"
    lake = str(Path(lake).resolve()) if "/" in lake else lake
    result = replay(lake, args.destination.absolute(), args.seconds, check_forward_binding=args.check_forward_binding)
    print("\n".join(result["observed"]))


if __name__ == "__main__":
    main()
