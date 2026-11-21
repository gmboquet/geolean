#!/usr/bin/env python3
"""Prove a development forward publication from the archived registered FEM inputs."""

import argparse
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from replay_e2e_observations import ROOT, fixture
from replay_e2e_registered_posterior import FLAGS, compile_proof, trajectory_documents
from geolean.core.codec import canonical, decode, raw_digest

MODULE = "GeoLean.Dynamics.E2EForwardPublication"
TEMPLATE = ROOT / "tests/lean/support/RegisteredForwardPublication.lean.in"
ROOTS = tuple("ArchivedForward." + declaration for declaration in (
    "checked", "certified", "wrongTerminalRefused", "observationUseRefused",
    "wrongFEMRequestRefused",
))


def protocol_identity(protocol):
    return raw_digest(b"scicert-core/0.2\0" + canonical({
        "format": "scicert-e2e-geoscience-protocol-identity/0.1",
        "protocol": {key: value for key, value in protocol.items() if key != "identity"},
    }))


def wire(number):
    return f"{number.numerator}/{number.denominator}"


def band(lower, upper):
    return {"lower": wire(lower), "upper": wire(upper)}


def decay_bounds(argument):
    """Use the Taylor series and its geometric tail to bracket exp(-argument)."""
    term = subtotal = Fraction(1)
    for degree in range(1, 33):
        term *= argument / degree
        subtotal += term
    tail = (term * argument / 33) / (1 - argument / 34)
    return 1 / (subtotal + tail), 1 / subtotal


def publication(source, execution, registration, numerical, registration_sha256):
    diffusion = source["model"]["diffusion"]
    reservoirs = source["model"]["reservoirs"]
    mean = sum(Fraction(value) for value in diffusion["initial_state"].values()) / 2
    time = Fraction(reservoirs["horizon"][1])
    scale = Fraction(registration["reservoir_sampling"]["scale"])
    transfer = registration["transfer"]
    gain = scale * Fraction(transfer["gain"])
    qoi = numerical["tensor_source"]["qoi"]["enclosure"]
    lower, upper = sorted(gain * Fraction(endpoint) for endpoint in qoi.values())
    forcing = {
        "kind": registration["reservoir_sampling"]["kind"],
        "registration_sha256": registration_sha256,
        "fem_packet_sha256": numerical["identities"]["packet_sha256"],
        "component": transfer["component"],
        "scale": wire(scale),
        "effective_gain": wire(gain),
        "continuum_qoi_enclosure": qoi,
        "shared_derivative_shift_enclosure": band(lower, upper),
    }
    names, rows = [], {}
    for history in source["candidates"]:
        name = history["history_id"]
        names.append(name)
        rows[name] = {}
        for component, rate, shift in (("slow", 1, mean / 2), ("fast", 2, -mean / 4)):
            decay_lower, decay_upper = decay_bounds(rate * time)
            base = Fraction(history[component + "_offset"]) + shift
            drive_lower, drive_upper = (lower, upper) if component == transfer["component"] else (0, 0)
            rows[name]["reservoir_" + component] = band(
                (base + drive_lower) * (1 - decay_upper) / rate,
                (base + drive_upper) * (1 - decay_lower) / rate,
            )
    forcing["sampling_model_sha256"] = raw_digest(canonical({"reservoirs": reservoirs, "registered_forcing": forcing}))
    return {
        "format": "scicert-e2e-registered-fem-forward-uq/1",
        "protocol_digest": execution["identity"]["digest"],
        "history_order": names,
        "diffusion": {
            "format": "scicert-e2e-exact-diffusion-target-projection/1",
            "source_protocol_identity": source["identity"]["digest"],
            "target": "diffusion_qoi",
            "unit": "normalized_temperature",
            "scope": "TWO_CELL_ODE_CLASSICAL_SOLUTIONS",
            "model_sha256": raw_digest(canonical(diffusion)),
            "basis": ["k*u_left", "k*u_right", "amplitude*t"],
            "mean_derivative_coefficients": ["0/1"] * 3,
            "initial_mean": wire(mean),
            "exact_mean_at_all_times": wire(mean),
        },
        "reservoirs": {
            "reservoir_model_sha256": raw_digest(canonical(reservoirs)),
            "terminal_time": wire(time),
            "terminal_enclosures": rows,
            "registered_reservoir_forcing": forcing,
        },
        "bound_semantics": "HISTORY_WISE_OUTER_ENCLOSURE_AT_SHARED_FEM_OUTPUT",
        "observations_used_in_projection": False,
    }


def check_endpoint_reference(report, protocol):
    """Independently bracket the closed-form terminal integral at each endpoint."""
    mean = Fraction(report["diffusion"]["exact_mean_at_all_times"])
    time = Fraction(report["reservoirs"]["terminal_time"])
    forcing = report["reservoirs"]["registered_reservoir_forcing"]
    qoi = forcing["continuum_qoi_enclosure"]
    gain = Fraction(forcing["effective_gain"])
    endpoints = (Fraction(qoi["lower"]), Fraction(qoi["upper"]))
    checked = 0
    for component, rate, coupling in (("slow", 1, mean / 2), ("fast", 2, -mean / 4)):
        # Terms after degree 64 decrease in magnitude on the registered horizon.
        argument = rate * time
        if not 0 <= argument <= Fraction(3, 2):
            raise ValueError("Forward reference horizon is outside the registered series range")
        term = partial = Fraction(1)
        for degree in range(1, 65):
            term *= -argument / degree
            partial += term
        decay_lower, decay_upper = partial - term * argument / 65, partial
        for history in protocol["candidates"]:
            name = history["history_id"]
            bounds = report["reservoirs"]["terminal_enclosures"][name]["reservoir_" + component]
            base = coupling + Fraction(history[component + "_offset"])
            for endpoint in endpoints:
                drive = base + (gain * endpoint if forcing["component"] == component else 0)
                lower = drive * (1 - decay_upper) / rate
                upper = drive * (1 - decay_lower) / rate
                if not Fraction(bounds["lower"]) <= lower <= upper <= Fraction(bounds["upper"]):
                    raise ValueError(f"Forward terminal bounds fail the independent integral for {name}/{component}")
                checked += 1
    return checked


def inputs_and_proof():
    archived, _ = trajectory_documents()
    registration = archived["registration.json"]
    source = decode(fixture().protocol)
    source["inputs"].append({
        "id": "upstream-fem-forcing", "role": "registered-upstream-fem-forcing", "origin": "controlled",
        "media_type": "application/json", "path": "data/upstream_fem_forcing.json",
        "bytes": len(registration), "sha256": raw_digest(registration),
    })
    source["identity"]["digest"] = protocol_identity(source)
    execution = deepcopy(source)
    harness, = (item for item in execution["inputs"] if item["id"] == "harness-source")
    template_bytes = TEMPLATE.read_bytes()
    harness.update(bytes=len(template_bytes), sha256=raw_digest(template_bytes))
    execution["identity"]["digest"] = protocol_identity(execution)
    report = publication(source, execution, decode(registration), decode(archived["numerical.json"]),
                         raw_digest(registration))
    changed_terminal = deepcopy(report)
    terminal = changed_terminal["reservoirs"]["terminal_enclosures"][report["history_order"][0]]["reservoir_slow"]
    terminal["upper"] = wire(Fraction(terminal["upper"]) + Fraction(1, 100))
    changed_request = decode(archived["request.json"])
    changed_request["energy_error_bound"] = "3/1"
    inputs = {
        "sourceProtocol": canonical(source),
        "executionProtocol": canonical(execution),
        "numerical": archived["numerical.json"],
        "request": archived["request.json"],
        "registration": registration,
        "forward": canonical(report),
        "changedTerminal": canonical(changed_terminal),
        "changedObservationUse": canonical({**report, "observations_used_in_projection": True}),
        "changedRequest": canonical(changed_request),
    }
    model = report["diffusion"]
    reservoir = report["reservoirs"]
    forcing = reservoir["registered_reservoir_forcing"]
    tokens = [model["model_sha256"], reservoir["reservoir_model_sha256"], forcing["registration_sha256"],
              forcing["fem_packet_sha256"], forcing["sampling_model_sha256"]]
    declarations = []
    for label, raw in inputs.items():
        text = raw.decode("ascii")
        chunks = (json.dumps(text[start:start + 4096]) + ".toUTF8.data.toList"
                  for start in range(0, len(text), 4096))
        declarations.append(f"def {label} : List UInt8 := List.flatten [\n  " + ",\n  ".join(chunks) + "]\n")
    proof = template_bytes.decode("utf-8").replace("@DOCS@", "".join(declarations))
    proof = proof.replace("@PINS@", ", ".join(json.dumps(token) for token in tokens))
    return inputs, report, proof


def replay(lake, destination, seconds):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Replay destination already exists")
    deadline = monotonic() + seconds
    inputs, report, proof = inputs_and_proof()
    reference_checks = check_endpoint_reference(report, decode(inputs["sourceProtocol"]))
    subprocess.run([lake, "build", "+" + MODULE], cwd=ROOT, check=True, timeout=deadline - monotonic())
    compiler = subprocess.check_output([lake, "env", "lean", "--githash"], cwd=ROOT, text=True,
                                       timeout=deadline - monotonic()).strip()
    dependencies = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True,
                                           timeout=deadline - monotonic()).strip()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-forward-", dir=destination.parent) as scratch:
        output = Path(scratch) / "replay"
        output.mkdir()
        evidence = compile_proof(lake, dependencies, output, "ArchivedForward", proof, ROOTS, deadline)
        originals = output / "inputs"
        originals.mkdir()
        for name, raw in inputs.items():
            (originals / f"{name}.json").write_bytes(raw)
        receipt = {
            "format": "geolean-local-registered-forward-publication/1",
            "scope": "Development publication from the archived registered FEM and controlled study protocols.",
            "lean_commit": compiler,
            "compiler_flags": FLAGS,
            "inputs": {name: raw_digest(raw) for name, raw in inputs.items()},
            "mean": report["diffusion"]["exact_mean_at_all_times"],
            "terminal_time": report["reservoirs"]["terminal_time"],
            "histories": report["history_order"],
            "independent_reference_endpoints": reference_checks,
            "proof": evidence,
            "scicert_candidate_binding_established": False,
            "independent_host_approval": False,
        }
        (output / "report.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        if destination.exists() or destination.is_symlink():
            raise RuntimeError("Replay destination appeared concurrently")
        output.rename(destination)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--destination", required=True, type=Path)
    parser.add_argument("--seconds", type=int, default=240)
    args = parser.parse_args()
    lake = str(Path(args.lake).resolve()) if "/" in args.lake else args.lake
    receipt = replay(lake, args.destination.absolute(), args.seconds)
    print(json.dumps({"mean": receipt["mean"], "terminal_time": receipt["terminal_time"],
                      "histories": receipt["histories"]}))


if __name__ == "__main__":
    main()
