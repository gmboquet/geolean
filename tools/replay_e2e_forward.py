#!/usr/bin/env python3
"""Replay a registered forward publication from archived or selected original inputs."""

import argparse
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
if not __package__:
    sys.path.insert(0, str(ROOT))

from tools.replay_e2e_observations import fixture
from tools.replay_e2e_registered_posterior import FLAGS, compile_proof, trajectory_documents
from geolean.core import e2e_forward_native
from geolean.core.budget import Budget, Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_bridge import LeanInstallation

MODULE = "GeoLean.Dynamics.E2EForwardPublication"
TEMPLATE = ROOT / "tests/lean/support/RegisteredForwardPublication.lean.in"
ROOTS = tuple("ArchivedForward." + declaration for declaration in (
    "checked", "certified", "wrongTerminalRefused", "observationUseRefused",
    "wrongFEMRequestRefused",
    "registeredSpatialLoad", "changedMeshRefused",
    "registeredSpatialOutput", "changedOutputWeightRefused",
    "originalMeshContext", "changedBoundaryDimensionRefused",
    "originalReferenceOutput", "reversedReferenceCellRefused",
    "originalReferenceCovectorOutput",
))
FORWARD_INVENTORY_FORMAT = "scicert-e2e-forward-original-publication/1"
_DOCUMENTS = e2e_forward_native.DOCUMENTS
_ALIGNED_FORCING = "scicert-e2e-upstream-fem-forcing/2"
_FORWARD_REPORT = "scicert-e2e-registered-fem-forward-uq/1"
_NUMERICAL_REPORT = "scicert-e2e-two-cell-numerics-result/0.1"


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
    changed_mesh = decode(archived["request.json"])
    changed_mesh["mesh"]["vertices"][3][0] = "2/1"
    changed_output_weight = decode(archived["request.json"])
    changed_output_weight["qoi"]["weights"][1][1] = "3/4"
    changed_boundary_dimension = decode(archived["request.json"])
    changed_boundary_dimension["mesh"]["boundaries"][0]["unit"][0] = 1
    reversed_reference_cell = decode(archived["request.json"])
    reversed_reference_cell["mesh"]["elements"][1] = [1, 2, 3]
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
        "changedMesh": canonical(changed_mesh),
        "changedOutputWeight": canonical(changed_output_weight),
        "changedBoundaryDimension": canonical(changed_boundary_dimension),
        "reversedReferenceCell": canonical(reversed_reference_cell),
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


def _read_selected(path, maximum, expected, label):
    require(path.is_file(), "FORWARD_ORIGINAL_FILE", label)
    with path.open("rb") as stream:
        raw = stream.read(maximum + 1)
    require(0 < len(raw) <= maximum and raw_digest(raw) == expected, "FORWARD_ORIGINAL_DIGEST", label)
    return raw


def _selected_json(path, expected, budget, label):
    raw = _read_selected(path, min(256 * 1024, budget.limits.bytes), expected, label)
    document = decode(raw, budget.limits)
    require(type(document) is dict, "FORWARD_ORIGINAL_SHAPE", label)
    return document


def read_candidate(inventory_path, expected_inventory, request_path, expected_request, map_path, *, budget):
    """Check the original request and published inventory before loading their files."""
    request = _selected_json(request_path, expected_request, budget, "proof request")
    require(request.get("format") == "scicert-formal-proof-request/1"
            and request.get("task_id") == "PROOF-REQUEST-E2E-FORWARD-UQ"
            and request.get("target") == "registered_continuum_fem_qoi"
            and request.get("model") == "Registered mixed two-cell FEM, exact diffusion mean and forced two-reservoir evolution"
            and request.get("expected_theorem") == MODULE + ".replayBytes_sound"
            and request.get("source_roles") == list(_DOCUMENTS)
            and request.get("requested_fem_bounds") == list(e2e_forward_native.BOUNDS)
            and request.get("required_host_pins") == list(e2e_forward_native.CUSTODY)
            and request.get("original_publication_task") == "E2E-FORWARD-UQ-PUBLISH-INPUTS"
            and request.get("requested_handoff") == "GL-E2E-FORWARD-UQ-HANDOFF"
            and request.get("wire_versions") == {
                "forward_report": _FORWARD_REPORT, "forcing_registration": _ALIGNED_FORCING,
                "numerical_report": _NUMERICAL_REPORT,
            }, "FORWARD_PROOF_REQUEST")
    map_entry = request.get("source_map")
    require(type(map_entry) is dict, "FORWARD_SOURCE_MAP")
    map_pin = map_entry.get("sha256")
    role_map = _selected_json(map_path, map_pin, budget, "source map")
    roles = role_map.get("source_roles")
    require(role_map.get("format") == "scicert-implementation-task-handoff/1"
            and role_map.get("task_id") == "E2E-FORWARD-UQ-MAP"
            and role_map.get("target") == request["target"]
            and role_map.get("history_order") == request.get("history_order")
            and role_map.get("report_format") == _FORWARD_REPORT
            and role_map.get("geoLean_theorem") == request["expected_theorem"]
            and type(roles) is dict and roles.keys() == set(_DOCUMENTS), "FORWARD_SOURCE_MAP")
    inventory = _selected_json(inventory_path, expected_inventory, budget, "forward inventory")
    commit = inventory.get("source_commit")
    files = inventory.get("files")
    require(inventory.get("format") == FORWARD_INVENTORY_FORMAT
            and inventory.get("proof_request_sha256") == expected_request
            and inventory.get("producer_source_map_sha256") == map_pin
            and type(commit) is str and re.fullmatch(r"[0-9a-f]{40}", commit)
            and type(files) is dict and files.keys() == set(_DOCUMENTS), "FORWARD_INVENTORY")
    root = inventory_path.parent.resolve()
    remaining = min(budget.limits.bytes, 2 * 1024 * 1024)

    def artifact(entry, expected_path, original, role):
        nonlocal remaining
        require(type(entry) is dict and entry.keys() == {"path", "sha256", "bytes"}, "FORWARD_FILE_ROLE", role)
        name, size = entry["path"], entry["bytes"]
        require(type(name) is str and name == expected_path and len(name) <= 512 and all(
            part not in (".", "..") and re.fullmatch(r"[A-Za-z0-9_.-]+", part) for part in name.split("/")
        ), "FORWARD_FILE_PATH", role)
        require(type(size) is int and 0 < size <= remaining, "FORWARD_FILE_LENGTH", role)
        if original is not None:
            require(type(original) is dict and original.get("bytes") == size
                    and original.get("sha256") == entry["sha256"], "FORWARD_ORIGINAL_PIN", role)
        resolved = (root / name).resolve()
        require(resolved.is_relative_to(root), "FORWARD_FILE_PATH", role)
        raw = _read_selected(resolved, size, entry["sha256"], role)
        require(len(raw) == size, "FORWARD_FILE_LENGTH", role)
        remaining -= size
        budget.tick()
        return raw

    documents = {}
    for role in _DOCUMENTS:
        declared = roles[role]
        require(type(declared) is dict, "FORWARD_SOURCE_MAP", role)
        documents[role] = artifact(files[role], declared.get("publication_path"), declared.get("available_original"), role)
    producer_only = role_map.get("producer_only_inputs")
    require(type(producer_only) is dict and producer_only.keys() == {"affine_source", "dyadic_alignment"},
            "FORWARD_SOURCE_MAP", "producer inputs")
    affine_pin = producer_only["affine_source"]
    affine = artifact(inventory.get("affine_source"), "inputs/affine-source.json", affine_pin, "affine_source")
    require(inventory.get("affine_source_sha256") == raw_digest(affine), "FORWARD_ORIGINAL_PIN", "affine_source")
    alignment = producer_only["dyadic_alignment"]
    require(type(alignment) is dict, "FORWARD_SOURCE_MAP", "dyadic_alignment")
    for role in ("source", "execution"):
        protocol = decode(documents[role], budget.limits)
        require(type(protocol) is dict and type(protocol.get("inputs")) is list
                and all(type(entry) is dict for entry in protocol["inputs"]), "FORWARD_PROTOCOL", role)
        registered = [entry for entry in protocol["inputs"] if entry.get("id") == "shared-bp-age-alignment"]
        require(len(registered) == 1 and registered[0].get("sha256") == alignment.get("sha256")
                and registered[0].get("bytes") == alignment.get("bytes"), "FORWARD_ALIGNMENT_PIN", role)
    for role, format_id in (("numerical", _NUMERICAL_REPORT), ("registration", _ALIGNED_FORCING)):
        decoded = decode(documents[role], budget.limits)
        require(type(decoded) is dict and decoded.get("format") == format_id, "FORWARD_ORIGINAL_VERSION", role)
    publication = decode(documents["publication"], budget.limits)
    require(type(publication) is dict and publication.get("format") == _FORWARD_REPORT,
            "FORWARD_ORIGINAL_VERSION", "publication")
    require(publication.get("history_order") == request["history_order"], "FORWARD_HISTORY_ORDER")
    return documents, inventory


def replay_candidate(args, seconds):
    destination = args.destination.absolute()
    require(not destination.exists() and not destination.is_symlink(), "FORWARD_OUTPUT_EXISTS")
    budget = Budget(Limits(seconds=seconds))
    documents, inventory = read_candidate(
        args.inventory, args.inventory_sha256, args.proof_request, args.request_sha256, args.source_map, budget=budget,
    )
    bundle = args.bundle.resolve()
    installation = LeanInstallation(
        bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
        environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
        expected_environment=args.expected, timeout=seconds, measure_compiler=True,
    )
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-forward-candidate-", dir=destination.parent) as scratch:
        output = Path(scratch) / "replay"
        receipt = e2e_forward_native.replay(
            documents, inventory.get("custody"), inventory.get("requested_fem_bounds"),
            installation, output / "Proof.lean", budget=budget,
        )
        receipt["selection"] = {
            "source_commit": inventory["source_commit"],
            "inventory_sha256": args.inventory_sha256,
            "proof_request_sha256": args.request_sha256,
            "producer_source_map_sha256": inventory["producer_source_map_sha256"],
        }
        (output / "report.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        require(not destination.exists() and not destination.is_symlink(), "FORWARD_OUTPUT_EXISTS")
        output.rename(destination)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", help="Lake executable for the archived development proof")
    parser.add_argument("--inventory", type=Path, help="Original forward-original-inputs.json")
    parser.add_argument("--inventory-sha256", help="Independently selected inventory digest")
    parser.add_argument("--proof-request", type=Path, help="Original forward proof request")
    parser.add_argument("--request-sha256", help="Independently selected request digest")
    parser.add_argument("--source-map", type=Path, help="Original role map selected by the request")
    parser.add_argument("--bundle", type=Path, help="Approved proof environment bundle")
    parser.add_argument("--expected", help="Independently selected environment digest")
    parser.add_argument("--destination", required=True, type=Path)
    parser.add_argument("--seconds", type=int)
    args = parser.parse_args()
    seconds = args.seconds if args.seconds is not None else (540 if args.inventory else 240)
    if seconds <= 0:
        parser.error("--seconds must be positive")
    candidate = (args.inventory_sha256, args.proof_request, args.request_sha256, args.source_map,
                 args.bundle, args.expected)
    if args.inventory:
        if args.lake or not all(candidate):
            parser.error("Candidate replay requires the inventory and request digests, proof request, source map and proof environment")
        try:
            receipt = replay_candidate(args, seconds)
        except VerificationError as error:
            parser.exit(1, f"{error}\n")
        print(json.dumps({"accepted": receipt["theorem"], "inventory_sha256": args.inventory_sha256}))
        return
    if any(candidate):
        parser.error("Candidate replay options require --inventory")
    lake = args.lake or "lake"
    lake = str(Path(lake).resolve()) if "/" in lake else lake
    receipt = replay(lake, args.destination.absolute(), seconds)
    print(json.dumps({"mean": receipt["mean"], "terminal_time": receipt["terminal_time"],
                      "histories": receipt["histories"]}))


if __name__ == "__main__":
    main()
