#!/usr/bin/env python3
"""Prepare the GeoLean two-cell proof from a selected SciCert solver/FEM publication."""

import argparse
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

from geolean.core import mixed_square_native
from geolean.core.budget import Budget, Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_bridge import LeanInstallation
from geolean.core.store import ContentStore


FORMAT = "scicert-e2e-solver-fem-original-publication/1"
SELECTION = "scicert-e2e-solver-fem-publication-selection/1"
LEGACY_CAPTURE_SELECTION = "scicert-e2e-solver-fem-capture-selection/1"
CAPTURE_SELECTION = "scicert-e2e-solver-fem-capture-selection/2"
CAPTURE = "scicert-w48-controlled-study-pre-native-capture/1"
CAPTURE_RESULT = "solver_fem_numerical_result"
_CAPTURE_RESULT_PATH = "report/numerical_result.json"
INVERSE_PUBLICATION = "scicert-e2e-inverse-original-inputs/1"
TASK = "E2E-SOLVER-FEM-PUBLISH-INPUTS"
REQUEST_TASK = "PROOF-REQUEST-E2E-SOLVER-FEM"
THEOREM = "SciCert.E2ETwoCellInput.originalContinuumQoIBound"
MARKER = "solver-fem-preparation.json"
_CODE = "SCICERT_SOLVER_FEM"
_INPUTS = ("source_protocol", "execution_protocol", "affine_source", "registration", "fem_request",
           "proof_request", "harness_source", "producer_source", "reference_source")
_REPORT_ROLES = {
    "fem_packet": "packet", "solver_witness": "solver_witness",
    "independent_reference": "independent_continuum_reference", "refinement_control": "refinement_control",
}
_ROLES = {*_INPUTS, "producer_selection", "numerical_result", "formal_preparation", *_REPORT_ROLES}
_CAPTURE_ORIGINALS = ("pre_native_capture", "captured_inverse_manifest")
_REQUEST_PROTOCOL = {
    "source_protocol": "source_registration", "registration": "forcing_registration", "affine_source": "affine_model",
}
_PROTOCOL_ROLES = {"harness_source": "harness-source", "affine_source": "affine-source",
                   "registration": "upstream-fem-forcing"}
_PREPARATION_ROLES = {"source_protocol": "source_protocol", "execution_protocol": "execution_protocol",
                      "affine_source": "affine_source", "registration": "registration",
                      "fem_request": "fem_request", "numerical": "numerical_result"}
_SHA256 = re.compile(r"sha256:[0-9a-f]{64}")
_COMMIT = re.compile(r"[0-9a-f]{40}")
_RATIONAL = re.compile(r"(?:0|-?[1-9][0-9]*)/[1-9][0-9]*")


def _pin(value):
    return type(value) is str and _SHA256.fullmatch(value) is not None


def _index(raw):
    return {"bytes": len(raw), "sha256": raw_digest(raw)}


def _object(value, code):
    require(type(value) is dict, code)
    return value


def _fields(value, keys, code):
    require(type(value) is dict and value.keys() == set(keys), code)
    return value


def _matches(reference, selected):
    return type(reference) is dict and all(reference.get(key) == value for key, value in selected.items())


def _protocol_identity(protocol, limits):
    return raw_digest(b"scicert-core/0.2\0" + canonical({
        "format": "scicert-e2e-geoscience-protocol-identity/0.1",
        "protocol": {key: value for key, value in protocol.items() if key != "identity"},
    }, limits))


def _inputs(protocol, code):
    inputs = protocol.get("inputs")
    require(type(inputs) is list and all(type(row) is dict and type(row.get("id")) is str for row in inputs), code)
    rows = {row["id"]: row for row in inputs}
    require(len(rows) == len(inputs) and set(_PROTOCOL_ROLES.values()) <= rows.keys(), code)
    return rows


def _check_protocols(manifest, request, files, limits):
    code = _CODE + "_PROTOCOL"
    roles = manifest["roles"]
    registered = _object(request.get("protocol"), code)
    for role, original in _REQUEST_PROTOCOL.items():
        require(_matches(registered.get(original), roles[role]), code, role)
    source = _object(decode(files["source_protocol"], limits), code)
    execution = _object(decode(files["execution_protocol"], limits), code)
    old_rows, new_rows = (_inputs(document, code) for document in (source, execution))
    selected_sources = _object(request.get("registered_sources"), code)
    for role, identifier in _PROTOCOL_ROLES.items():
        original_row = old_rows[identifier]
        registered_row = selected_sources.get(identifier)
        if role == "harness_source":
            # The request can cite the historical execution copy's harness.
            # The separate source protocol pin authenticates its frozen harness.
            historical = _object(registered_row, code)
            size = historical.get("bytes")
            digest = historical.get("sha256")
            require(type(size) is int and size > 0 and _pin(digest), code, identifier)
            original_row = {**original_row, "bytes": size, "sha256": digest}
        require(original_row == registered_row, code, identifier)
        require(_matches(new_rows[identifier], roles[role]), code, role)
    identity = {"digest": _protocol_identity(source, limits), "algorithm": "scicert-canonical-json-sha256-domain"}
    require(source.get("identity") == identity, code)
    projected = deepcopy(source)
    _inputs(projected, code)["harness-source"].update(roles["harness_source"])
    projected["identity"]["digest"] = _protocol_identity(projected, limits)
    require(projected == execution and execution["identity"]["digest"] == manifest["execution_protocol_identity"], code)
    return source.get("case_id")


def _ratio(value):
    code = _CODE + "_BOUND"
    require(type(value) is str and len(value) <= 256 and _RATIONAL.fullmatch(value), code)
    fraction = Fraction(value)
    require(f"{fraction.numerator}/{fraction.denominator}" == value, code)
    return fraction


def _check_report(manifest, request, files, case_id, limits):
    code = _CODE + "_REPORT"
    roles = manifest["roles"]
    report = _object(decode(files["numerical_result"], limits), code)
    independent_request = _object(decode(files["fem_request"], limits), code)
    case = _object(request.get("case"), code)
    require(type(case_id) is str and case_id == case.get("case_id") == report.get("case_id")
            and report.get("format") == "scicert-e2e-two-cell-numerics-result/0.1"
            and independent_request.get("format") == "scicert-equilibrated-flux-request/0.1"
            and report.get("request") == independent_request, code)
    for role, field in _REPORT_ROLES.items():
        require(type(report.get(field)) is dict and files[role] == canonical(report[field], limits), code, role)
    identities = _object(report.get("identities"), code)
    require(identities.get("packet_sha256") == roles["fem_packet"]["sha256"]
            and identities.get("solver_witness_sha256") == roles["solver_witness"]["sha256"]
            and identities.get("request_sha256") == raw_digest(canonical(independent_request, limits))
            and identities.get("source_input_sha256") == roles["registration"]["sha256"]
            and identities.get("affine_source_sha256") == roles["affine_source"]["sha256"], code)
    adapter = _object(report.get("adapter"), code)
    registration = _object(decode(files["registration"], limits), code)
    require(adapter.get("cell_loads") == registration.get("cell_loads") == case.get("loads")
            and adapter.get("registration_sha256") == roles["registration"]["sha256"]
            and registration.get("affine_source_sha256") == roles["affine_source"]["sha256"], code)
    prepared_raw = files["formal_preparation"]
    prepared = _object(decode(prepared_raw, limits), code)
    prepared_roles = {role: roles[original] for role, original in _PREPARATION_ROLES.items()}
    prepared_selection = canonical({
        "format": "scicert-e2e-solver-fem-original-selection/1", "roles": prepared_roles,
    }, limits)
    require(prepared_raw == canonical(prepared, limits)
            and prepared.get("format") == "scicert-e2e-solver-fem-proof-input/1"
            and prepared.get("case_id") == case_id and prepared.get("roles") == prepared_roles
            and prepared.get("selection_sha256") == raw_digest(prepared_selection)
            and prepared.get("execution_protocol_identity") == manifest["execution_protocol_identity"]
            and prepared.get("formal_intake") == manifest["formal_intake"]
            and prepared.get("required_theorem") == THEOREM and prepared.get("native_replay_established") is False,
            code)
    reference = _fields(prepared.get("reference_control"), ("continuum", "refinement"), code)
    require(reference["continuum"] == report["independent_continuum_reference"]
            and reference["refinement"] == report["refinement_control"], code)
    fem = _object(prepared.get("resolved_fem"), code)
    require(fem.get("format") == "scicert-resolved-two-cell-fem-proof-input/1"
            and fem.get("report_sha256") == roles["numerical_result"]["sha256"]
            and fem.get("request_sha256") == roles["fem_request"]["sha256"], code)
    numerical = _object(fem.get("numerical"), code)
    bounds = _fields(numerical.get("candidate_quantity_enclosure"), ("lower", "upper"), code)
    require(bounds == case.get("expected_continuum_quantity")
            and numerical.get("exact_discrete_output") == case.get("expected_discrete_quantity")
            and numerical.get("energy_residual_squared") == case.get("expected_energy_residual_squared")
            and numerical.get("coordinate_radius") == _object(report.get("solver"), code).get("algebraic_radius"), code)
    return {
        "coordinate_radius": _ratio(numerical.get("coordinate_radius")),
        "discrete_output": _ratio(numerical["exact_discrete_output"]),
        "lower": _ratio(bounds["lower"]),
        "upper": _ratio(bounds["upper"]),
    }


def _check_capture(roles, selection, files, limits):
    code = _CODE + "_CAPTURE"
    capture = _object(decode(files["pre_native_capture"], limits), code)
    inverse = _object(decode(files["captured_inverse_manifest"], limits), code)
    source_commit = selection["source_commit"]
    require(capture.get("format") == CAPTURE and capture.get("status") == "ORIGINALS_CAPTURED"
            and capture.get("source_commit") == source_commit
            and capture.get("source_protocol_sha256") == roles["source_protocol"]["sha256"]
            and capture.get("native_replay_established") is capture.get("demonstration_established") is False
            and capture.get("qualification_status") == "NOT_QUALIFIED", code)
    current = selection["format"] == CAPTURE_SELECTION
    numerical = None
    if current or CAPTURE_RESULT in capture:
        numerical = _fields(capture.get(CAPTURE_RESULT), ("path", "sha256", "bytes"), code)
        require(type(numerical["bytes"]) is int
                and numerical == {"path": _CAPTURE_RESULT_PATH, **roles["numerical_result"]}, code, CAPTURE_RESULT)
    ref = _fields(capture.get("inverse_inputs"), ("path", "sha256", "bytes"), code)
    require(ref == {"path": "inverse-inputs/original-inputs.json", **roles["captured_inverse_manifest"]}, code)
    require(inverse.get("format") == INVERSE_PUBLICATION and inverse.get("status") == "ORIGINALS_PUBLISHED"
            and inverse.get("source_commit") == source_commit
            and inverse.get("proof_request_task") == "PROOF-REQUEST-E2E-INVERSE-UQ"
            and inverse.get("entrypoint_sha256") == roles["harness_source"]["sha256"]
            and inverse.get("qualification_status") == "NOT_QUALIFIED"
            and inverse.get("native_replay_established") is False, code)
    originals = _object(inverse.get("originals"), code)
    for role, name in (("execution_protocol", "protocol"), ("fem_request", "request")):
        require(_matches(originals.get(name), roles[role]), code, role)
    return numerical if current else None


def prepare_publication(raw, *, expected_publication, expected_request, expected_candidate,
                        expected_selection, original, budget=None, require_current_capture=False):
    """Stage pinned originals without running Lean. Historical captures support preparation only."""
    budget = budget or Budget()
    limits = budget.limits
    code = _CODE + "_SELECTION"
    require(all(map(_pin, (expected_publication, expected_request, expected_candidate, expected_selection)))
            and type(raw) is bytes and raw_digest(raw) == expected_publication, code)
    manifest = _fields(decode(raw, limits), ("format", "status", "task_id", "candidate_sha256",
                       "selection_sha256", "command", "execution_protocol_identity", "formal_intake", "required_theorem",
                       "roles", "native_replay_established", "scientific_qualification_established"), code)
    require(raw == canonical(manifest, limits) and manifest["format"] == FORMAT
            and manifest["status"] == "ORIGINALS_PUBLISHED" and manifest["task_id"] == TASK
            and manifest["command"] == "python -I -m scicert.evidence.e2e_fem_publication"
            and manifest["candidate_sha256"] == expected_candidate
            and manifest["selection_sha256"] == expected_selection
            and manifest["formal_intake"] == "GEOLEAN-IN-E2E-SOLVER-FEM"
            and manifest["required_theorem"] == THEOREM and _pin(manifest["execution_protocol_identity"])
            and manifest["native_replay_established"] is manifest["scientific_qualification_established"] is False,
            code)
    roles = _object(manifest["roles"], code)
    captured = roles.keys() == _ROLES.union(_CAPTURE_ORIGINALS)
    require(captured or roles.keys() == _ROLES, code)
    for role, ref in roles.items():
        _fields(ref, ("bytes", "sha256"), code)
        require(_pin(ref["sha256"]) and type(ref["bytes"]) is int and 0 < ref["bytes"] <= limits.bytes, code, role)
    require(sum(ref["bytes"] for ref in roles.values()) + len(raw) <= limits.bytes, code)
    require(roles["proof_request"]["sha256"] == expected_request
            and roles["producer_selection"]["sha256"] == expected_selection, code)
    files = {}

    def reopen(role):
        ref = roles[role]
        value = original(ref["sha256"], ref["bytes"])
        require(type(value) is bytes and _index(value) == ref, _CODE + "_ORIGINAL", role)
        files[role] = value

    reopen("producer_selection")
    keys = ("format", "candidate_sha256", "roles")
    selection = _fields(decode(files["producer_selection"], limits),
                        (*keys, "capture_sha256", "source_commit") if captured else keys, code)
    selected_roles = (*_INPUTS, *_CAPTURE_ORIGINALS, "numerical_result") if captured else _INPUTS
    formats = (CAPTURE_SELECTION, LEGACY_CAPTURE_SELECTION) if captured else (SELECTION,)
    require(selection["format"] in formats and selection["candidate_sha256"] == expected_candidate
            and selection["roles"] == {role: roles[role] for role in selected_roles}, code)
    require(not (require_current_capture and selection["format"] == LEGACY_CAPTURE_SELECTION),
            _CODE + "_CAPTURE_AUTHORITY")
    reopen("proof_request")
    request = _object(decode(files["proof_request"], limits), _CODE + "_REQUEST")
    require(request.get("format") == "scicert-formal-proof-request/1" and request.get("task_id") == REQUEST_TASK
            and request.get("requested_handoff") == "GL-E2E-SOLVER-FEM-HANDOFF"
            and request.get("original_publication_task") == TASK and request.get("expected_theorem") == THEOREM,
            _CODE + "_REQUEST")
    numerical_capture = None
    if captured:
        require(type(selection["source_commit"]) is str and _COMMIT.fullmatch(selection["source_commit"])
                and selection["capture_sha256"] == roles["pre_native_capture"]["sha256"], _CODE + "_CAPTURE")
        for role in _CAPTURE_ORIGINALS:
            reopen(role)
        numerical_capture = _check_capture(roles, selection, files, limits)
    for role in _INPUTS:
        if role not in files:
            reopen(role)
    case_id = _check_protocols(manifest, request, files, limits)
    for role in sorted(roles.keys() - files.keys()):
        reopen(role)
    bounds = _check_report(manifest, request, files, case_id, limits)
    lean = mixed_square_native.render_source(files["numerical_result"], files["fem_request"],
                                             **bounds, budget=budget).encode()
    result = {
        "format": "geolean-scicert-solver-fem-preparation/1",
        "status": "PREPARED_ORIGINAL_INPUT_REPLAY",
        "candidate_sha256": expected_candidate,
        "publication": _index(raw),
        "producer_selection_sha256": expected_selection,
        "proof_request_sha256": expected_request,
        "execution_protocol_identity": manifest["execution_protocol_identity"],
        "roles": roles,
        "case_id": case_id,
        "requested_scicert_theorem": THEOREM,
        "geolean_support": "GeoLean.FEM.MixedSquareReplay.resolved_original_enclosures",
        "geolean_declarations": ["MixedSquareInput.resolved", "MixedSquareInput.certified"],
        "generated_source": _index(lean),
        "bounds": {name: f"{value.numerator}/{value.denominator}" for name, value in bounds.items()},
        "upstream_receipts": request.get("upstream_receipts"),
        "kernel_checked": False,
        "scientific_qualification_established": False,
    }
    if captured:
        result["capture_selection_format"] = selection["format"]
        result["capture_source_commit"] = selection["source_commit"]
    if numerical_capture is not None:
        result[CAPTURE_RESULT] = numerical_capture
    return result, lean, {expected_publication: raw, **{roles[role]["sha256"]: value for role, value in files.items()}}


def _read_file(path, maximum):
    require(path.is_file() and not path.is_symlink() and path.resolve(strict=True) == path, _CODE + "_PATH")
    with path.open("rb") as stream:
        value = stream.read(maximum + 1)
    require(0 < len(value) <= maximum, _CODE + "_LENGTH")
    return value


def _replay_prepared(result, lean, originals, installation, proof_source, *, budget):
    """Run the owned proof on the same selected report, request and bounds."""
    code = _CODE + "_REPLAY"
    report_pin = result["roles"]["numerical_result"]["sha256"]
    request_pin = result["roles"]["fem_request"]["sha256"]
    bounds = {name: Fraction(value) for name, value in result["bounds"].items()}
    replay = mixed_square_native.replay(originals[report_pin], originals[request_pin], installation,
                                         proof_source, budget=budget, **bounds)
    require(type(replay) is dict and replay.get("format") == "geolean-mixed-square-fem-replay/1"
            and replay.get("report_sha256") == report_pin and replay.get("request_sha256") == request_pin
            and replay.get("coordinate_radius") == str(bounds["coordinate_radius"])
            and replay.get("exact_discrete_output") == str(bounds["discrete_output"])
            and replay.get("continuum_qoi") == {name: str(bounds[name]) for name in ("lower", "upper")}
            and replay.get("theorem") == "MixedSquareInput.certified", code)
    evidence = _object(replay.get("kernel_evidence"), code)
    audits = _fields(evidence.get("input_audits"), mixed_square_native._INPUT_AUDITS, code)
    environment = _object(evidence.get("proof_environment"), code)
    require(all(evidence.get(flag) is True for flag in ("accepted", "kernel_checked", "per_input_kernel_proof"))
            and all(type(audit) is dict and audit.get("printed") is audit.get("passed") is True
                    for audit in audits.values())
            and environment.get("manifest_sha256") == installation.proof_environment.identity
            and evidence.get("proof_source_sha256") == result["generated_source"]["sha256"], code)
    require(_read_file(proof_source, budget.limits.bytes) == lean
            and raw_digest(_read_file(proof_source.with_suffix(".olean"), budget.limits.bytes))
            == evidence.get("proof_object_sha256"), code)
    return replay


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", type=Path, required=True)
    for name in ("publication", "request", "candidate", "selection"):
        parser.add_argument(f"--{name}-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--proof-bundle", type=Path, help="Replay with the selected restored GeoLean environment")
    parser.add_argument("--proof-environment-sha256", help="Independent digest of the bundle's original manifest")
    parser.add_argument("--seconds", type=int, help="Budget for preparation and any requested replay")
    args = parser.parse_args(argv)
    try:
        require((args.proof_bundle is None and args.proof_environment_sha256 is None)
                or (args.proof_bundle is not None and _pin(args.proof_environment_sha256)), _CODE + "_ENVIRONMENT")
        seconds = args.seconds if args.seconds is not None else (60 if args.proof_bundle is None else 1200)
        budget = Budget(Limits(seconds=seconds))
        manifest = args.publication.absolute()
        attachment = manifest.parent / "store/attachment"
        require(attachment.is_dir() and attachment.resolve(strict=True) == attachment, _CODE + "_STORE")

        def original(pin, size):
            return _read_file(attachment / pin[7:9] / pin[9:], size)

        result, lean, originals = prepare_publication(
            _read_file(manifest, budget.limits.bytes), expected_publication=args.publication_sha256,
            expected_request=args.request_sha256, expected_candidate=args.candidate_sha256,
            expected_selection=args.selection_sha256, original=original, budget=budget,
            require_current_capture=args.proof_bundle is not None,
        )
        output = args.output.absolute()
        require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
        output.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".geolean-solver-fem-", dir=output.parent) as scratch:
            staged = Path(scratch).resolve(strict=True) / "prepared"
            store = ContentStore(staged / "store")
            for value in originals.values():
                store.put_attachment(value)
            proof_path = staged / "SolverFEMInput.lean"
            if args.proof_bundle is None:
                proof_path.write_bytes(lean)
            else:
                bundle = args.proof_bundle.resolve(strict=True)
                environment_manifest = bundle / "manifest.json"
                installation = LeanInstallation(
                    bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
                    environment_root=bundle / "data", environment_manifest=environment_manifest,
                    expected_environment=args.proof_environment_sha256, artifact_directory=store.root,
                    timeout=seconds, measure_compiler=True,
                )
                replay = _replay_prepared(result, lean, originals, installation, proof_path, budget=budget)
                evidence = replay["kernel_evidence"]
                attachments = {
                    "proof_environment": _read_file(environment_manifest, budget.limits.bytes),
                    "compiler": _read_file(installation.compiler, budget.limits.bytes),
                    "axiom_log": evidence["input_diagnostics"].encode("utf-8"),
                    "compiler_executions": json.dumps(installation.compiler_measurements, sort_keys=True,
                                                      separators=(",", ":"), allow_nan=False).encode("ascii"),
                    "kernel_receipt": (json.dumps(replay, indent=2, sort_keys=True, allow_nan=False) + "\n").encode(),
                }
                require(raw_digest(attachments["proof_environment"]) == args.proof_environment_sha256
                        and raw_digest(attachments["compiler"]) == evidence["input_command"]["compiler_sha256"],
                        _CODE + "_ENVIRONMENT")
                for value in attachments.values():
                    store.put_attachment(value)
                result.update(status="CHECKED_ORIGINAL_INPUT_REPLAY", kernel_checked=True, native_replay={
                    **{role: _index(raw) for role, raw in attachments.items()},
                    "proof_source_sha256": evidence["proof_source_sha256"],
                    "proof_object_sha256": evidence["proof_object_sha256"],
                    "owned_library_sha256": evidence["owned_library"]["manifest_sha256"],
                    "named_axiom_audits": evidence["input_audits"],
                })
            (staged / MARKER).write_bytes(canonical(result, budget.limits))
            budget.tick()
            require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
            staged.rename(output)
        print(result["generated_source"]["sha256"])
        return 0
    except (VerificationError, OSError) as error:
        print(error, file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
