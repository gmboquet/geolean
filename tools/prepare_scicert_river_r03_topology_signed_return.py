#!/usr/bin/env python3
"""Prepare and assemble detached River R03 topology replay signing material."""

from collections import Counter
from functools import partial
from pathlib import Path
from tempfile import TemporaryDirectory

from geolean.core import proof_environment
from geolean.core.codec import canonical
from geolean.core.errors import require
from geolean.core.lean_audit import audit
from tools import prepare_scicert_river_r03_signed_return as signing
from tools import prepare_scicert_river_r03_topology_publication as topology
from tools import replay_scicert_river_r03_topology_publication as runner
from tools.approved_publication_replay import _MAX_LOG, _MAX_PROOF, _approved_imports, _fields, _pin


REGISTRATION = "geolean-river-r03-topology-unsigned-registration/1"
COMMITMENT = "scicert-river-r03-geolean-topology-commitment/1"
OBSERVATION = "scicert-river-r03-geolean-topology-observation/1"
REVIEW = "scicert-river-r03-geolean-topology-review/1"
SELECTION = "scicert-river-r03-geolean-topology-return-selection/1"
_CODE = "RIVER_R03_TOPOLOGY_SIGNING"
_SUBJECTS = ("formal_request", "publication_selection")
_PROJECTION = ("ordered_geometry", "supporting", "binary_encodings", "comparison_status")
_OPEN_FLAGS = ("custody_reauthenticated", "field_qualification_established")
_WIRE = signing._Wire(REGISTRATION, COMMITMENT, OBSERVATION, REVIEW, SELECTION,
                      runner.REPORT_FORMAT, _OPEN_FLAGS, _CODE)
_REGISTERED = signing._REGISTERED
_OBSERVED = signing._OBSERVED
_registered = partial(signing._registered, _wire=_WIRE)
_raw = signing._raw
_document = signing._document


def prepare_commitment(request, request_sha256, *, runner_path, runner_sha256, geolean_revision,
                       approver, observer, reviewer, output):
    """Select the candidate-bound topology stage for the unsigned commitment."""
    request_raw, selected, paths = runner._select(Path(request).absolute(), request_sha256)
    require(not Path(output).resolve().is_relative_to(paths["publication"].parent), _CODE + "_OUTPUT")
    runner_raw = _raw(runner_path, runner_sha256, code=_CODE + "_RUNNER")
    preparation = runner._selected(selected, paths, "preparation", runner._META.bytes, _CODE + "_PREPARATION")
    with TemporaryDirectory(prefix="river-r03-topology-precommit-") as scratch:
        runner._restage(selected, paths, Path(scratch).resolve() / "prepared", preparation)
    for role, limit in (("proof_environment", runner.MAX_MANIFEST), ("import_inventory", runner.IMPORT_LIMITS.bytes)):
        _raw(paths[role], selected[role]["sha256"], limit, _CODE + "_" + role.upper())
    manifest = _document(_raw(paths["publication"], selected["publication"]["sha256"], code=_CODE + "_PUBLICATION"),
                         _CODE + "_PUBLICATION")
    registration = {
        "format": REGISTRATION, "request_sha256": request_sha256, "geolean_revision": geolean_revision,
        "publication_trust_sha256": manifest["roles"]["trust_original"], "runner_sha256": runner_sha256,
        "approver": approver, "observer": observer, "reviewer": reviewer,
    }
    commitment = {"format": COMMITMENT, **_registered(registration)}
    signing._write_packet(output, {
        "registration.json": canonical(registration), "commitment-payload.json": canonical(commitment),
        "selected-request.json": request_raw, "selected-runner.py": runner_raw,
    }, prefix=_CODE)
    return commitment


def _replay_binding(replay, request_pin):
    code = _CODE + "_REQUEST"
    request = _document(_raw(replay / "replay-request.json", request_pin, code=code), code)
    _fields(request, ("format", "task_id", "audit_declarations", *runner._REFS, *runner._PINS), code)
    require((request["format"], request["task_id"], request["audit_declarations"])
            == (runner.REQUEST_FORMAT, runner.HANDOFF, list(topology.DECLARATIONS)), code)
    refs = {role: _fields(request[role], ("path", "sha256"), code) for role in runner._REFS}
    paths = {role: proof_environment.safe_path(ref["path"]) for role, ref in refs.items()}
    require(len({str(path).casefold() for path in paths.values()}) == len(paths)
            and paths["publication"].name == topology.MANIFEST, code)
    binding = {**{role + "_sha256": ref["sha256"] for role, ref in refs.items()},
               **{pin: request[pin] for pin in runner._PINS}}
    pins = [request_pin, *binding.values()]
    require(all(map(_pin, pins)) and len(set(pins)) == len(pins), code)
    return request, binding


def _check_preparation(replay, binding, manifest):
    code = _CODE + "_PREPARATION"
    raw = _raw(replay / "preparation.json", binding["preparation_sha256"], code=code)
    prepared = _document(raw, code)
    geometry, supporting, files = (manifest[key] for key in ("ordered_geometry", "supporting", "files"))
    roles = manifest["roles"]
    staged = {pin: files[pin] for pin in geometry + supporting}
    encodings = prepared.get("binary_encodings")
    require(type(encodings) is dict and encodings.keys() <= staged.keys(), code)
    require(all(type(row) is dict and row.keys() == {"path", "sha256", "bytes"}
                and row["path"] == "hex/" + pin[7:] and _pin(row["sha256"])
                and type(row["bytes"]) is int and row["bytes"] == 2 * staged[pin]["bytes"]
                for pin, row in encodings.items()), code)
    native_design = prepared.get(topology.SURVEY_DESIGN)
    archives = frozenset()
    if native_design is not None:
        protocol = _document(_raw(replay / topology.SURVEY_PROTOCOL, roles["protocol"], code=code), code)

        def original(pin):
            return _raw(replay / staged[pin]["path"], pin, staged[pin]["bytes"], code)

        design, archives = topology._native_survey_scope(roles, original, protocol)
        require(_pin(design) and design == native_design and design in supporting, code)
    source = _raw(replay / topology.DRIVER, binding["proof_source_sha256"], code=code)
    require(source == topology._lean_source(manifest, encodings, native_design=native_design,
                                            opaque_archives=archives), code)
    expected = {
        "format": topology.PREPARATION, "status": "ORIGINALS_STAGED_FOR_KERNEL_REPLAY", "task_id": runner.HANDOFF,
        "publication_sha256": binding["publication_sha256"], "approval_sha256": binding["approval_sha256"],
        "candidate": manifest["candidate"], "trust_snapshot": manifest["trust_snapshot_sha256"],
        **{role: roles[role] for role in _SUBJECTS},
        "comparison_status": manifest["comparison_status"], "ordered_geometry": geometry, "supporting": supporting,
        "originals": files, "staged_originals": staged, "binary_encodings": encodings,
        "proof_source": {"path": topology.DRIVER, "sha256": binding["proof_source_sha256"], "bytes": len(source)},
        "audit_declarations": list(topology.DECLARATIONS), "kernel_checked": False,
        **{key: False for key in _OPEN_FLAGS},
        **({topology.SURVEY_DESIGN: native_design} if native_design is not None else {}),
    }
    require(raw == canonical(expected), code)
    runner._check_stage(replay, expected)
    return {key: expected[key] for key in (*_PROJECTION, topology.SURVEY_DESIGN) if key in expected}


def _check_replay(replay, report_pin, registered):
    """Return the exact verified original report for signing and transport."""
    replay = Path(replay).resolve(strict=True)
    code = _CODE + "_REPORT"
    request, binding = _replay_binding(replay, registered["request_sha256"])
    _, approval = topology._approval(replay / "approval.json", binding["approval_sha256"])
    manifest_raw = _raw(replay / topology.MANIFEST, binding["publication_sha256"], code=_CODE + "_PUBLICATION")
    manifest = topology._manifest(manifest_raw, approval)
    roles = manifest["roles"]
    require(roles["trust_original"] == registered["publication_trust_sha256"], _CODE + "_PUBLICATION")
    projection = _check_preparation(replay, binding, manifest)

    report_raw = _raw(replay / "report.json", report_pin, code=code)
    report = _document(report_raw, code)
    expected = {
        "format": runner.REPORT_FORMAT, "task_id": runner.HANDOFF, "status": "COMPLETED", "exit_code": 0,
        "request_sha256": registered["request_sha256"], **binding, "candidate": manifest["candidate"],
        "trust_snapshot": manifest["trust_snapshot_sha256"], "formal_request_candidate_bound": True,
        **{role + "_sha256": roles[role] for role in _SUBJECTS}, **projection,
        "audit_declarations": list(topology.DECLARATIONS), "kernel_checked": True,
        **{key: False for key in _OPEN_FLAGS},
    }
    _fields(report, (*expected, "proof_object_sha256", "axiom_log_sha256"), code)
    require(canonical({key: report[key] for key in expected}) == canonical(expected), code)
    _raw(replay / Path(topology.DRIVER).with_suffix(".olean"), report["proof_object_sha256"], _MAX_PROOF, code)
    log = _raw(replay / "axioms.log", report["axiom_log_sha256"], _MAX_LOG, code).decode("utf-8")
    require(Counter(signing._AX_DECLARATION.findall(log)) == Counter(topology.DECLARATIONS)
            and all(row["passed"] for row in audit(log, topology.DECLARATIONS).values()), _CODE + "_AUDIT")

    environment = proof_environment.load_manifest(replay / "proof-environment.json", binding["proof_environment_sha256"])
    require(environment["format"] == proof_environment.FORMAT
            and environment["inventory"][environment["compiler"]["relative_path"]]["sha256"]
            == binding["compiler_sha256"], _CODE + "_ENVIRONMENT")
    modules = _approved_imports(request, replay / "import-inventory.json", environment, runner.IMPORTS_FORMAT, _CODE)
    require("GeoLean.RiverFormation.R03.RouteOriginals" in modules, _CODE + "_IMPORTS")
    require(topology.SURVEY_DESIGN not in projection or topology.SURVEY_MODULE in modules, _CODE + "_IMPORTS")
    return report_raw


prepare_observation = partial(signing.prepare_observation, _wire=_WIRE, _replay_check=_check_replay)
prepare_review = partial(signing.prepare_review, _wire=_WIRE)
assemble_return = partial(signing.assemble_return, _wire=_WIRE)


def main(argv=None):
    operations = {"prepare-commitment": prepare_commitment, "prepare-observation": prepare_observation,
                  "prepare-review": prepare_review, "assemble-return": assemble_return}
    return signing.main(argv, _operations=operations, _description=__doc__)


if __name__ == "__main__":
    raise SystemExit(main())
