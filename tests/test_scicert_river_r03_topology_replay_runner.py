"""Check measured topology replay and refusal of changed selected originals."""

import json
import os
from pathlib import Path

import pytest

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from test_scicert_oil_replay_runner import _modules
from test_scicert_river_r03_topology_publication import controlled_topology
from tools import prepare_scicert_river_r03_topology_publication as topology
from tools import replay_scicert_river_r03_topology_publication as runner


def _ref(path, root):
    return {"path": path.relative_to(root).as_posix(), "sha256": raw_digest(path.read_bytes())}


def _request(root, bundle=None, *, change=None):
    publication, approval, approval_pin, manifest, survey = controlled_topology(root, change=change)
    stage = root / "prepared"
    prepared = topology.stage_publication(publication, approval, approval_pin, stage)
    env_file, imports_file = root / "environment.json", root / "imports.json"
    environment = root / "empty-env" if bundle is None else bundle / "data"
    if bundle is None:
        environment.mkdir()
        env_file.write_bytes(b"unused environment")
        imports_file.write_bytes(b"unused imports")
        compiler = raw_digest(b"unused selected compiler")
    else:
        original = (bundle / "manifest.json").read_bytes()
        env_file.write_bytes(original)
        selected = json.loads(original)
        inventory = selected["inventory"]
        compiler = inventory[selected["compiler"]["relative_path"]]["sha256"]
        imports_file.write_bytes(canonical({
            "format": runner.IMPORTS_FORMAT, "compiler_sha256": compiler, "proof_environment_sha256": raw_digest(original),
            "modules": _modules((stage / topology.DRIVER).read_bytes(), environment, inventory),
        }, runner.IMPORT_LIMITS))
    request = {
        "format": runner.REQUEST_FORMAT, "task_id": topology.HANDOFF, "audit_declarations": list(topology.DECLARATIONS),
        "publication": _ref(publication, root), "approval": _ref(approval, root),
        "preparation": _ref(stage / "preparation.json", root), "proof_environment": _ref(env_file, root),
        "import_inventory": _ref(imports_file, root), "proof_source_sha256": prepared["proof_source"]["sha256"],
        "compiler_sha256": compiler,
    }
    return request, manifest, survey, environment


def _write_request(root, request):
    path = root / "request.json"
    raw = canonical(request)
    path.write_bytes(raw)
    return path, raw_digest(raw)


@pytest.mark.parametrize(("change", "diagnostic"), (
    ("request", "TOPOLOGY_REPLAY_REQUEST"), ("foreign-source", "TOPOLOGY_REPLAY_PREPARATION"),
    ("foreign-sidecar-pin", "TOPOLOGY_REPLAY_PREPARATION"),
    ("changed-input", "TOPOLOGY_PUBLICATION_FILES"), ("changed-sidecar", "TOPOLOGY_REPLAY_BINARY_CHANGED"),
))
def test_topology_replay_refuses_changed_material_before_compiler(tmp_path, monkeypatch, change, diagnostic):
    request, manifest, survey, environment = _request(tmp_path)
    if change == "foreign-source":
        request["proof_source_sha256"] = raw_digest(b"foreign selected proof source")
    if change == "foreign-sidecar-pin":
        path = tmp_path / request["preparation"]["path"]
        prepared = decode(path.read_bytes())
        prepared["binary_encodings"][survey]["sha256"] = raw_digest(b"foreign hex sidecar")
        path.write_bytes(canonical(prepared))
        request["preparation"] = _ref(path, tmp_path)
    if change == "changed-input":
        root = (tmp_path / request["publication"]["path"]).parent
        path = root / manifest["files"][survey]["path"]
        path.write_bytes(path.read_bytes()[::-1])
    if change == "changed-sidecar":
        stage_publication = topology.stage_publication

        def stage_changed(publication, approval, pin, output):
            result = stage_publication(publication, approval, pin, output)
            path = output / result["binary_encodings"][survey]["path"]
            path.write_bytes(path.read_bytes()[::-1])
            return result

        monkeypatch.setattr(topology, "stage_publication", stage_changed)
    path, pin = _write_request(tmp_path, request)
    if change == "request":
        pin = raw_digest(b"foreign request")

    def no_execution(*args, **kwargs):
        pytest.fail("Compiler ran before the selected original checks")

    monkeypatch.setattr(runner, "compile_approved", no_execution)
    output = tmp_path / "refused"
    with pytest.raises(VerificationError, match="RIVER_R03_" + diagnostic):
        runner.replay(path, pin, output, environment)
    assert not output.exists()


@pytest.mark.parametrize(("role", "diagnostic"), (
    ("original", "ORIGINAL_CHANGED"), ("sidecar", "BINARY_CHANGED"),
))
def test_topology_replay_never_returns_mutated_staged_material(tmp_path, monkeypatch, role, diagnostic):
    request, manifest, survey, environment = _request(tmp_path)
    path, pin = _write_request(tmp_path, request)

    def alter_during_replay(selected, paths, environment, driver, source, **kwargs):
        original = (manifest["files"][survey]["path"] if role == "original" else "hex/" + survey[7:])
        changed = driver.parent / original
        changed.write_bytes(changed.read_bytes()[::-1])
        return b"unused object", b"unused log"

    monkeypatch.setattr(runner, "compile_approved", alter_during_replay)
    output = tmp_path / "refused"
    with pytest.raises(VerificationError, match="RIVER_R03_TOPOLOGY_REPLAY_" + diagnostic):
        runner.replay(path, pin, output, environment)
    assert not output.exists()


def test_topology_runner_measures_the_actual_proof_and_full_import_roster(tmp_path):
    selected_bundle = os.environ.get("GEOLEAN_TEST_RIVER_R03_TOPOLOGY_REPLAY_ENVIRONMENT")
    if selected_bundle is None:
        pytest.skip("Select a measured GeoLean bundle containing the River R03 topology import closure")
    request, manifest, survey, environment = _request(tmp_path, Path(selected_bundle))
    imports = decode((tmp_path / request["import_inventory"]["path"]).read_bytes(), runner.IMPORT_LIMITS)
    route = "GeoLean.RiverFormation.R03.RouteOriginals"
    imports["modules"][route]["object_sha256"] = raw_digest(b"unapproved route import")
    altered = tmp_path / "foreign-imports.json"
    altered.write_bytes(canonical(imports, runner.IMPORT_LIMITS))
    path, pin = _write_request(tmp_path, dict(request, import_inventory=_ref(altered, tmp_path)))
    output = tmp_path / "replayed"
    with pytest.raises(VerificationError, match="RIVER_R03_TOPOLOGY_REPLAY_IMPORTS"):
        runner.replay(path, pin, output, environment)
    assert not output.exists()

    path, pin = _write_request(tmp_path, request)
    assert runner.main(["--request", str(path), "--request-sha256", pin,
                        "--output-directory", str(output), "--proof-environment", str(environment)]) == 0
    raw = (output / "report.json").read_bytes()
    result = decode(raw)
    original_roles = manifest["roles"]
    assert result.keys() == {
        "format", "status", "task_id", "exit_code", "request_sha256", "publication_sha256", "approval_sha256",
        "preparation_sha256", "candidate", "trust_snapshot", "formal_request_sha256", "formal_request_candidate_bound",
        "comparison_status", "proof_environment_sha256", "compiler_sha256", "import_inventory_sha256",
        "proof_source_sha256", "proof_object_sha256", "axiom_log_sha256", "audit_declarations", "kernel_checked",
        "custody_reauthenticated", "field_qualification_established", "publication_selection_sha256",
        "ordered_geometry", "supporting", "binary_encodings",
    }
    assert raw == canonical(result)
    assert (result["format"], result["status"], result["task_id"], result["exit_code"]) == (
        "geolean-river-r03-original-topology-replay/1", "COMPLETED", topology.HANDOFF, 0,
    )
    assert result["request_sha256"] == pin
    assert result["candidate"] == manifest["candidate"] and result["trust_snapshot"] == manifest["trust_snapshot_sha256"]
    assert result["formal_request_sha256"] == original_roles["formal_request"]
    assert result["publication_selection_sha256"] == original_roles["publication_selection"]
    assert result["kernel_checked"] is result["formal_request_candidate_bound"] is True
    assert result["custody_reauthenticated"] is result["field_qualification_established"] is False
    assert result["comparison_status"] == "SUPPORTED"
    assert result["ordered_geometry"] == manifest["ordered_geometry"] and result["supporting"] == manifest["supporting"]
    assert result["audit_declarations"] == list(topology.DECLARATIONS)
    for key, name in (
        ("request", "replay-request.json"), ("publication", topology.MANIFEST), ("approval", "approval.json"),
        ("preparation", "preparation.json"), ("proof_environment", "proof-environment.json"),
        ("import_inventory", "import-inventory.json"), ("proof_source", topology.DRIVER),
        ("proof_object", Path(topology.DRIVER).with_suffix(".olean")), ("axiom_log", "axioms.log"),
    ):
        assert result[key + "_sha256"] == raw_digest((output / name).read_bytes())
    encoded = result["binary_encodings"][survey]
    hex_original = (output / encoded["path"]).read_bytes()
    assert len(hex_original) == encoded["bytes"] and raw_digest(hex_original) == encoded["sha256"]
    publication = (tmp_path / request["publication"]["path"]).parent
    for digest in result["ordered_geometry"] + result["supporting"]:
        name = manifest["files"][digest]["path"]
        assert (output / name).read_bytes() == (publication / name).read_bytes()
    assert bytes.fromhex(hex_original.decode("ascii")) == (output / manifest["files"][survey]["path"]).read_bytes()
