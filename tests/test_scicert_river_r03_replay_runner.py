"""Check preservation and measured replay of selected River R03 migration originals."""

import json
import os
from pathlib import Path

import pytest

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_river_r03_publication as river
from tools import replay_scicert_river_r03_publication as runner
from tools.approved_publication_replay import IMPORT_LIMITS
from test_scicert_oil_replay_runner import _modules
from test_scicert_river_r03_publication import controlled_publication


def _ref(path, root):
    return {"path": path.relative_to(root).as_posix(), "sha256": raw_digest(path.read_bytes())}


def _request(root, bundle=None):
    publication, approval, approval_pin, manifest = controlled_publication(root, change="bound-formal-candidate")
    stage = root / "prepared"
    prepared = river.stage_publication(publication, approval, approval_pin, stage)
    env_file, imports_file = root / "environment.json", root / "imports.json"
    environment = root / "empty-environment" if bundle is None else bundle / "data"
    if bundle is None:
        environment.mkdir()
        env_file.write_bytes(b"unused environment")
        imports_file.write_bytes(b"unused import inventory")
        compiler_pin = raw_digest(b"unused compiler")
    else:
        original = (bundle / "manifest.json").read_bytes()
        env_file.write_bytes(original)
        measured = json.loads(original)
        inventory = measured["inventory"]
        compiler_pin = inventory[measured["compiler"]["relative_path"]]["sha256"]
        imports_file.write_bytes(canonical({
            "format": runner.IMPORTS_FORMAT, "compiler_sha256": compiler_pin,
            "proof_environment_sha256": raw_digest(original),
            "modules": _modules((stage / river.DRIVER).read_bytes(), environment, inventory),
        }, IMPORT_LIMITS))
    request = {
        "format": runner.REQUEST_FORMAT, "task_id": runner.HANDOFF, "audit_declarations": list(river.DECLARATIONS),
        "publication": _ref(publication, root), "approval": _ref(approval, root),
        "preparation": _ref(stage / "preparation.json", root), "proof_environment": _ref(env_file, root),
        "import_inventory": _ref(imports_file, root), "compiler_sha256": compiler_pin,
        "proof_source_sha256": prepared["proof_source"]["sha256"],
    }
    return request, manifest, environment


def _write_request(root, request):
    path = root / "request.json"
    raw = canonical(request)
    path.write_bytes(raw)
    return path, raw_digest(raw)


@pytest.mark.parametrize(("change", "diagnostic"), (
    ("request-pin", "REQUEST"), ("driver-pin", "PREPARATION"),
    ("changed-preparation", "PREPARATION"), ("changed-import-inventory", "IMPORTS"),
))
def test_river_r03_runner_rejects_changed_originals_before_compiler(tmp_path, monkeypatch, change, diagnostic):
    selected, _, environment = _request(tmp_path)
    if change == "driver-pin":
        selected["proof_source_sha256"] = raw_digest(b"some other driver")
    elif change == "changed-preparation":
        path = tmp_path / selected["preparation"]["path"]
        original = json.loads(path.read_bytes())
        path.write_bytes(canonical(dict(original, comparison_status="ADVERSE")))
        selected["preparation"] = _ref(path, tmp_path)
    elif change == "changed-import-inventory":
        (tmp_path / selected["import_inventory"]["path"]).write_bytes(b"changed original")
    path, pin = _write_request(tmp_path, selected)
    if change == "request-pin":
        pin = raw_digest(b"unselected request")

    def no_execution(*args, **kwargs):
        pytest.fail("Compiler ran before authentication and staging")

    monkeypatch.setattr(runner, "compile_approved", no_execution)
    output = tmp_path / "refused"
    with pytest.raises(VerificationError, match="RIVER_R03_MIGRATION_REPLAY_" + diagnostic):
        runner.replay(path, pin, output, environment)
    assert not output.exists()


def test_river_r03_runner_refuses_to_return_changed_embedded_original(tmp_path, monkeypatch):
    selected, manifest, environment = _request(tmp_path)
    path, pin = _write_request(tmp_path, selected)
    followup = manifest["roles"]["followup"]

    def alter_witness(selected, paths, environment, driver, source, **kwargs):
        (driver.parent / manifest["files"][followup]["path"]).write_bytes(b"{}")
        return b"placeholder object", b"placeholder audit"

    monkeypatch.setattr(runner, "compile_approved", alter_witness)
    output = tmp_path / "refused"
    with pytest.raises(VerificationError, match="RIVER_R03_MIGRATION_REPLAY_ORIGINAL_CHANGED"):
        runner.replay(path, pin, output, environment)
    assert not output.exists()


def test_river_r03_runner_preserves_measured_proof_and_open_decision(tmp_path):
    selected_bundle = os.environ.get("GEOLEAN_TEST_RIVER_R03_REPLAY_ENVIRONMENT")
    if selected_bundle is None:
        pytest.skip("Select a measured proof environment containing the River R03 migration modules")
    selected, manifest, environment = _request(tmp_path, Path(selected_bundle))
    imports = tmp_path / selected["import_inventory"]["path"]
    wrong = json.loads(imports.read_bytes())
    module = "GeoLean.RiverFormation.R03.MigrationPublication"
    wrong["modules"][module]["object_sha256"] = raw_digest(b"unselected compiled publication module")
    changed = tmp_path / "wrong-imports.json"
    changed.write_bytes(canonical(wrong, IMPORT_LIMITS))
    path, pin = _write_request(tmp_path, dict(selected, import_inventory=_ref(changed, tmp_path)))
    output = tmp_path / "replayed"
    with pytest.raises(VerificationError, match="RIVER_R03_MIGRATION_REPLAY_IMPORTS"):
        runner.replay(path, pin, output, environment)
    assert not output.exists()

    path, pin = _write_request(tmp_path, selected)
    result = runner.replay(path, pin, output, environment)
    assert result["request_sha256"] == pin
    assert result["candidate"] == manifest["candidate"]
    assert result["formal_request_candidate_bound"] and result["kernel_checked"]
    assert result["comparison_status"] == "OPEN"
    assert result["field_qualification_established"] is result["topology_qualification_established"] is False
    assert result["custody_reauthenticated"] is False
    assert result["embedded_originals"] == manifest["ordered_geometry"] + [manifest["roles"]["authenticated_review"]]
    for role, name in {
        "request": "replay-request.json", "publication": river.MANIFEST, "approval": "approval.json",
        "preparation": "preparation.json", "proof_environment": "proof-environment.json",
        "import_inventory": "import-inventory.json", "proof_source": river.DRIVER,
        "proof_object": Path(river.DRIVER).with_suffix(".olean"), "axiom_log": "axioms.log",
    }.items():
        assert result[role + "_sha256"] == raw_digest((output / name).read_bytes())
    for pin in result["embedded_originals"]:
        original = manifest["files"][pin]["path"]
        assert (output / original).read_bytes() == (tmp_path / "inputs" / original).read_bytes()
    assert (output / "report.json").read_bytes() == canonical(result)
