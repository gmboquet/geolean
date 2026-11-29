"""Regenerate a selected publication before any approved-environment invocation."""

import json
import os
from pathlib import Path

import pytest

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_river_r04_publication as river
from tools import replay_scicert_river_r04_publication as runner
from tools.approved_publication_replay import IMPORT_LIMITS
from test_scicert_oil_replay_runner import _modules
from test_scicert_river_r04_publication import selected_archive


def _ref(path, root):
    return {"path": path.relative_to(root).as_posix(), "sha256": raw_digest(path.read_bytes())}


def _request(root, environment):
    publication, approval, approval_pin, originals = selected_archive(root)
    staged = root / "prepared"
    prepared = river.stage_publication(publication, approval, approval_pin, staged)
    env = root / "environment.json"
    imports = root / "imports.json"
    if environment is None:
        env.write_bytes(b"not used for rejected preparation")
        imports.write_bytes(b"not used for rejected preparation imports")
        compiler_pin = raw_digest(b"not used for rejected preparation compiler")
    else:
        env.write_bytes((environment / "manifest.json").read_bytes())
        manifest = json.loads(env.read_bytes())
        compiler_pin = manifest["inventory"][manifest["compiler"]["relative_path"]]["sha256"]
        imports.write_bytes(canonical({
            "format": runner.IMPORTS_FORMAT, "proof_environment_sha256": raw_digest(env.read_bytes()),
            "compiler_sha256": compiler_pin,
            "modules": _modules((staged / river.DRIVER).read_bytes(), environment / "data", manifest["inventory"]),
        }, IMPORT_LIMITS))
    request = {
        "format": runner.REQUEST_FORMAT, "task_id": runner.HANDOFF,
        "publication": _ref(publication, root), "approval": _ref(approval, root),
        "preparation": _ref(staged / "preparation.json", root),
        "proof_environment": _ref(env, root), "import_inventory": _ref(imports, root),
        "compiler_sha256": compiler_pin, "proof_source_sha256": prepared["proof_source"]["sha256"],
        "audit_declarations": list(river.DECLARATIONS),
    }
    return request, originals


def _write_request(root, request):
    path = root / "request.json"
    raw = canonical(request)
    path.write_bytes(raw)
    return path, raw_digest(raw)


def test_river_r04_replay_refuses_unapproved_request_or_generated_driver(tmp_path, monkeypatch):
    request, _ = _request(tmp_path, None)
    path, pin = _write_request(tmp_path, request)
    output = tmp_path / "output"

    def no_execution(*args, **kwargs):
        pytest.fail("Compiler ran before authentication and staging")

    monkeypatch.setattr(runner, "compile_approved", no_execution)
    with pytest.raises(VerificationError, match="RIVER_R04_CONSUMER_REPLAY_REQUEST"):
        runner.replay(path, raw_digest(b"different selected request"), output, tmp_path / "input")
    assert not output.exists()

    changed = {**request, "proof_source_sha256": raw_digest(b"different driver")}
    path, pin = _write_request(tmp_path, changed)
    with pytest.raises(VerificationError, match="RIVER_R04_CONSUMER_REPLAY_PREPARATION"):
        runner.replay(path, pin, output, tmp_path / "input")
    assert not output.exists()


def test_river_r04_replay_preserves_exact_inputs_and_audited_outputs(tmp_path):
    selected = os.environ.get("GEOLEAN_TEST_RIVER_R04_REPLAY_ENVIRONMENT")
    if selected is None:
        pytest.skip("Select a measured GeoLean bundle containing the River R04 modules")
    bundle = Path(selected)
    request, originals = _request(tmp_path, bundle)
    imports = tmp_path / "imports.json"
    changed = json.loads(imports.read_bytes())
    module = next(iter(changed["modules"]))
    changed["modules"][module]["object_sha256"] = raw_digest(b"wrong import object")
    wrong_path = tmp_path / "wrong-imports.json"
    wrong_path.write_bytes(canonical(changed, IMPORT_LIMITS))
    output = tmp_path / "output"
    path, pin = _write_request(tmp_path, {**request, "import_inventory": _ref(wrong_path, tmp_path)})
    with pytest.raises(VerificationError, match="RIVER_R04_CONSUMER_REPLAY_IMPORTS"):
        runner.replay(path, pin, output, bundle / "data")
    assert not output.exists()

    path, pin = _write_request(tmp_path, request)
    result = runner.replay(path, pin, output, bundle / "data")
    assert result["request_sha256"] == pin
    assert result["publication_sha256"] == request["publication"]["sha256"]
    assert result["relief_accuracy_status"] == "OPEN"
    assert result["kernel_checked"] is True
    assert result["witness_authority_established"] is result["field_qualification_established"] is False
    for role, name in (("proof_object", Path(river.DRIVER).with_suffix(".olean")),
                      ("proof_source", river.DRIVER), ("axiom_log", "axioms.log")):
        assert result[role + "_sha256"] == raw_digest((output / name).read_bytes())
    assert (output / river.MANIFEST).read_bytes() == (tmp_path / request["publication"]["path"]).read_bytes()
    assert {raw_digest(path.read_bytes()): path.read_bytes() for path in (output / "objects").iterdir()} == originals
    assert (output / "report.json").read_bytes() == canonical(result)
