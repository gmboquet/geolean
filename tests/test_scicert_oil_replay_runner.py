"""Controlled package and measured-binary replay of a selected Oil publication."""

import json
import os
from pathlib import Path
from shutil import copyfile
import subprocess
import sys

import pytest

from geolean.core.codec import canonical, raw_digest
from geolean.core.lean_imports import source_imports
from test_scicert_oil_r04_publication import selected_archive
from tools import package_oil_replay_runner as bundler
from tools import prepare_scicert_oil_r04_publication as oil
from tools import replay_scicert_oil_publication as runner


PROJECT = Path(__file__).resolve().parents[1]


def test_runner_package_is_executable_and_reproducible(tmp_path):
    first, second = tmp_path / "oil-replay", tmp_path / "other"
    expected = bundler.package(PROJECT, first, Path(sys.executable))
    assert bundler.package(PROJECT, second, Path(sys.executable)) == expected
    assert first.read_bytes() == second.read_bytes()
    cli = subprocess.run([first, "--help"], env={"PATH": os.defpath}, capture_output=True, check=True, timeout=10)
    assert b"--proof-environment" in cli.stdout


def _modules(source, root, inventory):
    modules = {}
    pending = list(source_imports(source))
    while pending:
        module = pending.pop()
        if not module.startswith("GeoLean.") or module in modules:
            continue
        stem = module.replace(".", "/")
        method = f"project/lean/{stem}.lean"
        binary = f"project/.lake/build/lib/lean/{stem}.olean"
        assert inventory[method]["type"] == inventory[binary]["type"] == "file"
        modules[module] = {"source_sha256": inventory[method]["sha256"], "object_sha256": inventory[binary]["sha256"]}
        pending.extend(source_imports((root / method).read_bytes()))
    return modules


def test_runner_repackages_exact_original_lean_outputs(tmp_path):
    bundle = os.environ.get("GEOLEAN_TEST_OIL_REPLAY_ENVIRONMENT")
    if bundle is None:
        pytest.skip("Select a measured GeoLean bundle with the Oil R04 project methods and imports")
    bundle = Path(bundle)
    root = bundle / "data"
    environment = tmp_path / "environment.json"
    copyfile(bundle / "manifest.json", environment)
    environment_raw = environment.read_bytes()
    environment_pin = raw_digest(environment_raw)
    manifest = json.loads(environment_raw)
    inventory = manifest["inventory"]
    compiler_pin = inventory[manifest["compiler"]["relative_path"]]["sha256"]
    publication, pins, _ = selected_archive(tmp_path / "publication")
    staged = tmp_path / "prepared"
    options = [text for role, pin in pins.items() for text in (f"--{role}-sha256", pin)]
    assert oil.main(["--publication", str(publication), "--output", str(staged), *options]) == 0
    preparation = staged / "preparation.json"
    proof_source = (staged / oil.PROOF_SOURCE).read_bytes()
    import_inventory = {
        "format": "scicert-oil-r04-geolean-imports/1", "proof_environment_sha256": environment_pin,
        "compiler_sha256": compiler_pin, "modules": _modules(proof_source, root, inventory),
    }
    imports_path = tmp_path / "imports.json"
    imports_path.write_bytes(canonical(import_inventory, runner._IMPORTS))

    def reference(path):
        return {"path": str(path.relative_to(tmp_path)), "sha256": raw_digest(path.read_bytes())}

    request = {
        "format": runner.REQUEST_FORMAT, "task_id": oil.FORMAL_TASK, "regime": "R04",
        "publication": reference(publication), "request_sha256": pins["request"], "candidate_sha256": pins["candidate"],
        "selection_sha256": pins["selection"], "preparation": reference(preparation),
        "proof_environment": reference(environment), "compiler_sha256": compiler_pin,
        "import_inventory": reference(imports_path), "proof_source_sha256": raw_digest(proof_source),
        "audit_declarations": list(oil.DECLARATIONS),
    }
    request_path, output = tmp_path / "request.json", tmp_path / "output"
    executable = tmp_path / "oil-original-replay"
    bundler.package(PROJECT, executable, Path(sys.executable))
    output.mkdir()

    def run(document):
        request_path.write_bytes(canonical(document))
        return subprocess.run(
            [executable, "--request", request_path, "--output-directory", output, "--proof-environment", root],
            env={"PATH": os.defpath}, capture_output=True, text=True, timeout=360,
        )

    refusal = run({**request, "proof_source_sha256": raw_digest(b"different formal source")})
    assert refusal.returncode == 2 and "OIL_ORIGINAL_CONSUMER_REPLAY_PREPARATION" in refusal.stderr
    assert not tuple(output.iterdir())

    wrong_imports = json.loads(imports_path.read_bytes())
    first_module = next(iter(wrong_imports["modules"]))
    wrong_imports["modules"][first_module]["object_sha256"] = raw_digest(b"different compiled import")
    wrong_path = tmp_path / "wrong-imports.json"
    wrong_path.write_bytes(canonical(wrong_imports))
    refusal = run({**request, "import_inventory": reference(wrong_path)})
    assert refusal.returncode == 2 and "OIL_ORIGINAL_CONSUMER_REPLAY_IMPORTS" in refusal.stderr
    assert not tuple(output.iterdir())

    replay = run(request)
    assert replay.returncode == 0, replay.stderr
    report = json.loads((output / "report.json").read_bytes())
    assert report == {
        "format": runner.REPORT_FORMAT, "status": "COMPLETED", "task_id": oil.FORMAL_TASK,
        "request_sha256": raw_digest(request_path.read_bytes()), "exit_code": 0,
        "proof_source_sha256": raw_digest((output / "proof.lean").read_bytes()),
        "proof_object_sha256": raw_digest((output / "proof.olean").read_bytes()),
        "axiom_log_sha256": raw_digest((output / "axioms.log").read_bytes()),
    }
    assert (output / "proof.lean").read_bytes() == proof_source
    assert {item.name for item in output.iterdir()} == {"report.json", "proof.lean", "proof.olean", "axioms.log"}
    log = (output / "axioms.log").read_text()
    assert all(log.count(f"'{name}' depends on axioms:") == 1 for name in oil.DECLARATIONS)
    assert "sorryAx" not in log
