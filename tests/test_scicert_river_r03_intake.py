"""Verify transport of exact signed River R03 replay originals to the intake store."""

import os
from pathlib import Path, PurePosixPath

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import pytest

from geolean.core import proof_environment
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.store import ContentStore
from tools import prepare_scicert_river_r03_intake as transport
from tools import prepare_scicert_river_r03_publication as river
from tools import replay_scicert_river_r03_publication as runner
from tools.replay_fixed_campaign import ATTESTATION_DOMAIN
from test_scicert_river_r03_replay_runner import _ref, _request, _write_request


def _wire(folder, replay):
    folder.mkdir()
    manifest = decode((replay / river.MANIFEST).read_bytes())
    report_raw = (replay / "report.json").read_bytes()
    report = decode(report_raw)
    source = Path(runner.__file__).absolute()
    registered = {
        "request_sha256": report["request_sha256"], "publication_trust_sha256": manifest["roles"]["trust_original"],
        "geolean_revision": "1" * 40, "runner_sha256": raw_digest(source.read_bytes()),
        "approver": "approver:controlled", "observer": "observer:controlled", "reviewer": "reviewer:controlled",
    }
    selection = {"format": "scicert-river-r03-geolean-migration-return-selection/1", **registered,
                 "report_sha256": raw_digest(report_raw), "started_at": 20, "finished_at": 25}

    def sign(role, authority, subject, purpose, fields, issued, seed):
        body = canonical({"format": f"scicert-river-r03-geolean-migration-{role}/1", **fields})
        identity = {"subject": subject, "purpose": purpose, "signer_id": authority, "issued_at": issued}
        private_key = Ed25519PrivateKey.from_private_bytes(bytes([seed]) * 32)
        signature = private_key.sign(ATTESTATION_DOMAIN + canonical({**identity, "payload_sha256": raw_digest(body)}))
        envelope = canonical({
            **identity,
            "payload": {"sha256": raw_digest(body), "bytes": len(body), "media_type": "application/json"},
            "signature": {"sha256": raw_digest(signature), "bytes": len(signature), "media_type": "application/octet-stream"},
        })
        (folder / f"{role}-attestation.json").write_bytes(envelope)
        (folder / f"{role}-payload.json").write_bytes(body)
        (folder / f"{role}-signature").write_bytes(signature)
        return raw_digest(envelope)

    commitment = sign("commitment", registered["approver"], report["request_sha256"], "protocol-commitment", registered, 10, 1)
    observed = {**registered, "commitment_sha256": commitment, **{key: selection[key] for key in (
        "report_sha256", "started_at", "finished_at",
    )}}
    observed_pin = sign("observation", registered["observer"], selection["report_sha256"], "origin", observed, 30, 2)
    review = sign("review", registered["reviewer"], selection["report_sha256"], "review",
                  {**observed, "observation_sha256": observed_pin}, 32, 3)
    selection.update(commitment_sha256=commitment, observation_sha256=observed_pin, review_sha256=review)
    raw = canonical(selection)
    (folder / transport.SELECTION_NAME).write_bytes(raw)
    return raw_digest(raw), source


def _controlled_replay(root, monkeypatch):
    selected, _, environment = _request(root)
    inventory = {"project/.lake/packages": {"type": "directory"}}

    def measure(relative, raw, *, executable=False):
        path = environment / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        for folder in PurePosixPath(relative).parents:
            if folder != PurePosixPath("."):
                inventory.setdefault(str(folder), {"type": "directory"})
        pin = raw_digest(raw)
        inventory[relative] = {"type": "file", "sha256": pin, "bytes": len(raw), "executable": executable}
        return pin

    compiler = measure("toolchain/bin/lean", b"controlled compiler", executable=True)
    module = "GeoLean.RiverFormation.R03.MigrationPublication"
    module_path = module.replace(".", "/")
    modules = {module: {
        "source_sha256": measure(f"project/lean/{module_path}.lean", b"controlled original import source"),
        "object_sha256": measure(f"project/.lake/build/lib/lean/{module_path}.olean", b"controlled original import object"),
    }}
    environment_file, import_file = (root / selected[role]["path"] for role in ("proof_environment", "import_inventory"))
    environment_raw = proof_environment.canonical({
        "format": proof_environment.FORMAT, "platform": {"system": "Linux", "machine": "aarch64"},
        "compiler": {"version": "controlled", "relative_path": "toolchain/bin/lean"},
        "trust": {"mode": "measured-binary-TCB", "source_rebuild_established": False,
                  "publisher_authentication_established": False, "limits": []}, "inventory": inventory,
    })
    environment_file.write_bytes(environment_raw)
    import_file.write_bytes(canonical({"format": runner.IMPORTS_FORMAT, "compiler_sha256": compiler,
                                      "proof_environment_sha256": raw_digest(environment_raw), "modules": modules}))
    selected.update(compiler_sha256=compiler, proof_environment=_ref(environment_file, root),
                    import_inventory=_ref(import_file, root))
    request, pin = _write_request(root, selected)

    def compile_fixture(selected, paths, environment, driver, source, **kwargs):
        proof = b"controlled replay object"
        driver.with_suffix(".olean").write_bytes(proof)
        log = "".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                      for name in river.DECLARATIONS)
        return proof, log.encode("ascii")

    monkeypatch.setattr(runner, "compile_approved", compile_fixture)
    replay = root / "replayed"
    runner.replay(request, pin, replay, environment)
    return replay, root / "inputs", environment


@pytest.mark.parametrize(("change", "diagnostic"), (
    ("exact", None), ("linked-output-parent", None), ("wrong-selection", "SELECTION"), ("wrong-proof", "SIGNING_REPORT"),
    ("wrong-signature", "ORIGINAL"), ("wrong-archive", "ORIGINAL"), ("extra-publication-original", "PUBLICATION"),
    ("wrong-loaded-object", "ORIGINAL"),
))
def test_river_r03_transport_retains_only_exact_intake_closure(tmp_path, monkeypatch, change, diagnostic):
    replay, publication, environment = _controlled_replay(tmp_path, monkeypatch)
    signed = tmp_path / "signed"
    pin, runner_original = _wire(signed, replay)
    manifest = decode((publication / river.MANIFEST).read_bytes())
    output = tmp_path / "intake"
    if change == "linked-output-parent":
        directory, alias = tmp_path / "destination", tmp_path / "destination-alias"
        directory.mkdir()
        alias.symlink_to(directory, target_is_directory=True)
        output = alias / "intake"
    if change == "wrong-selection":
        pin = raw_digest(b"another return selection")
    elif change == "wrong-proof":
        (replay / Path(river.DRIVER).with_suffix(".olean")).write_bytes(b"another proof")
    elif change == "wrong-signature":
        (signed / "observation-signature").write_bytes(bytes(64))
    elif change == "wrong-archive":
        archive = manifest["files"][manifest["roles"]["survey_archive"]]
        (publication / archive["path"]).write_bytes(b"wrong survey")
    elif change == "extra-publication-original":
        (publication / "objects" / "additional").write_bytes(b"not selected")
    elif change == "wrong-loaded-object":
        next(environment.rglob("MigrationPublication.olean")).write_bytes(b"substitute compiled import")

    options = {"selection_sha256": pin, "replay": replay, "publication": publication, "environment": environment,
               "runner_original": runner_original, "output": output}
    if diagnostic:
        with pytest.raises(VerificationError, match=diagnostic):
            transport.prepare_intake(signed, **options)
        assert not output.exists()
        return
    result = transport.prepare_intake(signed, **options)
    assert (output / transport.SELECTION_NAME).read_bytes() == (signed / transport.SELECTION_NAME).read_bytes()
    store = ContentStore(output / "store")
    assert set(manifest["files"]) < set(result["attachments"])
    for pin, material in manifest["files"].items():
        assert store.get_attachment(pin) == (publication / material["path"]).read_bytes()
    report = decode((replay / "report.json").read_bytes())
    environment_manifest = proof_environment.load_manifest(replay / "proof-environment.json", report["proof_environment_sha256"])
    for path, entry in environment_manifest["inventory"].items():
        if entry["type"] == "file":
            assert store.get_attachment(entry["sha256"]) == (environment / path).read_bytes()
    assert result["import_module_count"] == 1 and result["comparison_status"] == "OPEN"
    assert all(len(store.get_attachment(pin)) == size for pin, size in result["attachments"].items())
    assert result["signatures_reauthenticated"] is result["scicert_intake_run"] is result["field_qualification_established"] is False


def test_river_r03_transport_reopens_the_retained_measured_replay_without_compiling(tmp_path):
    replay_path = os.environ.get("GEOLEAN_TEST_RIVER_R03_SIGNING_REPLAY")
    environment_path = os.environ.get("GEOLEAN_TEST_RIVER_R03_REPLAY_ENVIRONMENT")
    if not replay_path or not environment_path:
        pytest.skip("Select the retained measured River R03 replay and proof environment")
    replay = Path(replay_path).resolve(strict=True)
    original_environment = Path(environment_path).resolve(strict=True) / "data"
    signed = tmp_path / "signed"
    pin, source = _wire(signed, replay)
    output = tmp_path / "staged"
    receipt = transport.prepare_intake(signed, selection_sha256=pin, replay=replay, publication=replay.parent / "inputs",
                                       environment=original_environment, runner_original=source, output=output)
    assert receipt["import_module_count"] > 1
    store = ContentStore(output / "store")
    imports = decode((replay / "import-inventory.json").read_bytes())
    for artifacts in imports["modules"].values():
        assert all(raw_digest(store.get_attachment(pin)) == pin for pin in artifacts.values())
    assert raw_digest(store.get_attachment(receipt["compiler_sha256"])) == receipt["compiler_sha256"]
    assert receipt["report_sha256"] == raw_digest((replay / "report.json").read_bytes())
