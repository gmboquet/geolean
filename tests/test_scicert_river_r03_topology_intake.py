"""Keep the exact signed topology publication, measured replay and derived bytes."""

import os
from pathlib import Path, PurePosixPath

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import pytest

from geolean.core import proof_environment
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.store import ContentStore
from test_scicert_river_r03_topology_replay_runner import _ref, _request, _write_request
from tools import prepare_scicert_river_r03_topology_intake as transport
from tools import prepare_scicert_river_r03_topology_publication as topology
from tools import replay_scicert_river_r03_topology_publication as runner
from tools.replay_fixed_campaign import ATTESTATION_DOMAIN


def _signed_return(folder, replay):
    """Supply separate operator signatures over fixture bytes for transport controls."""
    folder.mkdir()
    manifest = decode((replay / topology.MANIFEST).read_bytes())
    report_raw = (replay / "report.json").read_bytes()
    report = decode(report_raw)
    source = Path(runner.__file__).absolute()
    registered = {
        "request_sha256": report["request_sha256"], "publication_trust_sha256": manifest["roles"]["trust_original"],
        "geolean_revision": "2" * 40, "runner_sha256": raw_digest(source.read_bytes()),
        "approver": "control-approver", "observer": "control-observer", "reviewer": "control-reviewer",
    }
    observed = {**registered, "report_sha256": raw_digest(report_raw), "started_at": 20, "finished_at": 25}

    def sign(role, authority, subject, purpose, fields, time, seed):
        payload = canonical({"format": f"scicert-river-r03-geolean-topology-{role}/1", **fields})
        identity = {"subject": subject, "purpose": purpose, "signer_id": authority, "issued_at": time}
        private_key = Ed25519PrivateKey.from_private_bytes(bytes([seed]) * 32)
        signature = private_key.sign(ATTESTATION_DOMAIN + canonical({**identity, "payload_sha256": raw_digest(payload)}))
        envelope = canonical({
            **identity,
            "payload": {"sha256": raw_digest(payload), "bytes": len(payload), "media_type": "application/json"},
            "signature": {"sha256": raw_digest(signature), "bytes": len(signature), "media_type": "application/octet-stream"},
        })
        for suffix, raw in (("-attestation.json", envelope), ("-payload.json", payload), ("-signature", signature)):
            (folder / (role + suffix)).write_bytes(raw)
        return raw_digest(envelope)

    observed["commitment_sha256"] = sign("commitment", registered["approver"], report["request_sha256"],
                                          "protocol-commitment", registered, 10, 1)
    observed["observation_sha256"] = sign("observation", registered["observer"], observed["report_sha256"],
                                           "origin", observed, 30, 2)
    review = sign("review", registered["reviewer"], observed["report_sha256"], "review", observed, 32, 3)
    selection = canonical({"format": "scicert-river-r03-geolean-topology-return-selection/1",
                           **observed, "review_sha256": review})
    (folder / transport.SELECTION_NAME).write_bytes(selection)
    return raw_digest(selection), source


def _controlled_replay(root, monkeypatch, *, native=False, omit_native_import=False):
    request, _, _, environment = _request(root, change="native" if native else None)
    inventory = {"project/.lake/packages": {"type": "directory"}}

    def measure(relative, raw, *, executable=False):
        path = environment / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        for parent in PurePosixPath(relative).parents:
            if parent != PurePosixPath("."):
                inventory.setdefault(str(parent), {"type": "directory"})
        pin = raw_digest(raw)
        inventory[relative] = {"type": "file", "sha256": pin, "bytes": len(raw), "executable": executable}
        return pin

    compiler = measure("toolchain/bin/lean", b"controlled compiler original", executable=True)
    module = "GeoLean.RiverFormation.R03.RouteOriginals"
    stem = module.replace(".", "/")
    modules = {module: {
        "source_sha256": measure(f"project/lean/{stem}.lean", b"controlled original route module source"),
        "object_sha256": measure(f"project/.lake/build/lib/lean/{stem}.olean", b"controlled original route module object"),
    }}
    if native and not omit_native_import:
        path = topology.SURVEY_MODULE.replace(".", "/")
        modules[topology.SURVEY_MODULE] = {
            "source_sha256": measure(f"project/lean/{path}.lean", b"controlled original survey module source"),
            "object_sha256": measure(f"project/.lake/build/lib/lean/{path}.olean", b"controlled original survey module object"),
        }
    manifest, imports = (root / request[role]["path"] for role in ("proof_environment", "import_inventory"))
    measured = proof_environment.canonical({
        "format": proof_environment.FORMAT, "platform": {"system": "Linux", "machine": "aarch64"},
        "compiler": {"version": "controlled", "relative_path": "toolchain/bin/lean"},
        "trust": {"mode": "measured-binary-TCB", "source_rebuild_established": False,
                  "publisher_authentication_established": False, "limits": []}, "inventory": inventory,
    })
    manifest.write_bytes(measured)
    imports.write_bytes(canonical({"format": runner.IMPORTS_FORMAT, "compiler_sha256": compiler,
                                  "proof_environment_sha256": raw_digest(measured), "modules": modules}))
    request.update(compiler_sha256=compiler, proof_environment=_ref(manifest, root), import_inventory=_ref(imports, root))
    selected, pin = _write_request(root, request)

    def compile_fixture(selected, paths, environment, driver, source, **kwargs):
        obj = b"controlled original topology proof object"
        driver.with_suffix(".olean").write_bytes(obj)
        log = "".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                      for name in topology.DECLARATIONS)
        return obj, log.encode("ascii")

    monkeypatch.setattr(runner, "compile_approved", compile_fixture)
    replay = root / "replayed"
    runner.replay(selected, pin, replay, environment)
    return replay, (root / request["publication"]["path"]).parent, environment


@pytest.mark.parametrize(("change", "diagnostic"), (
    ("exact", None),
    ("wrong-selection-pin", "SELECTION"),
    ("changed-detached-signature", "ORIGINAL"),
    ("changed-binary-survey", "TOPOLOGY_PUBLICATION_FILES"),
    ("changed-binary-sidecar", "BINARY"),
    ("changed-loaded-object", "ORIGINAL"),
    ("wrong-runner-source", "ORIGINAL"),
))
def test_topology_transport_keeps_the_signed_measured_input_closure(tmp_path, monkeypatch, change, diagnostic):
    replay, publication, environment = _controlled_replay(tmp_path, monkeypatch)
    manifest = decode((publication / topology.MANIFEST).read_bytes())
    report = decode((replay / "report.json").read_bytes())
    signed = tmp_path / "signed-test-return"
    pin, runner_original = _signed_return(signed, replay)
    survey, sidecar = next(iter(report["binary_encodings"].items()))
    if change == "wrong-selection-pin":
        pin = raw_digest(b"unselected return")
    elif change == "changed-detached-signature":
        (signed / "review-signature").write_bytes(bytes(64))
    elif change == "changed-binary-survey":
        path = publication / manifest["files"][survey]["path"]
        path.write_bytes(path.read_bytes()[::-1])
    elif change == "changed-binary-sidecar":
        path = replay / sidecar["path"]
        path.write_bytes(path.read_bytes()[::-1])
    elif change == "changed-loaded-object":
        next(environment.rglob("RouteOriginals.olean")).write_bytes(b"unselected module")
    elif change == "wrong-runner-source":
        runner_original = tmp_path / "foreign-runner.py"
        runner_original.write_bytes(b"unselected runner")

    output = tmp_path / "intake"
    options = {"selection_sha256": pin, "replay": replay, "publication": publication, "environment": environment,
               "runner_original": runner_original, "output": output}
    if diagnostic:
        with pytest.raises(VerificationError, match=diagnostic):
            transport.prepare_intake(signed, **options)
        assert not output.exists()
        return

    result = transport.prepare_intake(signed, **options)
    store = ContentStore(output / "store")
    assert (output / transport.SELECTION_NAME).read_bytes() == (signed / transport.SELECTION_NAME).read_bytes()
    assert result["ordered_geometry"] == manifest["ordered_geometry"] and result["supporting"] == manifest["supporting"]
    assert result["import_module_count"] == 1 and result["comparison_status"] == "SUPPORTED"
    assert store.get_attachment(sidecar["sha256"]) == store.get_attachment(survey).hex().encode("ascii")
    expected = set(manifest["files"]) | {sidecar["sha256"], result["report_sha256"], raw_digest(runner_original.read_bytes())}
    expected.update(report[role + "_sha256"] for role, _, _ in transport._REPLAY_FILES)
    expected.update(raw_digest(path.read_bytes()) for path in signed.iterdir() if path.name != transport.SELECTION_NAME)
    for entry in environment.rglob("*"):
        if entry.is_file():
            raw = entry.read_bytes()
            pin = raw_digest(raw)
            expected.add(pin)
            assert store.get_attachment(pin) == raw
    assert expected == result["attachments"].keys()
    assert all(len(store.get_attachment(pin)) == size for pin, size in result["attachments"].items())
    assert result["signatures_reauthenticated"] is result["scicert_intake_run"] is result["field_qualification_established"] is False


def test_topology_transport_preserves_the_retained_real_compiler_and_imports(tmp_path):
    replay_path = os.environ.get("GEOLEAN_TEST_RIVER_R03_TOPOLOGY_SIGNING_REPLAY")
    bundle_path = os.environ.get("GEOLEAN_TEST_RIVER_R03_TOPOLOGY_REPLAY_ENVIRONMENT")
    if replay_path is None or bundle_path is None:
        pytest.skip("Select the retained measured topology replay and its complete measured environment")
    replay, environment = Path(replay_path).resolve(strict=True), Path(bundle_path).resolve(strict=True) / "data"
    signed = tmp_path / "signed-test-return"
    pin, runner_original = _signed_return(signed, replay)
    output = tmp_path / "intake"
    result = transport.prepare_intake(signed, selection_sha256=pin, replay=replay,
                                      publication=replay.parent / "publication", environment=environment,
                                      runner_original=runner_original, output=output)
    import_data = decode((replay / "import-inventory.json").read_bytes(), runner.IMPORT_LIMITS)
    assert result["import_module_count"] == len(import_data["modules"]) > 1
    store = ContentStore(output / "store")
    for artifact in (import_data["compiler_sha256"], *(pin for row in import_data["modules"].values()
                                                       for pin in row.values())):
        assert raw_digest(store.get_attachment(artifact)) == artifact
    assert store.get_attachment(result["report_sha256"]) == (replay / "report.json").read_bytes()


@pytest.mark.parametrize("omit_native_import", [False, True])
def test_native_return_and_transport_bind_the_measured_checker(tmp_path, monkeypatch, omit_native_import):
    replay, publication, environment = _controlled_replay(
        tmp_path, monkeypatch, native=True, omit_native_import=omit_native_import,
    )
    signed = tmp_path / "signed-test-return"
    pin, runner_source = _signed_return(signed, replay)
    output = tmp_path / "intake"
    args = {"selection_sha256": pin, "replay": replay, "publication": publication, "environment": environment,
            "runner_original": runner_source, "output": output}
    if omit_native_import:
        with pytest.raises(VerificationError, match="IMPORTS"):
            transport.prepare_intake(signed, **args)
        assert not output.exists()
        return
    result = transport.prepare_intake(signed, **args)
    protocol = (replay / topology.SURVEY_PROTOCOL).read_bytes()
    assert result[topology.SURVEY_DESIGN] == decode(protocol)["survey_design_sha256"]
    assert ContentStore(output / "store").get_attachment(raw_digest(protocol)) == protocol
    assert result["import_module_count"] == 2
