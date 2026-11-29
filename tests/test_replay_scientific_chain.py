import json
from types import SimpleNamespace

import pytest

from geolean.core.codec import canonical, raw_digest
from geolean.core.owned_library import retain_library
from geolean.core.store import ContentStore
from tools import replay_scientific_chain


@pytest.mark.parametrize("retain_imports", [False, True])
def test_replay_publication_retains_imports_only_when_requested(tmp_path, monkeypatch, retain_imports):
    module = "GeoLean.Example"
    sources = tmp_path / "methods"
    objects = tmp_path / "objects"
    source_path = sources / "GeoLean/Example.lean"
    object_path = objects / "GeoLean/Example.olean"
    method_source, method_object = b"def selected := 1\n", b"compiled method"
    for path, raw in ((source_path, method_source), (object_path, method_object)):
        path.parent.mkdir(parents=True)
        path.write_bytes(raw)
    source_pin, object_pin = raw_digest(method_source), raw_digest(method_object)
    metadata = {
        "binding": {"modules": [module], "sources": {module: source_pin}},
        "objects": {module: {"bytes": len(method_object), "sha256": object_pin}},
    }
    manifest = canonical(metadata)
    manifest_pin = raw_digest(manifest)
    cohort = SimpleNamespace(_root=objects, _metadata=metadata, receipt={"manifest_sha256": manifest_pin})
    destination = tmp_path / "published"
    result = {"refused": False, "report": {"status": "OPEN"}, "report_sha256": raw_digest(b"report")}

    def install(*_paths, artifact_directory, **_options):
        return SimpleNamespace(sources=sources, artifact_directory=artifact_directory, compiler_measurements=[])

    def replay(_source, _request, _physics, _attachments, _expected, installation, proof, *, budget, refusal):
        assert not refusal and not destination.exists()
        assert installation.artifact_directory == (proof.parent / "imports" if retain_imports else None)
        proof.write_bytes(b"proof source")
        proof.with_suffix(".olean").write_bytes(b"proof object")
        if retain_imports:
            retain_library(installation, cohort, ContentStore(installation.artifact_directory), budget)
        return result

    args = ["replay_scientific_chain.py", "--bundle", str(tmp_path / "bundle"),
            "--environment-sha256", raw_digest(b"environment"), "--destination", str(destination)]
    for role in ("source", "request", "physics"):
        path = tmp_path / f"{role}.json"
        raw = b"{}"
        path.write_bytes(raw)
        args.extend((f"--{role}", str(path), f"--{role}-sha256", raw_digest(raw)))
    if retain_imports:
        args.append("--retain-imports")
    monkeypatch.setattr(replay_scientific_chain, "LeanInstallation", install)
    monkeypatch.setattr(replay_scientific_chain.native, "replay", replay)
    monkeypatch.setattr("sys.argv", args)

    replay_scientific_chain.main()

    assert json.loads((destination / "receipt.json").read_bytes()) == result
    assert (destination / "Proof.lean").read_bytes() == b"proof source"
    assert (destination / "Proof.olean").read_bytes() == b"proof object"
    assert not list(tmp_path.glob(".geolean-scientific-chain-*"))
    imports = destination / "imports"
    assert imports.is_dir() == retain_imports
    if retain_imports:
        store = ContentStore(imports)
        assert store.get_attachment(source_pin) == method_source
        assert store.get_attachment(object_pin) == method_object
        assert store.get_attachment(manifest_pin) == manifest
