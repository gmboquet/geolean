"""Stage a Time–Geology replay request from the selected SciCert v2 originals."""

import argparse
from contextlib import suppress
from pathlib import Path
from tempfile import TemporaryDirectory

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_imports import source_imports
from geolean.core.proof_environment import MAX_MANIFEST, load_manifest, safe_path
from tools import replay_scicert_time_geology_publication as replay
from tools.approved_publication_replay import IMPORT_LIMITS, _approved_imports


FORMAL_MANIFEST = "time-geology-geolean-inputs.json"
UPSTREAM_SELECTION = "geolean-time-geology-upstream-selection/1"
REQUEST_FILE = "request.json"
_CODE = "TIME_GEOLOGY_REQUEST_PREPARATION"
_COMPILER = "toolchain/bin/lean"
_PROFILE = replay._PROFILES[replay.REQUEST_V2]


def _pinned(path, pin, limit=replay._META.bytes):
    require(replay._pin(pin), _CODE + "_PIN")
    path = Path(path)
    return replay._load(path.parent.resolve(strict=True) / path.name, pin=pin, limit=limit, code=_CODE)


def _index(value, *, pinned=None):
    ref = replay._fields(value, ("path", "sha256", "bytes"), _CODE + "_INVENTORY")
    pin, size = ref["sha256"], ref["bytes"]
    require(replay._pin(pin) and (pinned is None or pin == pinned) and ref["path"] == "objects/" + pin[7:]
            and type(size) is int and 0 < size <= replay._META.bytes, _CODE + "_INVENTORY")
    return ref


def _contains(value, digest):
    if type(value) is dict:
        return digest in value or any(_contains(item, digest) for item in value.values())
    if type(value) is list:
        return any(_contains(item, digest) for item in value)
    return value == digest


def _upstream(path, pin, context, *, stage):
    code = _CODE + "_UPSTREAM"
    document = replay._fields(replay._json(_pinned(path, pin), code),
                              ("format", "candidate", "publication_sha256", "upstream"), code)
    require(document["format"] == UPSTREAM_SELECTION
            and all(document[role] == context[role] for role in ("candidate", "publication_sha256")), code)
    selection = replay._fields(document["upstream"], replay.UPSTREAM, code)
    original_dir = Path(path).parent.resolve(strict=True)
    artifacts, roots, seen = {}, {}, {pin, context["publication_sha256"]}
    for task in replay.UPSTREAM:
        roles = replay._fields(selection[task], replay._UPSTREAM_PINS, code)
        contents = {}
        artifacts[task], roots[task] = {}, {}
        for role, ref in roles.items():
            ref = replay._fields(ref, ("path", "sha256"), code)
            original = original_dir / safe_path(ref["path"])
            digest = ref["sha256"]
            require(replay._pin(digest) and digest not in seen and original.resolve(strict=True) == original, code)
            seen.add(digest)
            contents[role] = _pinned(original, digest, replay._MAX_ORIGINAL)
            roots[task][role] = digest
            artifacts[task][role] = _put(stage, f"upstream/{task}/{role}", contents[role])
        handoff = decode(contents["handoff_sha256"], replay._META)
        require(type(handoff) is dict and handoff.get("task", handoff.get("task_id")) == task + "-HANDOFF"
                and _contains(handoff, roots[task]["proof_root_sha256"]), code, task)
    return roots, artifacts


def _formal(path, pin, publication, *, stage):
    code = _CODE + "_FORMAL_INPUTS"
    manifest = replay._fields(replay._json(_pinned(path, pin), code), (
        "format", "status", "task_id", "context", "expected_claims", "fixture_sha256", "required_upstream_tasks",
        "files", "geolean_handoff_bound", "field_qualification_established",
    ), code)
    require(Path(path).name == FORMAL_MANIFEST and (manifest["format"], manifest["status"], manifest["task_id"]) ==
            (replay.PREFIX + "-original-inputs/2", "ORIGINAL_CLAIMS_PREPARED", replay.TASK)
            and manifest["required_upstream_tasks"] == list(replay.UPSTREAM)
            and manifest["geolean_handoff_bound"] is manifest["field_qualification_established"] is False, code)
    context = replay._fields(manifest["context"], replay._CONTEXT, code)
    require(context["publication_sha256"] == publication, code)
    claims = replay._fields(manifest["expected_claims"], _PROFILE.declarations, code)
    roles = {
        "endpoint-report.json": context["endpoint_report_sha256"], "regime-root.json": context["regime_root_sha256"],
        "fixture.json": manifest["fixture_sha256"],
        **{f"statements/{role}": replay._fields(claim, ("declaration", "statement_sha256"), code)["statement_sha256"]
           for role, claim in claims.items()},
    }
    require(all(map(replay._pin, roles.values())) and len(roles) == len(set(roles.values())), code)
    inventory = replay._fields(manifest["files"], roles.values(), code)
    originals = Path(path).parent.resolve(strict=True)
    refs, premises = {}, {}
    for name, digest in roles.items():
        ref = _index(inventory[digest], pinned=digest)
        original = originals / ref["path"]
        require(original.resolve(strict=True) == original, code)
        raw = _pinned(original, digest, ref["bytes"])
        require(len(raw) == ref["bytes"], code)
        refs[name] = _put(stage, name, raw)
        if name.startswith("statements/"):
            premises[name.removeprefix("statements/")] = replay._json(raw, code)["remaining_premises"]
    return context, claims, refs, premises


def _publication(path, context, *, stage):
    code = _CODE + "_PUBLICATION"
    pin, proof_request_pin = context["publication_sha256"], context["proof_request_sha256"]
    raw = _pinned(path, pin)
    manifest = replay._json(raw, code)
    directory = Path(path).parent.resolve(strict=True)
    require(Path(path).name == replay.MANIFEST and manifest["proof_request_sha256"] == proof_request_pin, code)
    replay._published_scope(manifest, context)
    originals = _PROFILE.render(directory, pin)
    source = originals.pop("Proof.lean")
    publication = _put(stage, "publication/" + replay.MANIFEST, raw)
    for digest, original in {raw_digest(data): data for data in originals.values()}.items():
        ref = _index(manifest["files"][digest], pinned=digest)
        require(ref["bytes"] == len(original), code)
        _put(stage, "publication/" + ref["path"], original)
    proof = "publication/objects/" + proof_request_pin[7:]
    require((stage / proof).is_file(), code)
    return publication, {"path": proof, "sha256": proof_request_pin}, source


def _put(root, name, data):
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
    return {"path": name, "sha256": raw_digest(data)}


def prepare(*, publication, publication_sha256, formal_inputs, formal_inputs_sha256, proof_environment,
            environment_manifest, environment_manifest_sha256, import_inventory, import_inventory_sha256,
            upstream_selection, upstream_selection_sha256, geolean_revision, output):
    """Verify and stage only selected proof inputs. A separate command observes replay."""
    output = Path(output)
    output = output.parent.resolve(strict=True) / output.name
    environment = Path(proof_environment).resolve(strict=True)
    require(not output.exists() and not output.is_symlink() and not output.is_relative_to(environment),
            _CODE + "_OUTPUT")
    with TemporaryDirectory(prefix=".time-geology-inputs-", dir=output.parent) as scratch:
        stage = Path(scratch) / "inputs"
        stage.mkdir(mode=0o700)
        context, claims, formal, premises = _formal(formal_inputs, formal_inputs_sha256, publication_sha256, stage=stage)
        pub, proof, generated = _publication(publication, context, stage=stage)
        upstream, upstream_files = _upstream(upstream_selection, upstream_selection_sha256, context, stage=stage)
        env_raw = _pinned(environment_manifest, environment_manifest_sha256, MAX_MANIFEST)
        imports_raw = _pinned(import_inventory, import_inventory_sha256, IMPORT_LIMITS.bytes)
        env_ref = _put(stage, "proof-environment.json", env_raw)
        imports_ref = _put(stage, "import-inventory.json", imports_raw)
        manifest = load_manifest(stage / env_ref["path"], env_ref["sha256"])
        compiler_pin = manifest["inventory"][_COMPILER]["sha256"]
        modules = _approved_imports({
            "compiler_sha256": compiler_pin, "proof_environment": env_ref, "import_inventory": imports_ref,
        }, stage / imports_ref["path"], manifest, _PROFILE.imports_format, _CODE)
        require({name for name in source_imports(generated) if name.startswith("GeoLean.")} <= modules.keys(),
                _CODE + "_IMPORT_ROSTER")
        request = {
            "format": replay.REQUEST_V2, "task_id": replay.TASK, "context": context,
            "geolean_revision": geolean_revision, "compiler_sha256": compiler_pin,
            "proof_environment_sha256": env_ref["sha256"], "import_inventory_sha256": imports_ref["sha256"],
            "claims": claims, "upstream": upstream, "remaining_premises": premises,
            "inputs": {"publication": pub, "proof_request": proof, "endpoint_report": formal["endpoint-report.json"],
                       "regime_root": formal["regime-root.json"], "fixture": formal["fixture.json"],
                       "proof_environment": env_ref, "import_inventory": imports_ref},
            "compiler": {"path": _COMPILER, "sha256": compiler_pin},
            "statements": {role: formal[f"statements/{role}"] for role in claims}, "upstream_artifacts": upstream_files,
        }
        raw = canonical(request, replay._META)
        replay._stage_inputs(stage, replay._request(raw), environment)
        ref = _put(stage, REQUEST_FILE, raw)
        output.mkdir(mode=0o700)
        try:
            stage.rename(output)
        except OSError:
            with suppress(OSError):
                output.rmdir()
            raise
    return {"status": "REPLAY_INPUTS_PREPARED", "request_sha256": ref["sha256"], "formal_replay_observed": False}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("publication", "formal-inputs", "environment-manifest", "import-inventory", "upstream-selection"):
        parser.add_argument("--" + role, type=Path, required=True)
        parser.add_argument("--" + role + "-sha256", required=True)
    parser.add_argument("--proof-environment", type=Path, required=True)
    parser.add_argument("--geolean-revision", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        report = prepare(**vars(args))
    except (OSError, ValueError, VerificationError, KeyError, TypeError) as error:
        parser.exit(2, f"{error}\n")
    print(canonical(report, replay._META).decode("ascii"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
