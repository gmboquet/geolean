"""Verify a locally selected proof-library release preparation."""

import argparse
import base64
import json
from pathlib import Path
import stat
import sys
import tomllib
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.budget import Budget, Limits
from geolean.core.codec import canonical, decode, digest, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.identity import CONFIGURATION
from geolean.core.lean_audit import audit
from geolean.core.lean_imports import MAX_SOURCE_BYTES, source_imports
from geolean.core.owned_library import (
    HASH, METADATA_LIMITS, ordered_imports, read_approved, read_approved_catalog,
)


REQUEST = "geolean-proof-library-release-request/1"
RESULT = "geolean-proof-library-release-preflight/1"
ROOTS = ("GeoLean", "GeoLeanExamples")
NOTICES = (
    "LICENSE", "LICENSES/mathlib-Apache-2.0.txt", "LICENSES/physlib-Apache-2.0.txt",
    "LICENSES/scilean-Apache-2.0.txt",
)


def _exact(value, keys, code):
    require(type(value) is dict and value.keys() == set(keys), code)
    return value


def _path_bytes(root, name):
    file = root / name
    require(file.is_file() and stat.S_ISREG(file.lstat().st_mode) and file.resolve().is_relative_to(root),
            "PROOF_LIBRARY_RELEASE_SOURCE", name)
    with file.open("rb") as stream:
        raw = stream.read(MAX_SOURCE_BYTES + 1)
    require(len(raw) <= MAX_SOURCE_BYTES, "RESOURCE_LIMIT", name)
    return raw


def _lake_targets(project, expected):
    try:
        body = tomllib.loads(_path_bytes(project, "lakefile.toml").decode("utf-8"))
    except (ValueError, UnicodeError) as error:
        raise VerificationError("PROOF_LIBRARY_RELEASE_PROJECT", "Invalid Lake configuration") from error
    names = body.get("lean_lib")
    require(type(names) is list and all(type(row) is dict for row in names), "PROOF_LIBRARY_RELEASE_TARGETS")
    actual = {
        "package": body.get("name"), "version": body.get("version"), "default_targets": body.get("defaultTargets"),
        "targets": [{"name": row.get("name"), "src_dir": row.get("srcDir")} for row in names],
    }
    require(actual == expected and actual["package"] == "geolean" and actual["default_targets"] == ["GeoLean"]
            and actual["targets"] == [{"name": name, "src_dir": "lean"} for name in ROOTS],
            "PROOF_LIBRARY_RELEASE_TARGETS")
    return actual


def target_inventory(project, budget):
    """Read both declared module closures and the direct external names they use."""
    entries = {}
    external = set()

    def visit(name, active, reached):
        budget.tick()
        require(name not in active, "PROOF_LIBRARY_RELEASE_IMPORT_CYCLE", name)
        if name in reached:
            return
        if name.partition(".")[0] not in ROOTS:
            external.add(name)
            return
        active.add(name)
        relative = "lean/" + name.replace(".", "/") + ".lean"
        if name not in entries:
            raw = _path_bytes(project, relative)
            entries[name] = {"path": relative, "sha256": raw_digest(raw), "imports": list(source_imports(raw))}
        for child in entries[name]["imports"]:
            visit(child, active, reached)
        active.remove(name)
        reached.add(name)

    targets = {}
    for name in ROOTS:
        selected = set()
        visit(name, set(), selected)
        targets[name] = sorted(selected)
    return {"targets": targets, "modules": entries, "external_import_names": sorted(external)}


def _checker(project):
    sources = [
        *(p.relative_to(project).as_posix() for p in (project / "geolean").rglob("*.py")),
        *(p.relative_to(project).as_posix() for p in (project / "lean").rglob("*.lean")),
        *CONFIGURATION,
    ]
    pins = {name: raw_digest(_path_bytes(project, name)) for name in sources}
    config = {name: pins[name] for name in CONFIGURATION}
    return {"build": digest(pins), "registry": digest(config)}, config


def _catalog_receipt(project, catalog, selected, entrypoint, identity, inventory, budget):
    _exact(selected, ("catalog_sha256", "manifest_sha256", "environment_sha256", "compiler_sha256",
                      "process_command", "modules", "method_audits"), "PROOF_LIBRARY_RELEASE_CATALOG")
    _exact(entrypoint, ("module", "declaration", "target"), "PROOF_LIBRARY_RELEASE_ENTRYPOINT")
    modules, methods = selected["modules"], selected["method_audits"]
    require(type(modules) is list and type(methods) is list, "PROOF_LIBRARY_RELEASE_CATALOG")
    require(all(type(name) is str and name in inventory["modules"] for name in modules),
            "PROOF_LIBRARY_RELEASE_ENTRYPOINT")
    require(entrypoint["target"] == "GeoLean" and entrypoint["module"] in modules
            and entrypoint["module"] in inventory["targets"]["GeoLean"] and methods == [entrypoint["declaration"]],
            "PROOF_LIBRARY_RELEASE_ENTRYPOINT")
    require(list(ordered_imports(SimpleNamespace(sources=project / "lean"), modules, budget)) == modules,
            "PROOF_LIBRARY_RELEASE_CATALOG")
    for role in ("catalog_sha256", "manifest_sha256", "environment_sha256", "compiler_sha256"):
        require(type(selected[role]) is str and HASH.fullmatch(selected[role]), "PROOF_LIBRARY_RELEASE_CATALOG")
    binding = {
        "checker_build": identity["build"], "registry": identity["registry"],
        "base_environment": selected["environment_sha256"], "compiler_sha256": selected["compiler_sha256"],
        "process_command": selected["process_command"], "modules": modules, "method_audits": methods,
        "sources": {name: inventory["modules"][name]["sha256"] for name in modules},
    }
    binding_pin = raw_digest(canonical(binding, METADATA_LIMITS))
    root, entries = read_approved_catalog(catalog, selected["catalog_sha256"])
    require(entries.get(binding_pin) == selected["manifest_sha256"], "PROOF_LIBRARY_RELEASE_CATALOG")
    manifest_pin = selected["manifest_sha256"]
    original = read_approved(root / manifest_pin.removeprefix("sha256:"), manifest_pin, binding, budget)
    logs = "\n".join(base64.b64decode(row["diagnostics_b64"]).decode("utf-8") for row in original["compilations"])
    named = audit(logs, methods)
    require(all(row["printed"] and row["passed"] for row in named.values()), "METHOD_AXIOM_POLICY")
    return {"binding_sha256": binding_pin, "manifest_sha256": manifest_pin, "catalog_sha256": selected["catalog_sha256"],
            "objects": original["objects"], "named_axiom_audit": named}


def verify_release(project, selection, expected_selection, catalog):
    """Verify exact originals and documented method audit before release replay."""
    require(type(expected_selection) is str and HASH.fullmatch(expected_selection)
            and raw_digest(selection) == expected_selection, "PROOF_LIBRARY_RELEASE_SELECTION")
    settings = _exact(decode(selection), ("format", "lake", "project_configuration", "checker", "inventory_sha256",
                      "notices", "catalog_scope", "entrypoint"), "PROOF_LIBRARY_RELEASE_SELECTION")
    require(settings["format"] == REQUEST, "PROOF_LIBRARY_RELEASE_SELECTION")
    project = Path(project).resolve()
    targets = _lake_targets(project, settings["lake"])
    identity, config = _checker(project)
    require(config == settings["project_configuration"] and identity == settings["checker"],
            "PROOF_LIBRARY_RELEASE_CANDIDATE")
    budget = Budget(Limits(seconds=180))
    inventory = target_inventory(project, budget)
    inventory_pin = raw_digest(canonical(inventory, METADATA_LIMITS))
    require(inventory_pin == settings["inventory_sha256"], "PROOF_LIBRARY_RELEASE_IMPORT_INVENTORY")
    notices = {name: raw_digest(_path_bytes(project, name)) for name in NOTICES}
    require(notices == settings["notices"], "PROOF_LIBRARY_RELEASE_NOTICES")
    library = _catalog_receipt(project, catalog, settings["catalog_scope"], settings["entrypoint"],
                               identity, inventory, budget)
    return {"format": RESULT, "status": "PREPARATION_VERIFIED", "selection_sha256": expected_selection,
            "lake": targets, "checker": identity, "project_configuration": config,
            "inventory_sha256": inventory_pin, "target_inventory": inventory, "notices": notices,
            "entrypoint": settings["entrypoint"], "catalogue": library,
            "release_publication_status": "AWAITING_APPROVED_PLATFORM_REPLAYS"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--selection", type=Path, required=True)
    parser.add_argument("--expected-selection", required=True)
    parser.add_argument("--catalog", type=Path, required=True)
    args = parser.parse_args()
    try:
        with args.selection.open("rb") as stream:
            selection = stream.read(Limits().bytes + 1)
        outcome = verify_release(args.project, selection, args.expected_selection, args.catalog)
    except VerificationError as error:
        print(json.dumps(error.diagnostic(), sort_keys=True))
        return 1
    print(json.dumps(outcome, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
