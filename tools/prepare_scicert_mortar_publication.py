#!/usr/bin/env python3
"""Stage or replay the verifier-owned W42 proofs for one selected publication."""

import argparse
import os
from pathlib import Path
import re
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic, time
from xml.etree import ElementTree

from geolean.core.budget import Budget, Limits
from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_audit import audit
from geolean.core.lean_bridge import require_compiler_success, run_unmeasured
from geolean.core.proof_environment import MAX_MANIFEST, ProofEnvironment
from geolean.core.store import ContentStore
from geolean.core.w42_mortar_native import FORMAL_TASK, MANIFEST, prepare_publication


_CODE = "W42_NATIVE_MORTAR_HANDOFF"
_PREFIX = "scicert-w42-native-mortar-geolean-"
_METHODS = {"pressure": "GeoLean.FEM.ConservativeCellTransfer", "facets": "GeoLean.FEM.NativeRT0FacetSource"}
_ARGUMENTS = ["-j", "1", "--tstack=65536"]
_MODULE_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")


def _read(path, cap):
    require(path.resolve(strict=True) == path and path.is_file(), _CODE + "_ORIGINAL_PATH", str(path))
    with path.open("rb") as stream:
        raw = stream.read(cap + 1)
    require(0 < len(raw) <= cap, _CODE + "_LENGTH", str(path))
    return raw


def _installed_imports(environment, inventory, library_paths, diagnostic, method):
    modules = {}
    for line in diagnostic.splitlines():
        path = Path(line)
        matches = [path.relative_to(library) for library in library_paths if path.is_relative_to(library)]
        require(path.is_absolute() and path.suffix == ".olean" and len(matches) == 1,
                _CODE + "_IMPORT_PATH", line)
        relative = str(path.relative_to(environment.root))
        module = ".".join(matches[0].with_suffix("").parts)
        entry = inventory.get(relative, {})
        require(_MODULE_NAME.fullmatch(module) and module not in modules and entry.get("type") == "file",
                _CODE + "_IMPORT_PATH", line)
        modules[module] = {"path": relative, "bytes": entry["bytes"], "sha256": entry["sha256"]}
    require(method in modules and "Init" in modules, _CODE + "_IMPORT_METHOD", method)
    return canonical({"format": _PREFIX + "imports/1", "proof_environment_sha256": environment.identity,
                      "modules": modules})


def _run(command, *, cwd, env, budget):
    budget.tick()
    remaining = budget.limits.seconds - (monotonic() - budget.started)
    require(remaining > 0, "TIME_LIMIT")
    try:
        outcome = run_unmeasured(command, cwd=cwd, environment=env, timeout=remaining)
    except TimeoutExpired as error:
        raise VerificationError("TIME_LIMIT", "Selected proof compiler exceeded the budget") from error
    require_compiler_success(outcome.returncode, outcome.stdout + outcome.stderr, _CODE + "_COMPILER")
    return outcome


def _replay(environment, destination, sources, claims, store, *, budget):
    manifest = environment.manifest
    inventory = manifest["inventory"]
    root = environment.root
    compiler = root / manifest["compiler"]["relative_path"]
    project_lib = root / "project/.lake/build/lib/lean"
    packages = root / "project/.lake/packages"
    library_paths = [project_lib, root / "toolchain/lib/lean", *sorted(packages.glob("*/.lake/build/lib/lean"))]
    require(project_lib.is_dir() and compiler.is_file(), _CODE + "_ENVIRONMENT")
    env = {"PATH": os.pathsep.join((str(compiler.parent), "/usr/bin", "/bin")), "LANG": "C",
           "LEAN_SYSROOT": str(root / "toolchain"), "LEAN_PATH": os.pathsep.join(map(str, library_paths))}
    environment.verify(tick=budget.tick)
    version = _run([str(compiler), "--version"], cwd=destination, env=env, budget=budget)
    require(version.stdout.strip() == manifest["compiler"]["version"], _CODE + "_COMPILER_VERSION")
    proofs = {}
    for scope, source in sources.items():
        proof_source = destination / f"{scope}.lean"
        proof_object = proof_source.with_suffix(".olean")
        dependencies = _run([str(compiler), "--deps", proof_source.name], cwd=destination, env=env, budget=budget)
        imports = _installed_imports(environment, inventory, library_paths, dependencies.stdout, _METHODS[scope])
        started = int(time())
        result = _run([str(compiler), *_ARGUMENTS, "-o", proof_object.name, proof_source.name],
                      cwd=destination, env=env, budget=budget)
        finished = int(time())
        diagnostic = result.stdout + result.stderr
        observed = audit(diagnostic, claims[scope])
        require(started <= finished and all(item["passed"] for item in observed.values())
                and _read(proof_source, len(source)) == source, _CODE + "_AXIOMS", scope)
        proofs[scope] = {
            "command": ["lean", *_ARGUMENTS, "-o", "<proof-object>", "<proof-source>"],
            "exit_code": result.returncode,
            "started_at": started,
            "finished_at": finished,
            "proof_source_sha256": store.put_attachment(source),
            "proof_object_sha256": store.put_attachment(_read(proof_object, budget.limits.bytes)),
            "import_inventory_sha256": store.put_attachment(imports),
            "axiom_log_sha256": store.put_attachment(diagnostic.encode("utf-8")),
        }
    environment.verify(tick=budget.tick)
    compiler_raw = _read(compiler, budget.limits.bytes)
    compiler_pin = store.put_attachment(compiler_raw)
    require(inventory[manifest["compiler"]["relative_path"]]["sha256"] == compiler_pin, _CODE + "_COMPILER")
    return compiler_pin, proofs


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", required=True, type=Path)
    for role in ("publication", "selection", "checker"):
        parser.add_argument(f"--{role}-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--seconds", type=int, default=300)
    parser.add_argument("--proof-bundle", type=Path)
    parser.add_argument("--proof-environment-sha256")
    parser.add_argument("--geolean-revision")
    parser.add_argument("--origin-issuer")
    parser.add_argument("--review-issuer")
    args = parser.parse_args(argv)
    try:
        replay_args = (args.proof_bundle, args.proof_environment_sha256, args.geolean_revision,
                       args.origin_issuer, args.review_issuer)
        require(not any(replay_args) or all(replay_args), _CODE + "_REPLAY_SELECTION")
        if args.proof_bundle:
            require(re.fullmatch(r"[0-9a-f]{40}", args.geolean_revision) and args.origin_issuer != args.review_issuer,
                    _CODE + "_REPLAY_SELECTION")
        budget = Budget(Limits(seconds=args.seconds))
        publication = args.publication.absolute()
        require(publication.name == MANIFEST, _CODE + "_PUBLICATION_PATH")
        raw = _read(publication, min(budget.limits.bytes, 4 * 1024 * 1024))
        originals = publication.parent / "objects"
        require(originals.is_dir() and originals.resolve(strict=True) == originals, _CODE + "_ORIGINAL_PATH")
        manifest, sources = prepare_publication(
            raw, publication_sha256=args.publication_sha256, selection_sha256=args.selection_sha256,
            checker_sha256=args.checker_sha256,
            read=lambda pin, size: _read(originals / pin[7:], size), budget=budget,
        )
        require({path.name for path in originals.iterdir()} == {pin[7:] for pin in manifest["files"]},
                _CODE + "_ORIGINAL_INVENTORY")
        output = args.output.absolute()
        require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
        output.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".geolean-w42-", dir=output.parent) as temporary:
            staged = Path(temporary).resolve(strict=True) / "result"
            staged.mkdir()
            for role, source in sources.items():
                (staged / f"{role}.lean").write_bytes(source)
            result = {
                "format": "geolean-w42-mortar-preparation/1",
                "status": "OWNED_PROOF_SOURCES_PREPARED",
                "publication_sha256": args.publication_sha256,
                "publication_selection_sha256": args.selection_sha256,
                "checker_sha256": args.checker_sha256,
                "proof_declarations": manifest["proof_declarations"],
                "proof_sources": {role: raw_digest(source) for role, source in sources.items()},
            }
            if args.proof_bundle:
                bundle = args.proof_bundle.resolve(strict=True)
                environment = ProofEnvironment(bundle / "data", bundle / "manifest.json", args.proof_environment_sha256)
                store = ContentStore(staged / "store")
                store.put_attachment(_read(bundle / "manifest.json", MAX_MANIFEST))
                compiler_pin, proofs = _replay(environment, staged, sources, manifest["proof_declarations"],
                                               store, budget=budget)
                context = {key: result[key] for key in ("publication_sha256", "publication_selection_sha256",
                                                        "checker_sha256", "proof_declarations")}
                context.update(geolean_revision=args.geolean_revision, proof_environment_sha256=environment.identity,
                               publication_roles=manifest["roles"])
                handoff = canonical({
                    "format": _PREFIX + "handoff/1", "task_id": FORMAL_TASK, "context": context,
                    "origin_issuer": args.origin_issuer, "review_issuer": args.review_issuer,
                    "compiler_sha256": compiler_pin, "proofs": proofs,
                })
                handoff_pin = store.put_attachment(handoff)
                (staged / "handoff.json").write_bytes(handoff)
                (staged / "origin-statement.json").write_bytes(canonical({
                    "format": _PREFIX + "origin/1", "handoff_sha256": handoff_pin,
                    "publication_sha256": args.publication_sha256,
                }))
                result.update(status="CHECKED_UNSIGNED_REPLAY", handoff_sha256=handoff_pin)
            (staged / "preparation.json").write_bytes(canonical(result))
            require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
            staged.rename(output)
        print(raw_digest(canonical(result)))
    except (ArithmeticError, ElementTree.ParseError, KeyError, OSError, TypeError, ValueError,
            VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
