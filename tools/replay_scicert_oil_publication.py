#!/usr/bin/env python3
"""Re-stage and replay a host-selected original Oil proof in a measured Lean environment."""

import argparse
from collections import Counter
import os
from pathlib import Path
import re
from selectors import DefaultSelector, EVENT_READ
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from geolean.core import proof_environment
from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_audit import audit
from geolean.core.lean_bridge import CHECKER_STACK_KIB, require_compiler_success
from geolean.core.lean_imports import source_imports
from tools import (
    prepare_scicert_oil_r01_publication as r01,
    prepare_scicert_oil_r02_publication as r02,
    prepare_scicert_oil_r03_publication as r03,
    prepare_scicert_oil_r04_publication as r04,
)
from tools.formal_review import NAME as MODULE_NAME, OBSERVATION_COMMANDS, observation_rows
from tools.oil_publication_archive import _package


REQUEST_FORMAT = "scicert-oil-geolean-original-replay-request/1"
REPORT_FORMAT = "geolean-oil-original-consumer-replay/1"
_REGIMES = {"R01": r01, "R02": r02, "R03": r03, "R04": r04}
_MANIFEST_READERS = {"R01": r01._read_manifest, "R02": r02._read_manifest, "R03": r03._manifest, "R04": r04._manifest}
_REQUEST_PINS = ("request_sha256", "candidate_sha256", "selection_sha256", "compiler_sha256", "proof_source_sha256")
_REFS = ("publication", "preparation", "proof_environment", "import_inventory")
_CODE = "OIL_ORIGINAL_CONSUMER_REPLAY"
_META = Limits(bytes=65_536, depth=16, nodes=8192)
_IMPORTS = Limits(bytes=2 * 1024 * 1024, depth=12, nodes=30_000)
_MAX_PROOF = 64 * 1024 * 1024
_MAX_LOG = 2 * 1024 * 1024
_TIMEOUT = 300


def _read(path, maximum):
    code = _CODE + "_ORIGINAL"
    require(path.resolve(strict=True) == path and path.is_file(), code, str(path))
    with path.open("rb") as stream:
        raw = stream.read(maximum + 1)
    require(0 < len(raw) <= maximum, code, str(path))
    return raw


def _reference(ref, directory):
    r02._fields(ref, ("path", "sha256"), _CODE + "_REFERENCE")
    require(r02._pin(ref["sha256"]), _CODE + "_REFERENCE")
    return directory / proof_environment.safe_path(ref["path"])


def _selected(request_path):
    raw = _read(request_path, _META.bytes)
    selected = r02._fields(decode(raw, _META), (
        "format", "task_id", "regime", *_REFS, *_REQUEST_PINS, "audit_declarations",
    ), _CODE + "_REQUEST")
    regime = selected["regime"]
    require(raw == canonical(selected, _META) and selected["format"] == REQUEST_FORMAT
            and type(regime) is str and regime in _REGIMES
            and selected["task_id"] == f"GL-PILOT-OIL-{regime}-HANDOFF"
            and selected["audit_declarations"] == list(_REGIMES[regime].DECLARATIONS)
            and all(r02._pin(selected[role]) for role in _REQUEST_PINS), _CODE + "_REQUEST")
    paths = {role: _reference(selected[role], request_path.parent) for role in _REFS}
    pins = [selected[role]["sha256"] for role in _REFS]
    require(len({str(path).casefold() for path in paths.values()}) == len(paths)
            and len(set(pins + [selected[role] for role in _REQUEST_PINS])) == len(pins) + len(_REQUEST_PINS),
            _CODE + "_ALIAS")
    require(paths["publication"].resolve(strict=True) == paths["publication"]
            and paths["publication"].name == _REGIMES[regime].MANIFEST, _CODE + "_REFERENCE")
    return raw, selected, paths


def _regenerate(selected, paths, stage):
    driver = _REGIMES[selected["regime"]]
    preparation = _read(paths["preparation"], _META.bytes)
    require(raw_digest(preparation) == selected["preparation"]["sha256"], _CODE + "_PREPARATION")
    pins = (selected["publication"]["sha256"], *(selected[role] for role in _REQUEST_PINS[:3]))
    with _package(paths["publication"], pins, name=driver.MANIFEST, read_manifest=_MANIFEST_READERS[selected["regime"]],
                  limit=_META.bytes, diagnostic=_CODE) as (raw, original):
        report, source, materials = driver.prepare(
            raw, expected_publication=pins[0], expected_request=pins[1], expected_candidate=pins[2],
            expected_selection=pins[3], original=original,
        )
    require(preparation == canonical(report, _META) and raw_digest(source) == selected["proof_source_sha256"],
            _CODE + "_PREPARATION")
    for pin, data in materials.items():
        target = stage / r02._object_path(pin)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    path = stage / driver.PROOF_SOURCE
    path.write_bytes(source)
    return path, source


def _approved_imports(selected, path, environment):
    code = _CODE + "_IMPORTS"
    raw = _read(path, _IMPORTS.bytes)
    require(raw_digest(raw) == selected["import_inventory"]["sha256"], code)
    data = r02._fields(decode(raw, _IMPORTS),
                      ("format", "proof_environment_sha256", "compiler_sha256", "modules"), code)
    modules = data["modules"]
    require(raw == canonical(data, _IMPORTS)
            and data["format"] == f"scicert-oil-{selected['regime'].lower()}-geolean-imports/1"
            and data["proof_environment_sha256"] == selected["proof_environment"]["sha256"]
            and data["compiler_sha256"] == selected["compiler_sha256"]
            and type(modules) is dict and 0 < len(modules) <= 1024, code)
    inventory = environment["inventory"]
    for name, entry in modules.items():
        require(MODULE_NAME.fullmatch(name) and name.startswith("GeoLean."), code, name)
        r02._fields(entry, ("source_sha256", "object_sha256"), code)
        stem = name.replace(".", "/")
        for folder, suffix, role in (
            ("project/lean", ".lean", "source_sha256"),
            ("project/.lake/build/lib/lean", ".olean", "object_sha256"),
        ):
            artifact = inventory.get(f"{folder}/{stem}{suffix}", {})
            require(r02._pin(entry[role]) and artifact.get("type") == "file"
                    and artifact["sha256"] == entry[role] and artifact["bytes"] > 0, code, name)
    return modules


def _run(command, *, stage, environment, deadline):
    code = _CODE + "_COMPILER"
    with subprocess.Popen(command, cwd=stage, env=environment, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT) as child, DefaultSelector() as selector:
        try:
            selector.register(child.stdout, EVENT_READ)
            output = bytearray()
            while True:
                remaining = deadline - monotonic()
                require(remaining > 0 and selector.select(remaining), code + "_TIMEOUT")
                block = os.read(child.stdout.fileno(), min(65_536, _MAX_LOG + 1 - len(output)))
                if not block:
                    break
                output += block
                require(len(output) <= _MAX_LOG, code + "_OUTPUT_LIMIT")
            returncode = child.wait(timeout=max(0, deadline - monotonic()))
        except BaseException:
            # Keep Lean in the caller group so a host timeout stops both processes.
            child.kill()
            child.wait()
            raise
    raw = bytes(output)
    require_compiler_success(returncode, raw.decode("utf-8", errors="replace"), code)
    return raw


def _observe_imports(path, root, approved, modules, libraries, compiler, *, environment, deadline):
    """Observe the exact GeoLean closure of the freshly compiled input."""
    stage = path.parent
    probe = stage / "ObserveOilImports.lean"
    probe.write_text(f"import {path.stem}\nimport Lean\n{OBSERVATION_COMMANDS}\n#reviewImports\n", encoding="utf-8")
    observed = _run([str(compiler), "-j", "1", "--tstack=" + str(CHECKER_STACK_KIB), "./" + probe.name], stage=stage,
                    environment={**environment, "LEAN_PATH": str(stage) + os.pathsep + environment["LEAN_PATH"]},
                    deadline=deadline)
    rows, _ = observation_rows(observed.decode("utf-8"))
    own = set()
    code = _CODE + "_IMPORT_PATH"
    require(rows.get(path.stem, {}).get("object") == str(path.with_suffix(".olean")), code)
    for name, row in rows.items():
        if name == path.stem:
            continue
        require(MODULE_NAME.fullmatch(name), code, name)
        loaded = Path(row["object"])
        choices = [library / Path(*name.split(".")).with_suffix(".olean") for library in libraries]
        require(loaded in choices and loaded.is_relative_to(root) and loaded.resolve(strict=True) == loaded, code, name)
        relative = loaded.relative_to(root).as_posix()
        entry = approved.get(relative, {})
        require(entry.get("type") == "file", code, name)
        if name.startswith("GeoLean."):
            require(loaded == choices[0] and name in modules and modules[name]["object_sha256"] == entry["sha256"],
                    code, name)
            own.add(name)
    require(own == modules.keys(), _CODE + "_IMPORT_ROSTER")


def _compile(selected, paths, environment_root, path, source, *, deadline):
    code = _CODE + "_ENVIRONMENT"
    environment = proof_environment.ProofEnvironment(
        environment_root, paths["proof_environment"], selected["proof_environment"]["sha256"],
    )
    root, approved = environment.root, environment.manifest
    require(not path.is_relative_to(root), code)
    compiler_name = approved["compiler"]["relative_path"]
    compiler = root / compiler_name
    require(approved["inventory"][compiler_name]["sha256"] == selected["compiler_sha256"], code)
    modules = _approved_imports(selected, paths["import_inventory"], approved)
    require({name for name in source_imports(source) if name.startswith("GeoLean.")} <= modules.keys(),
            _CODE + "_IMPORT_ROSTER")
    project_lib = root / "project/.lake/build/lib/lean"
    libraries = (project_lib, root / "toolchain/lib/lean",
                 *sorted((root / "project/.lake/packages").glob("*/.lake/build/lib/lean")))
    settings = {
        "PATH": str(compiler.parent) + os.pathsep + os.defpath, "LANG": "C", "LC_ALL": "C",
        "LEAN_SYSROOT": str(root / "toolchain"), "LEAN_PATH": os.pathsep.join(map(str, libraries)),
    }

    def tick():
        require(monotonic() < deadline, _CODE + "_TIMEOUT")

    environment.verify(tick=tick)
    stage = path.parent
    version = _run([str(compiler), "--version"], stage=stage, environment=settings, deadline=deadline)
    require(version.decode("utf-8").strip() == approved["compiler"]["version"], code + "_VERSION")
    obj = path.with_suffix(".olean")
    log = _run([str(compiler), "-j", "1", "--tstack=" + str(CHECKER_STACK_KIB), "-o", obj.name, "./" + path.name],
               stage=stage, environment=settings, deadline=deadline)
    names = selected["audit_declarations"]
    diagnostics = log.decode("utf-8")
    reports = Counter(re.findall(r"^'(\S+)' (?:depends on axioms: |does not depend on any axioms)", diagnostics, re.M))
    require(reports == Counter(names) and all(row["passed"] for row in audit(diagnostics, names).values()),
            _CODE + "_AXIOMS")
    proof_object = _read(obj, _MAX_PROOF)
    _observe_imports(path, root, approved["inventory"], modules, libraries, compiler,
                     environment=settings, deadline=deadline)
    environment.verify(tick=tick)
    require(_read(path, _MAX_PROOF) == source and _read(obj, _MAX_PROOF) == proof_object, _CODE + "_PROOF_CHANGED")
    return proof_object, log


def replay(request, output_directory, proof_environment_root):
    deadline = monotonic() + _TIMEOUT
    request, output_directory = request.absolute(), output_directory.absolute()
    code = _CODE + "_OUTPUT"
    require(output_directory.resolve() == output_directory
            and not output_directory.is_relative_to(proof_environment_root.resolve(strict=True))
            and (not output_directory.exists()
                 or (output_directory.is_dir() and not any(output_directory.iterdir()))), code)
    raw, selected, paths = _selected(request)
    with TemporaryDirectory(prefix=".geolean-oil-replay-", dir=output_directory.parent) as temporary:
        stage, delivery = Path(temporary) / "inputs", Path(temporary) / "delivery"
        stage.mkdir()
        delivery.mkdir()
        path, source = _regenerate(selected, paths, stage)
        obj, log = _compile(selected, paths, proof_environment_root, path, source, deadline=deadline)
        require(_read(request, _META.bytes) == raw, _CODE + "_REQUEST_CHANGED")
        for name, content in (("proof.lean", source), ("proof.olean", obj), ("axioms.log", log)):
            (delivery / name).write_bytes(content)
        report = {
            "format": REPORT_FORMAT, "status": "COMPLETED", "task_id": selected["task_id"],
            "request_sha256": raw_digest(raw), "exit_code": 0, "proof_source_sha256": raw_digest(source),
            "proof_object_sha256": raw_digest(obj), "axiom_log_sha256": raw_digest(log),
        }
        (delivery / "report.json").write_bytes(canonical(report, _META))
        if output_directory.exists():
            output_directory.rmdir()
        delivery.rename(output_directory)
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--output-directory", type=Path, required=True)
    parser.add_argument("--proof-environment", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        replay(args.request, args.output_directory, args.proof_environment)
    except (OSError, ValueError, VerificationError, subprocess.SubprocessError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
