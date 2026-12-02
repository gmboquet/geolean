"""Compile a generated publication proof in an independently selected Lean environment."""

from collections import Counter
import os
from pathlib import Path
import re
from selectors import DefaultSelector, EVENT_READ
import subprocess
from time import monotonic

from geolean.core import proof_environment
from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import require
from geolean.core.lean_audit import audit
from geolean.core.lean_bridge import CHECKER_STACK_KIB, require_compiler_success
from geolean.core.lean_imports import source_imports
from tools.formal_review import NAME as MODULE_NAME, OBSERVATION_COMMANDS, observation_rows


IMPORT_LIMITS = Limits(bytes=2 * 1024 * 1024, depth=12, nodes=30_000)
_MAX_PROOF = 64 * 1024 * 1024
_MAX_LOG = 2 * 1024 * 1024
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


def _pin(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def _fields(value, names, code):
    require(type(value) is dict and value.keys() == set(names), code)
    return value


def read_original(path, maximum, code):
    require(path.resolve(strict=True) == path and path.is_file(), code, str(path))
    with path.open("rb") as stream:
        raw = stream.read(maximum + 1)
    require(0 < len(raw) <= maximum, code, str(path))
    return raw


def _approved_imports(selected, path, environment, imports_format, code):
    code += "_IMPORTS"
    raw = read_original(path, IMPORT_LIMITS.bytes, code)
    require(raw_digest(raw) == selected["import_inventory"]["sha256"], code)
    data = _fields(decode(raw, IMPORT_LIMITS),
                      ("format", "proof_environment_sha256", "compiler_sha256", "modules"), code)
    modules = data["modules"]
    require(raw == canonical(data, IMPORT_LIMITS)
            and data["format"] == imports_format
            and data["proof_environment_sha256"] == selected["proof_environment"]["sha256"]
            and data["compiler_sha256"] == selected["compiler_sha256"]
            and type(modules) is dict and 0 < len(modules) <= 1024, code)
    inventory = environment["inventory"]
    for name, entry in modules.items():
        require(MODULE_NAME.fullmatch(name) and name.startswith("GeoLean."), code, name)
        _fields(entry, ("source_sha256", "object_sha256"), code)
        stem = name.replace(".", "/")
        for folder, suffix, role in (
            ("project/lean", ".lean", "source_sha256"),
            ("project/.lake/build/lib/lean", ".olean", "object_sha256"),
        ):
            artifact = inventory.get(f"{folder}/{stem}{suffix}", {})
            require(_pin(entry[role]) and artifact.get("type") == "file"
                    and artifact["sha256"] == entry[role] and artifact["bytes"] > 0, code, name)
    return modules


def _run(command, *, stage, environment, deadline, diagnostic):
    code = diagnostic + "_COMPILER"
    with subprocess.Popen(command, cwd=stage, env=environment, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT) as child, DefaultSelector() as selector:
        try:
            selector.register(child.stdout, EVENT_READ)
            output = bytearray()
            while True:
                remaining = None if deadline is None else deadline - monotonic()
                require(remaining is None or remaining > 0, code + "_TIMEOUT")
                require(selector.select(remaining), code + "_TIMEOUT")
                block = os.read(child.stdout.fileno(), min(65_536, _MAX_LOG + 1 - len(output)))
                if not block:
                    break
                output += block
                require(len(output) <= _MAX_LOG, code + "_OUTPUT_LIMIT")
            returncode = child.wait(timeout=None if deadline is None else max(0, deadline - monotonic()))
        except BaseException:
            # Keep Lean in the caller group so a host timeout stops both processes.
            child.kill()
            child.wait()
            raise
    raw = bytes(output)
    require_compiler_success(returncode, raw.decode("utf-8", errors="replace"), code)
    return raw


def _observe_imports(path, root, approved, modules, libraries, compiler, *, environment, deadline, diagnostic):
    """Observe the exact GeoLean closure of the freshly compiled input."""
    stage = path.parent
    probe = stage / "ObservePublicationImports.lean"
    probe.write_text(f"import {path.stem}\nimport Lean\n{OBSERVATION_COMMANDS}\n#reviewImports\n", encoding="utf-8")
    try:
        observed = _run([str(compiler), "-j", "1", "--tstack=" + str(CHECKER_STACK_KIB), "./" + probe.name], stage=stage,
                        environment={**environment, "LEAN_PATH": str(stage) + os.pathsep + environment["LEAN_PATH"]},
                        deadline=deadline, diagnostic=diagnostic)
    finally:
        probe.unlink()
    rows, _ = observation_rows(observed.decode("utf-8"))
    own = set()
    code = diagnostic + "_IMPORT_PATH"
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
    require(own == modules.keys(), diagnostic + "_IMPORT_ROSTER")


def compile_approved(selected, paths, environment_root, path, source, *, imports_format, deadline, diagnostic):
    """Freshly compile a generated proof and check every loaded project import."""
    code = diagnostic + "_ENVIRONMENT"
    environment = proof_environment.ProofEnvironment(
        environment_root, paths["proof_environment"], selected["proof_environment"]["sha256"],
    )
    root, approved = environment.root, environment.manifest
    require(not path.is_relative_to(root), code)
    compiler_name = approved["compiler"]["relative_path"]
    compiler = root / compiler_name
    require(approved["inventory"][compiler_name]["sha256"] == selected["compiler_sha256"], code)
    modules = _approved_imports(selected, paths["import_inventory"], approved, imports_format, diagnostic)
    require({name for name in source_imports(source) if name.startswith("GeoLean.")} <= modules.keys(),
            diagnostic + "_IMPORT_ROSTER")
    project_lib = root / "project/.lake/build/lib/lean"
    libraries = (project_lib, root / "toolchain/lib/lean",
                 *sorted((root / "project/.lake/packages").glob("*/.lake/build/lib/lean")))
    settings = {
        "PATH": str(compiler.parent) + os.pathsep + os.defpath, "LANG": "C", "LC_ALL": "C",
        "LEAN_SYSROOT": str(root / "toolchain"), "LEAN_PATH": os.pathsep.join(map(str, libraries)),
    }

    def tick():
        require(deadline is None or monotonic() < deadline, diagnostic + "_TIMEOUT")

    environment.verify(tick=tick)
    stage = path.parent
    version = _run([str(compiler), "--version"], stage=stage, environment=settings, deadline=deadline, diagnostic=diagnostic)
    require(version.decode("utf-8").strip() == approved["compiler"]["version"], code + "_VERSION")
    obj = path.with_suffix(".olean")
    log = _run([str(compiler), "-j", "1", "--tstack=" + str(CHECKER_STACK_KIB), "-o", obj.name, "./" + path.name],
               stage=stage, environment=settings, deadline=deadline, diagnostic=diagnostic)
    names = selected["audit_declarations"]
    diagnostics = log.decode("utf-8")
    reports = Counter(re.findall(r"^'(\S+)' (?:depends on axioms: |does not depend on any axioms)", diagnostics, re.M))
    require(reports == Counter(names) and all(row["passed"] for row in audit(diagnostics, names).values()),
            diagnostic + "_AXIOMS")
    proof_object = read_original(obj, _MAX_PROOF, diagnostic + "_ORIGINAL")
    _observe_imports(path, root, approved["inventory"], modules, libraries, compiler,
                     environment=settings, deadline=deadline, diagnostic=diagnostic)
    environment.verify(tick=tick)
    require(read_original(path, _MAX_PROOF, diagnostic + "_ORIGINAL") == source
            and read_original(obj, _MAX_PROOF, diagnostic + "_ORIGINAL") == proof_object,
            diagnostic + "_PROOF_CHANGED")
    return proof_object, log
