#!/usr/bin/env python3
"""Retain the original GC038 proof and its measured compiler and import evidence."""

import argparse
from contextlib import suppress
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_audit import audit
from geolean.core.proof_environment import MAX_MANIFEST, decode as decode_environment, safe_path
from tools import render_scicert_catchment_budget_input as catchment
from tools.approved_publication_replay import IMPORT_LIMITS, _fields, _pin, compile_approved, read_original


REQUEST = "scicert-w52-gc038-catchment-replay-request/1"
IMPORTS = "scicert-w52-gc038-catchment-replay-imports/1"
RESULT = "geolean-w52-gc038-catchment-original-replay/1"
HANDOFF = "GL-W52-LANG01-HANDOFF"
FILES = {
    "request": "replay-request.json",
    "publication": catchment.MANIFEST,
    "proof_environment": "proof-environment.json",
    "import_inventory": "import-inventory.json",
    "proof_source": "CatchmentBudgetInput.lean",
    "proof_object": "CatchmentBudgetInput.olean",
    "axiom_log": "axioms.log",
}
REPORT = "report.json"
_LIMITS = Limits(bytes=128 * 1024, depth=16, nodes=16_384)
_MATERIAL_LIMIT = 64 * 1024 * 1024
_CODE = "GC038_CATCHMENT_APPROVED_REPLAY"
_REFS = ("publication", "proof_environment", "import_inventory")


def _select(path, pin):
    code = _CODE + "_REQUEST"
    require(_pin(pin), code)
    raw = read_original(path, _LIMITS.bytes, code)
    require(raw_digest(raw) == pin, code)
    selected = _fields(decode(raw, _LIMITS), (
        "format", "task_id", "audit_declarations", "geolean_revision", "compiler_sha256", "proof_source_sha256", *_REFS,
    ), code)
    require(raw == canonical(selected, _LIMITS) and (selected["format"], selected["task_id"]) == (REQUEST, HANDOFF)
            and selected["audit_declarations"] == [catchment.AGREEMENT]
            and all(_pin(selected[key]) for key in ("compiler_sha256", "proof_source_sha256"))
            and type(selected["geolean_revision"]) is str and re.fullmatch(r"[0-9a-f]{40}", selected["geolean_revision"]),
            code)
    paths, pins = {}, {pin, selected["compiler_sha256"], selected["proof_source_sha256"]}
    require(len(pins) == 3, code)
    for role in _REFS:
        ref = _fields(selected[role], ("path", "sha256"), code)
        require(_pin(ref["sha256"]) and ref["sha256"] not in pins, code, role)
        pins.add(ref["sha256"])
        paths[role] = path.parent / safe_path(ref["path"])
    require(paths["publication"].name == catchment.MANIFEST
            and len({str(value).casefold() for value in (*paths.values(), path)}) == len(paths) + 1, code)
    return raw, selected, paths


def _originals(selected, paths):
    originals = {}
    code = _CODE + "_ORIGINAL"
    for role, limit in (("publication", _LIMITS.bytes), ("proof_environment", MAX_MANIFEST),
                        ("import_inventory", IMPORT_LIMITS.bytes)):
        raw = read_original(paths[role], limit, code)
        require(raw_digest(raw) == selected[role]["sha256"], code, role)
        originals[role] = raw
    return originals


def _retain_runtime_originals(stage, environment, original_manifest, original_imports, deadline):
    """Copy the measured compiler and each loaded owned source and object."""
    code = _CODE + "_RUNTIME_ORIGINALS"
    manifest = decode_environment(original_manifest)
    imports = decode(original_imports, IMPORT_LIMITS)["modules"]
    inventory = manifest["inventory"]
    selected_paths = [manifest["compiler"]["relative_path"]]
    for name in imports:
        stem = name.replace(".", "/")
        selected_paths.extend((f"project/lean/{stem}.lean", f"project/.lake/build/lib/lean/{stem}.olean"))
    objects = stage / "objects"
    objects.mkdir()
    retained = {}
    copied = 0
    for name in selected_paths:
        require(monotonic() < deadline, code + "_TIMEOUT")
        pin = inventory[name]["sha256"]
        require(type(inventory[name]["bytes"]) is int and 0 < inventory[name]["bytes"] <= _MATERIAL_LIMIT, code, name)
        raw = read_original(environment / name, inventory[name]["bytes"], code)
        require(len(raw) == inventory[name]["bytes"] and raw_digest(raw) == pin, code, name)
        path = "objects/" + pin[7:]
        if pin not in retained:
            copied += len(raw)
            require(copied <= 512 * 1024 * 1024, code + "_LIMIT")
            (stage / path).write_bytes(raw)
            retained[pin] = {"path": path, "sha256": pin, "bytes": len(raw)}
    return retained


def replay(request, request_sha256, output, environment):
    """Regenerate the proof and retain exact originals from the fresh check."""
    deadline = monotonic() + 300
    request, output = Path(request).absolute(), Path(output).absolute()
    environment = Path(environment).resolve(strict=True)
    original_request, selected, paths = _select(request, request_sha256)
    require(output.resolve() == output and not output.is_relative_to(environment)
            and not output.is_relative_to(paths["publication"].parent) and not output.exists(), _CODE + "_OUTPUT")
    originals = _originals(selected, paths)
    publication = decode(originals["publication"], _LIMITS)
    source = catchment.render_publication(paths["publication"], selected["publication"]["sha256"])
    require(raw_digest(source) == selected["proof_source_sha256"], _CODE + "_PROOF_SOURCE")
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".catchment-budget-replay-", dir=output.parent) as location:
        stage = Path(location) / "result"
        stage.mkdir(mode=0o700)
        driver = stage / FILES["proof_source"]
        driver.write_bytes(source)
        proof, log = compile_approved(selected, paths, environment, driver, source, imports_format=IMPORTS,
                                      deadline=deadline, diagnostic=_CODE)
        require(read_original(request, _LIMITS.bytes, _CODE + "_REQUEST") == original_request
                and _originals(selected, paths) == originals
                and catchment.render_publication(paths["publication"], selected["publication"]["sha256"]) == source,
                _CODE + "_SELECTION_CHANGED")
        originals.update(request=original_request, proof_source=source, proof_object=proof, axiom_log=log)
        retained = _retain_runtime_originals(stage, environment, originals["proof_environment"],
                                             originals["import_inventory"], deadline)
        for role, name in FILES.items():
            if role in {"proof_source", "proof_object"}:
                require((stage / name).read_bytes() == originals[role], _CODE + "_PROOF_CHANGED", role)
            else:
                (stage / name).write_bytes(originals[role])
        report = {
            "format": RESULT, "status": "COMPLETED", "task_id": HANDOFF, "exit_code": 0,
            "geolean_revision": selected["geolean_revision"], "candidate": publication["candidate"],
            "trust_snapshot": publication["trust_snapshot"], "original_roles": publication["roles"],
            "workflow_identity": publication["workflow_identity"],
            "typed_compilation_identity": publication["typed_compilation_identity"],
            "reference_case": publication["reference_case"], "compiler_sha256": selected["compiler_sha256"],
            "artifacts": {role: {"path": FILES[role], "sha256": raw_digest(raw), "bytes": len(raw)}
                          for role, raw in originals.items()},
            "runtime_originals": retained,
            "audit_declarations": selected["audit_declarations"],
            "named_axiom_audits": audit(log.decode("utf-8"), selected["audit_declarations"]),
            "kernel_checked": True, "scope": "GC038_ORIGINAL_FINITE_WATER_BUDGET_AND_HELD_COMPARISON",
            "installed_scicert_workflow_independently_authenticated": False,
            "field_qualification_established": False,
        }
        (stage / REPORT).write_bytes(canonical(report, _LIMITS))
        output.mkdir(mode=0o700)
        try:
            stage.rename(output)
        except OSError:
            with suppress(OSError):
                output.rmdir()
            raise
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output-directory", type=Path, required=True)
    parser.add_argument("--proof-environment", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        replay(args.request, args.request_sha256, args.output_directory, args.proof_environment)
    except (OSError, ValueError, KeyError, TypeError, VerificationError, subprocess.SubprocessError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
