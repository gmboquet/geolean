#!/usr/bin/env python3
"""Replay the selected authored shallow-water request in a measured Lean environment."""

import argparse
from contextlib import suppress
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.proof_environment import MAX_MANIFEST, safe_path
from tools import render_scicert_shallow_water_input as shallow
from tools.approved_publication_replay import IMPORT_LIMITS, _fields, _pin, compile_approved, read_original


REQUEST = "scicert-w43-shallow-water-source-report-replay-request/1"
IMPORTS = "scicert-w43-shallow-water-source-report-replay-imports/1"
RESULT = "geolean-w43-shallow-water-source-report-replay/1"
HANDOFF = "GL-W43-LANG01-HANDOFF"
AUDITS = (shallow.DECLARATION, *(shallow.FLUX_MODULE + "." + name for name in shallow.AUDITS))
_LIMITS = Limits(bytes=65_536, depth=16, nodes=8192)
_REFS = ("publication", "prepared_request", "proof_environment", "import_inventory")
_PINS = ("compiler_sha256", "proof_source_sha256")
_ALLOWED_DECISIONS = {"LOCAL_DECISION_VERIFIED", "REJECTED"}
_CODE = "W43_SHALLOW_WATER_SOURCE_REPORT_REPLAY"


def _select(path, pin):
    code = _CODE + "_REQUEST"
    require(_pin(pin), code)
    raw = read_original(path, _LIMITS.bytes, code)
    require(raw_digest(raw) == pin, code)
    selection = _fields(decode(raw, _LIMITS), ("format", "task_id", "audit_declarations", *_REFS, *_PINS), code)
    require(raw == canonical(selection, _LIMITS) and (selection["format"], selection["task_id"]) == (REQUEST, HANDOFF)
            and selection["audit_declarations"] == list(AUDITS) and all(_pin(selection[key]) for key in _PINS), code)
    paths = {}
    pins = [pin, *(selection[key] for key in _PINS)]
    for role in _REFS:
        ref = _fields(selection[role], ("path", "sha256"), code)
        require(_pin(ref["sha256"]), code, role)
        paths[role] = path.parent / safe_path(ref["path"])
        pins.append(ref["sha256"])
    require(len(set(pins)) == len(pins) and paths["publication"].name == "shallow-water-originals.json"
            and len({str(value).casefold() for value in (*paths.values(), path)}) == len(paths) + 1, code)
    return raw, selection, paths


def _original(selection, paths, role, size):
    code = _CODE + "_ORIGINAL"
    raw = read_original(paths[role], size, code)
    require(raw_digest(raw) == selection[role]["sha256"], code, role)
    return raw


def replay(request, request_sha256, output, environment):
    """Check the original authored and typed model and preserve the reported local decision."""
    deadline = monotonic() + 300
    request, output = Path(request).absolute(), Path(output).absolute()
    environment = Path(environment).resolve(strict=True)
    request_raw, selection, paths = _select(request, request_sha256)
    require(output.resolve() == output and not output.exists() and not output.is_relative_to(environment)
            and not output.is_relative_to(paths["publication"].parent), _CODE + "_OUTPUT")
    prepared_pin = selection["prepared_request"]["sha256"]
    publication_pin = selection["publication"]["sha256"]
    source = shallow.render_prepared_request(paths["prepared_request"], prepared_pin, paths["publication"], publication_pin)
    require(raw_digest(source) == selection["proof_source_sha256"], _CODE + "_PROOF_SOURCE")
    publication_raw = _original(selection, paths, "publication", shallow._ARCHIVE_LIMITS.bytes)
    prepared_raw = _original(selection, paths, "prepared_request", shallow._ARCHIVE_LIMITS.bytes)
    manifest = decode(publication_raw, shallow._ARCHIVE_LIMITS)
    prepared = decode(prepared_raw, shallow._ARCHIVE_LIMITS)
    require(manifest["status"] in _ALLOWED_DECISIONS and manifest["roles"] == prepared["originals"], _CODE + "_DISPOSITION")
    environment_raw = _original(selection, paths, "proof_environment", MAX_MANIFEST)
    imports_raw = _original(selection, paths, "import_inventory", IMPORT_LIMITS.bytes)
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".shallow-water-source-report-", dir=output.parent) as scratch:
        stage = Path(scratch) / "result"
        stage.mkdir(mode=0o700)
        driver = stage / "ShallowWaterSourceInput.lean"
        driver.write_bytes(source)
        proof, audit = compile_approved(selection, paths, environment, driver, source, imports_format=IMPORTS,
                                        deadline=deadline, diagnostic=_CODE)
        require(read_original(request, _LIMITS.bytes, _CODE + "_REQUEST") == request_raw
                and _original(selection, paths, "publication", shallow._ARCHIVE_LIMITS.bytes) == publication_raw
                and _original(selection, paths, "prepared_request", shallow._ARCHIVE_LIMITS.bytes) == prepared_raw,
                _CODE + "_SELECTION_CHANGED")
        for pin, ref in manifest["files"].items():
            original = read_original(paths["publication"].parent / ref["path"], ref["bytes"], _CODE + "_SELECTION_CHANGED")
            require(len(original) == ref["bytes"] and raw_digest(original) == pin, _CODE + "_SELECTION_CHANGED", pin)
        report = {
            "format": RESULT, "status": "COMPLETED", "task_id": HANDOFF, "exit_code": 0,
            "replay_request_sha256": request_sha256, "prepared_request_sha256": prepared_pin,
            "publication_sha256": publication_pin, "statement_sha256": prepared["statement_sha256"],
            "local_decision": manifest["status"], "physical_model_digest": manifest["model_digest"],
            "original_sha256": prepared["statement"]["original_sha256"],
            "proof_environment_sha256": selection["proof_environment"]["sha256"],
            "import_inventory_sha256": selection["import_inventory"]["sha256"],
            "compiler_sha256": selection["compiler_sha256"], "proof_source_sha256": raw_digest(source),
            "proof_object_sha256": raw_digest(proof), "axiom_log_sha256": raw_digest(audit),
            "audit_declarations": selection["audit_declarations"], "kernel_checked": True,
            "continuous_dynamics_enclosure_established": False, "field_qualification_established": False,
        }
        for name, raw in (("replay-request.json", request_raw), ("prepared-request.json", prepared_raw),
                          ("shallow-water-originals.json", publication_raw), ("proof-environment.json", environment_raw),
                          ("import-inventory.json", imports_raw), ("axioms.log", audit), ("report.json", canonical(report, _LIMITS))):
            (stage / name).write_bytes(raw)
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
    except (OSError, ValueError, VerificationError, subprocess.SubprocessError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
