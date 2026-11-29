#!/usr/bin/env python3
"""Replay a selected River R03 migration publication in a measured Lean environment."""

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
from tools import prepare_scicert_river_r03_publication as river
from tools.approved_publication_replay import IMPORT_LIMITS, _fields, _pin, compile_approved, read_original


REQUEST_FORMAT = "scicert-river-r03-geolean-migration-replay-request/1"
IMPORTS_FORMAT = "scicert-river-r03-geolean-migration-imports/1"
REPORT_FORMAT = "geolean-river-r03-original-migration-replay/1"
HANDOFF = river.HANDOFF
_CODE = "RIVER_R03_MIGRATION_REPLAY"
_META = Limits(bytes=65_536, depth=16, nodes=8192)
_TIMEOUT = 300
_REFS = ("publication", "approval", "preparation", "proof_environment", "import_inventory")
_PINS = ("compiler_sha256", "proof_source_sha256")


def _select(path, expected):
    code = _CODE + "_REQUEST"
    require(_pin(expected), code)
    raw = read_original(path, _META.bytes, code)
    require(raw_digest(raw) == expected, code)
    request = _fields(decode(raw, _META), ("format", "task_id", "audit_declarations", *_REFS, *_PINS), code)
    require(raw == canonical(request, _META) and request["format"] == REQUEST_FORMAT
            and request["task_id"] == HANDOFF and request["audit_declarations"] == list(river.DECLARATIONS)
            and all(_pin(request[key]) for key in _PINS), code)
    pins = {expected, *(request[key] for key in _PINS)}
    require(len(pins) == len(_PINS) + 1, code + "_ALIAS")
    paths = {}
    for role in _REFS:
        ref = _fields(request[role], ("path", "sha256"), code)
        require(_pin(ref["sha256"]) and ref["sha256"] not in pins, code + "_ALIAS", role)
        pins.add(ref["sha256"])
        original = path.parent / safe_path(ref["path"])
        require(original.resolve(strict=True) == original and original.is_file(), code + "_PATH", role)
        paths[role] = original
    require(paths["publication"].name == river.MANIFEST
            and len({str(original).casefold() for original in (*paths.values(), path)}) == len(paths) + 1,
            code + "_PATH")
    return raw, request, paths


def _selected_bytes(request, paths, role, maximum, code):
    raw = read_original(paths[role], maximum, code)
    require(raw_digest(raw) == request[role]["sha256"], code, role)
    return raw


def _restage(request, paths, stage):
    code = _CODE + "_PREPARATION"
    expected = _selected_bytes(request, paths, "preparation", _META.bytes, code)
    prepared = river.stage_publication(paths["publication"], paths["approval"], request["approval"]["sha256"], stage)
    preparation = read_original(stage / "preparation.json", _META.bytes, code)
    require(preparation == expected and canonical(prepared, _META) == expected
            and prepared["publication_sha256"] == request["publication"]["sha256"], code)
    source_path = stage / river.DRIVER
    source = read_original(source_path, _META.bytes, code)
    require(raw_digest(source) == request["proof_source_sha256"]
            and prepared["proof_source"]["sha256"] == request["proof_source_sha256"], code)
    return prepared, source_path, source


def _check_embedded(stage, preparation):
    code = _CODE + "_ORIGINAL_CHANGED"
    for pin, entry in preparation["staged_originals"].items():
        original = read_original(stage / entry["path"], entry["bytes"], code)
        require(len(original) == entry["bytes"] and raw_digest(original) == pin, code, pin)


def replay(request, request_sha256, output, environment):
    """Regenerate proof inputs, compile under measured approval, and retain exact replay materials."""
    deadline = monotonic() + _TIMEOUT
    request, output = Path(request).absolute(), Path(output).absolute()
    environment = Path(environment).resolve(strict=True)
    code = _CODE + "_OUTPUT"
    require(output.resolve() == output and not output.is_relative_to(environment) and not output.exists(), code)
    original_request, selected, paths = _select(request, request_sha256)
    require(not output.is_relative_to(paths["publication"].parent), code)
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".river-r03-migration-replay-", dir=output.parent) as scratch:
        stage = Path(scratch) / "result"
        prep, driver, source = _restage(selected, paths, stage)
        environment_raw = _selected_bytes(selected, paths, "proof_environment", MAX_MANIFEST, _CODE + "_ENVIRONMENT")
        imports_raw = _selected_bytes(selected, paths, "import_inventory", IMPORT_LIMITS.bytes, _CODE + "_IMPORTS")
        obj, log = compile_approved(selected, paths, environment, driver, source, imports_format=IMPORTS_FORMAT,
                                    deadline=deadline, diagnostic=_CODE)
        require(read_original(request, _META.bytes, _CODE + "_REQUEST") == original_request, _CODE + "_REQUEST_CHANGED")
        _check_embedded(stage, prep)
        report = {
            "format": REPORT_FORMAT, "status": "COMPLETED", "task_id": HANDOFF, "exit_code": 0,
            "request_sha256": request_sha256, "publication_sha256": selected["publication"]["sha256"],
            "approval_sha256": selected["approval"]["sha256"], "preparation_sha256": selected["preparation"]["sha256"],
            "candidate": prep["candidate"], "trust_snapshot": prep["trust_snapshot"],
            "review_selection_sha256": prep["review_selection"], "formal_request_sha256": prep["formal_request"],
            "authenticated_review_sha256": prep["authenticated_review"],
            "formal_request_candidate_bound": prep["formal_request_candidate_bound"],
            "embedded_originals": prep["embedded_originals"], "comparison_status": prep["comparison_status"],
            "proof_environment_sha256": selected["proof_environment"]["sha256"],
            "compiler_sha256": selected["compiler_sha256"], "import_inventory_sha256": selected["import_inventory"]["sha256"],
            "proof_source_sha256": raw_digest(source), "proof_object_sha256": raw_digest(obj),
            "axiom_log_sha256": raw_digest(log), "audit_declarations": selected["audit_declarations"],
            "kernel_checked": True, "custody_reauthenticated": False,
            "topology_qualification_established": False, "field_qualification_established": False,
        }
        for name, raw in (
            ("replay-request.json", original_request), ("proof-environment.json", environment_raw),
            ("import-inventory.json", imports_raw), ("axioms.log", log), ("report.json", canonical(report, _META)),
        ):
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
