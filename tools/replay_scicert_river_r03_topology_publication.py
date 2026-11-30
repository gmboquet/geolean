#!/usr/bin/env python3
"""Replay the selected River R03 topology originals in an approved Lean environment."""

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
from tools import prepare_scicert_river_r03_topology_publication as topology
from tools.approved_publication_replay import IMPORT_LIMITS, _fields, _pin, compile_approved, read_original


REQUEST_FORMAT = "scicert-river-r03-geolean-topology-replay-request/1"
IMPORTS_FORMAT = "scicert-river-r03-geolean-topology-imports/1"
REPORT_FORMAT = "geolean-river-r03-original-topology-replay/1"
HANDOFF = topology.HANDOFF
_CODE = "RIVER_R03_TOPOLOGY_REPLAY"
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
            and request["task_id"] == HANDOFF and request["audit_declarations"] == list(topology.DECLARATIONS)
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
    require(paths["publication"].name == topology.MANIFEST
            and len({str(original).casefold() for original in (*paths.values(), path)}) == len(paths) + 1,
            code + "_PATH")
    return raw, request, paths


def _selected(request, paths, role, maximum, code):
    raw = read_original(paths[role], maximum, code)
    require(raw_digest(raw) == request[role]["sha256"], code, role)
    return raw


def _staged_file(stage, entry, code):
    path, size = entry["path"], entry["bytes"]
    try:
        raw = read_original(stage / path, size, code)
    except OSError as error:
        raise VerificationError(code, path) from error
    require(len(raw) == size and raw_digest(raw) == entry["sha256"], code, path)
    return raw


def _check_stage(stage, prepared):
    code = _CODE + "_ORIGINAL_CHANGED"
    originals, encodings = prepared["staged_originals"], prepared["binary_encodings"]
    require(encodings.keys() <= originals.keys(), _CODE + "_BINARY_CHANGED")
    protocol_path = stage / topology.SURVEY_PROTOCOL
    if topology.SURVEY_DESIGN in prepared:
        manifest = decode(read_original(stage / topology.MANIFEST, _META.bytes, code), _META)
        protocol = manifest["files"][manifest["roles"]["protocol"]]
        _staged_file(stage, {**protocol, "path": topology.SURVEY_PROTOCOL}, code)
    else:
        require(not protocol_path.exists() and not protocol_path.is_symlink(), code)
    require({entry.name for entry in (stage / "objects").iterdir()} == {pin[7:] for pin in originals}, code)
    binary_dir = stage / "hex"
    binary_code = _CODE + "_BINARY_CHANGED"
    if encodings:
        require({entry.name for entry in binary_dir.iterdir()} == {pin[7:] for pin in encodings}, binary_code)
    else:
        require(not binary_dir.exists() and not binary_dir.is_symlink(), binary_code)
    for pin, entry in originals.items():
        original = _staged_file(stage, entry, code)
        require(topology._binary(original) == (pin in encodings), binary_code, pin)
        if pin in encodings:
            encoded = _staged_file(stage, encodings[pin], binary_code)
            require(original.hex().encode("ascii") == encoded, binary_code, pin)


def _check_headers(request, stage, expected_preparation):
    code = _CODE + "_PREPARATION"
    for role, filename in (("approval", "approval.json"), ("publication", topology.MANIFEST)):
        raw = read_original(stage / filename, _META.bytes, code)
        require(raw_digest(raw) == request[role]["sha256"], code, role)
    require(read_original(stage / "preparation.json", _META.bytes, code) == expected_preparation, code)


def _restage(request, paths, stage, expected_preparation):
    code = _CODE + "_PREPARATION"
    prepared = topology.stage_publication(paths["publication"], paths["approval"], request["approval"]["sha256"], stage)
    require(canonical(prepared, _META) == expected_preparation
            and prepared["publication_sha256"] == request["publication"]["sha256"]
            and prepared["proof_source"]["sha256"] == request["proof_source_sha256"], code)
    _check_headers(request, stage, expected_preparation)
    source = _staged_file(stage, prepared["proof_source"], code)
    _check_stage(stage, prepared)
    return prepared, source


def replay(request, request_sha256, output, environment):
    """Regenerate the original topology stage and return fresh audited native evidence."""
    deadline = monotonic() + _TIMEOUT
    request, output = Path(request).absolute(), Path(output).absolute()
    environment = Path(environment).resolve(strict=True)
    code = _CODE + "_OUTPUT"
    require(output.resolve() == output and not output.is_relative_to(environment) and not output.exists(), code)
    request_raw, selected, paths = _select(request, request_sha256)
    require(not output.is_relative_to(paths["publication"].parent), code)

    preparation = _selected(selected, paths, "preparation", _META.bytes, _CODE + "_PREPARATION")
    environment_raw = _selected(selected, paths, "proof_environment", MAX_MANIFEST, _CODE + "_ENVIRONMENT")
    imports_raw = _selected(selected, paths, "import_inventory", IMPORT_LIMITS.bytes, _CODE + "_IMPORTS")
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".river-r03-topology-replay-", dir=output.parent) as scratch:
        stage = Path(scratch) / "result"
        prepared, source = _restage(selected, paths, stage, preparation)
        driver = stage / topology.DRIVER
        obj, log = compile_approved(selected, paths, environment, driver, source, imports_format=IMPORTS_FORMAT,
                                    deadline=deadline, diagnostic=_CODE)
        require(read_original(request, _META.bytes, _CODE + "_REQUEST") == request_raw, _CODE + "_REQUEST_CHANGED")
        _check_headers(selected, stage, preparation)
        _check_stage(stage, prepared)
        proof_changed = _CODE + "_PROOF_CHANGED"
        require(_staged_file(stage, prepared["proof_source"], proof_changed) == source
                and read_original(driver.with_suffix(".olean"), len(obj), proof_changed) == obj, proof_changed)
        report = {
            "format": REPORT_FORMAT, "status": "COMPLETED", "task_id": HANDOFF, "exit_code": 0,
            "request_sha256": request_sha256, "publication_sha256": selected["publication"]["sha256"],
            "approval_sha256": selected["approval"]["sha256"], "preparation_sha256": selected["preparation"]["sha256"],
            "candidate": prepared["candidate"], "trust_snapshot": prepared["trust_snapshot"],
            "formal_request_sha256": prepared["formal_request"], "formal_request_candidate_bound": True,
            "publication_selection_sha256": prepared["publication_selection"],
            **{key: prepared[key] for key in ("ordered_geometry", "supporting", "binary_encodings", "comparison_status")},
            "proof_environment_sha256": selected["proof_environment"]["sha256"],
            "compiler_sha256": selected["compiler_sha256"], "import_inventory_sha256": selected["import_inventory"]["sha256"],
            "proof_source_sha256": raw_digest(source), "proof_object_sha256": raw_digest(obj),
            "axiom_log_sha256": raw_digest(log), "audit_declarations": selected["audit_declarations"],
            "kernel_checked": True, "custody_reauthenticated": False, "field_qualification_established": False,
            **({topology.SURVEY_DESIGN: prepared[topology.SURVEY_DESIGN]} if topology.SURVEY_DESIGN in prepared else {}),
        }
        for name, raw in (
            ("replay-request.json", request_raw), ("proof-environment.json", environment_raw),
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
