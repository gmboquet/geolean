#!/usr/bin/env python3
"""Replay a River R04 publication in the exact host-selected Lean environment."""

import argparse
from contextlib import suppress
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.proof_environment import safe_path
from tools import prepare_scicert_river_r04_publication as river
from tools.approved_publication_replay import compile_approved, read_original


REQUEST_FORMAT = "scicert-river-r04-geolean-replay-request/1"
IMPORTS_FORMAT = "scicert-river-r04-geolean-imports/1"
REPORT_FORMAT = "geolean-river-r04-original-consumer-replay/1"
HANDOFF = "GL-PILOT-RIVER_FORMATION-R04-HANDOFF"
_CODE = "RIVER_R04_CONSUMER_REPLAY"
_META = Limits(bytes=65_536, depth=16, nodes=8192)
_TIMEOUT = 300
_REFS = ("publication", "approval", "preparation", "proof_environment", "import_inventory")
_PINS = ("compiler_sha256", "proof_source_sha256")


def _selection(request, expected_sha256):
    code = _CODE + "_REQUEST"
    require(river._pin(expected_sha256), code)
    raw = read_original(request, _META.bytes, code)
    require(raw_digest(raw) == expected_sha256, code)
    selected = river._fields(decode(raw, _META), ("format", "task_id", "audit_declarations", *_REFS, *_PINS), code)
    require(raw == canonical(selected, _META) and selected["format"] == REQUEST_FORMAT
            and selected["task_id"] == HANDOFF and selected["audit_declarations"] == list(river.DECLARATIONS)
            and all(river._pin(selected[key]) for key in _PINS), code)
    paths = {}
    pins = {expected_sha256, *(selected[key] for key in _PINS)}
    require(len(pins) == len(_PINS) + 1, code + "_ALIAS")
    for role in _REFS:
        ref = river._fields(selected[role], ("path", "sha256"), code)
        require(river._pin(ref["sha256"]) and ref["sha256"] not in pins, code + "_ALIAS", role)
        pins.add(ref["sha256"])
        path = request.parent / safe_path(ref["path"])
        require(path.resolve(strict=True) == path, code + "_PATH", role)
        paths[role] = path
    require(len({str(path).casefold() for path in (*paths.values(), request)}) == len(paths) + 1
            and paths["publication"].name == river.MANIFEST, code + "_PATH")
    return raw, selected, paths


def _regenerate(selected, paths, stage):
    code = _CODE + "_PREPARATION"
    preparation = read_original(paths["preparation"], _META.bytes, code)
    require(raw_digest(preparation) == selected["preparation"]["sha256"], code)
    observed = river.stage_publication(paths["publication"], paths["approval"], selected["approval"]["sha256"], stage)
    source = stage / river.DRIVER
    raw = read_original(source, _META.bytes, code)
    require(canonical(observed, _META) == preparation
            and observed["publication_sha256"] == selected["publication"]["sha256"]
            and raw_digest(raw) == selected["proof_source_sha256"], code)
    return source, raw, observed


def replay(request, request_sha256, output, environment):
    """Return fresh audited proof outputs together with their original inputs."""
    deadline = monotonic() + _TIMEOUT
    request, output, environment = Path(request).absolute(), Path(output).absolute(), Path(environment)
    code = _CODE + "_OUTPUT"
    require(output.resolve() == output and not output.is_relative_to(environment.resolve(strict=True))
            and not output.exists() and not output.is_symlink(), code)
    selected_raw, selected, paths = _selection(request, request_sha256)
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".river-r04-replay-", dir=output.parent) as scratch:
        stage = Path(scratch) / "result"
        path, source, preparation = _regenerate(selected, paths, stage)
        obj, diagnostics = compile_approved(
            selected, paths, environment, path, source, imports_format=IMPORTS_FORMAT,
            deadline=deadline, diagnostic=_CODE,
        )
        manifest = decode((stage / river.MANIFEST).read_bytes(), _META)
        accuracy = manifest["relief_accuracy_status"]
        check_line = f"River R04 exact publication matched: {accuracy}".encode("ascii")
        require(diagnostics.splitlines().count(check_line) == 1, _CODE + "_RELIEF_STATUS")
        require(read_original(request, _META.bytes, _CODE + "_REQUEST") == selected_raw, _CODE + "_REQUEST_CHANGED")
        (stage / "axioms.log").write_bytes(diagnostics)
        report = {
            "format": REPORT_FORMAT, "status": "COMPLETED", "task_id": HANDOFF, "exit_code": 0,
            "request_sha256": request_sha256,
            "publication_sha256": selected["publication"]["sha256"], "approval_sha256": selected["approval"]["sha256"],
            "preparation_sha256": selected["preparation"]["sha256"], "candidate": preparation["candidate"],
            "trust_snapshot": preparation["trust_snapshot"],
            "proof_environment_sha256": selected["proof_environment"]["sha256"],
            "compiler_sha256": selected["compiler_sha256"], "import_inventory_sha256": selected["import_inventory"]["sha256"],
            "proof_source_sha256": raw_digest(source), "proof_object_sha256": raw_digest(obj),
            "axiom_log_sha256": raw_digest(diagnostics),
            "relief_accuracy_status": accuracy, "kernel_checked": True,
            "witness_authority_established": False, "field_qualification_established": False,
        }
        (stage / "report.json").write_bytes(canonical(report, _META))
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
    parser.add_argument("--request", required=True, type=Path)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output-directory", required=True, type=Path)
    parser.add_argument("--proof-environment", required=True, type=Path)
    args = parser.parse_args(argv)
    try:
        replay(args.request, args.request_sha256, args.output_directory, args.proof_environment)
    except (OSError, ValueError, VerificationError, subprocess.SubprocessError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
