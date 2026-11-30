#!/usr/bin/env python3
"""Replay selected OneStrata fusion originals in a measured Lean environment."""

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
from tools import render_onestrata_fusion_trace as fusion
from tools.approved_publication_replay import IMPORT_LIMITS, _fields, _pin, compile_approved, read_original


REQUEST = "scicert-onestrata-r01-fusion-replay-request/1"
IMPORTS = "scicert-onestrata-r01-fusion-replay-imports/1"
RESULT = "geolean-onestrata-r01-original-fusion-replay/1"
HANDOFF = "GL-W48-USE01-HANDOFF"
CLAIMS = {
    "original_fusion_probabilities": fusion.NONLINEAR_CLAIM,
    "represented_fusion_inclusion": fusion.NONLINEAR_MODULE + ".replayTrace_of_replay",
}
_LIMITS = Limits(bytes=65_536, depth=16, nodes=8192)
_REFS = ("publication", "proof_environment", "import_inventory")
_PINS = ("compiler_sha256", "proof_source_sha256")
_CODE = "ONESTRATA_ORIGINAL_FUSION_REPLAY"


def _select(path, pin):
    code = _CODE + "_REQUEST"
    require(_pin(pin), code)
    raw = read_original(path, _LIMITS.bytes, code)
    require(raw_digest(raw) == pin, code)
    selected = _fields(decode(raw, _LIMITS), ("format", "task_id", "audit_declarations", *_REFS, *_PINS), code)
    require(raw == canonical(selected, _LIMITS) and (selected["format"], selected["task_id"]) == (REQUEST, HANDOFF)
            and selected["audit_declarations"] == list(CLAIMS.values())
            and all(_pin(selected[key]) for key in _PINS), code)
    paths = {}
    pins = [pin, *(selected[key] for key in _PINS)]
    for role in _REFS:
        ref = _fields(selected[role], ("path", "sha256"), code)
        require(_pin(ref["sha256"]), code, role)
        paths[role] = path.parent / safe_path(ref["path"])
        pins.append(ref["sha256"])
    require(len(set(pins)) == len(pins) and paths["publication"].name == fusion.MANIFEST
            and len({str(value).casefold() for value in (*paths.values(), path)}) == len(paths) + 1, code)
    return raw, selected, paths


def _original(selected, paths, role, size):
    code = _CODE + "_ORIGINAL"
    raw = read_original(paths[role], size, code)
    require(raw_digest(raw) == selected[role]["sha256"], code, role)
    return raw


def replay(request, request_sha256, output, environment):
    """Generate the exact source, check the selected environment, and retain the observed originals."""
    deadline = monotonic() + 300
    request, output = Path(request).absolute(), Path(output).absolute()
    environment = Path(environment).resolve(strict=True)
    original_request, selected, paths = _select(request, request_sha256)
    require(output.resolve() == output and not output.is_relative_to(environment)
            and not output.is_relative_to(paths["publication"].parent) and not output.exists(), _CODE + "_OUTPUT")
    publication_raw = _original(selected, paths, "publication", fusion._LIMITS.bytes)
    publication = decode(publication_raw, fusion._LIMITS)
    require(type(publication) is dict and publication.get("fusion_status") == "WITHIN", _CODE + "_DISPOSITION")
    source = fusion.render_publication(paths["publication"], selected["publication"]["sha256"], nonlinear=True)
    require(raw_digest(source) == selected["proof_source_sha256"], _CODE + "_PROOF_SOURCE")
    environment_raw = _original(selected, paths, "proof_environment", MAX_MANIFEST)
    imports_raw = _original(selected, paths, "import_inventory", IMPORT_LIMITS.bytes)
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".onestrata-fusion-replay-", dir=output.parent) as scratch:
        stage = Path(scratch) / "result"
        stage.mkdir(mode=0o700)
        driver = stage / "OneStrataFusionInput.lean"
        driver.write_bytes(source)
        proof, audit = compile_approved(selected, paths, environment, driver, source, imports_format=IMPORTS,
                                        deadline=deadline, diagnostic=_CODE)
        require(read_original(request, _LIMITS.bytes, _CODE + "_REQUEST") == original_request
                and _original(selected, paths, "publication", fusion._LIMITS.bytes) == publication_raw,
                _CODE + "_SELECTION_CHANGED")
        for pin, ref in publication["files"].items():
            original = read_original(paths["publication"].parent / ref["path"], ref["bytes"], _CODE + "_SELECTION_CHANGED")
            require(len(original) == ref["bytes"] and raw_digest(original) == pin, _CODE + "_SELECTION_CHANGED", pin)
        report = {
            "format": RESULT, "status": "COMPLETED", "task_id": HANDOFF, "exit_code": 0,
            "request_sha256": request_sha256, "publication_sha256": selected["publication"]["sha256"],
            **{key: publication[key] for key in ("provider_issue_sha256", "issue_sha256", "observer_attestation_sha256",
                                                 "trust_snapshot_sha256", "checker_sha256", "fusion_receipt_sha256")},
            "original_inputs": {role: publication["roles"][role]["sha256"] for role in ("trace", "registration", "capture")},
            "tensor_members": publication["tensor_members"],
            "proof_environment_sha256": selected["proof_environment"]["sha256"],
            "import_inventory_sha256": selected["import_inventory"]["sha256"],
            "compiler_sha256": selected["compiler_sha256"], "proof_source_sha256": raw_digest(source),
            "proof_object_sha256": raw_digest(proof), "axiom_log_sha256": raw_digest(audit),
            "audit_declarations": selected["audit_declarations"], "kernel_checked": True,
            "observer_signature_reauthenticated": False, "field_qualification_established": False,
        }
        for name, raw in (("replay-request.json", original_request), (fusion.MANIFEST, publication_raw),
                          ("proof-environment.json", environment_raw), ("import-inventory.json", imports_raw),
                          ("axioms.log", audit), ("report.json", canonical(report, _LIMITS))):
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
