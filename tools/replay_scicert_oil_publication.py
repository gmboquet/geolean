#!/usr/bin/env python3
"""Re-stage and replay a host-selected original Oil proof in a measured Lean environment."""

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from geolean.core import proof_environment
from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from tools import (
    prepare_scicert_oil_r01_publication as r01,
    prepare_scicert_oil_r02_publication as r02,
    prepare_scicert_oil_r03_publication as r03,
    prepare_scicert_oil_r04_publication as r04,
)
from tools.approved_publication_replay import IMPORT_LIMITS as _IMPORTS, compile_approved, read_original
from tools.oil_publication_archive import _package


REQUEST_FORMAT = "scicert-oil-geolean-original-replay-request/1"
REPORT_FORMAT = "geolean-oil-original-consumer-replay/1"
_REGIMES = {"R01": r01, "R02": r02, "R03": r03, "R04": r04}
_MANIFEST_READERS = {"R01": r01._read_manifest, "R02": r02._read_manifest, "R03": r03._manifest, "R04": r04._manifest}
_REQUEST_PINS = ("request_sha256", "candidate_sha256", "selection_sha256", "compiler_sha256", "proof_source_sha256")
_REFS = ("publication", "preparation", "proof_environment", "import_inventory")
_CODE = "OIL_ORIGINAL_CONSUMER_REPLAY"
_META = Limits(bytes=65_536, depth=16, nodes=8192)
_TIMEOUT = 300


def _read(path, maximum):
    return read_original(path, maximum, _CODE + "_ORIGINAL")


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
        obj, log = compile_approved(
            selected, paths, proof_environment_root, path, source,
            imports_format=f"scicert-oil-{selected['regime'].lower()}-geolean-imports/1",
            deadline=deadline, diagnostic=_CODE,
        )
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
