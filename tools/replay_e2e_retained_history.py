#!/usr/bin/env python3
"""Kernel-check the archived forced trajectory and its tolerance refusal."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core.codec import raw_digest  # noqa: E402
from geolean.core.lean_audit import audit  # noqa: E402
from geolean.core.wire_document_native import MODULE as DOCUMENT_MODULE  # noqa: E402
from geolean.core.wire_document_native import render_document  # noqa: E402

MODULE = "GeoLean.Dynamics.ForcedMultirateContinuous"
HISTORY_DIGEST = "sha256:bfe10d455062a3e9e194373836ed29c22e43f1ed7e335090bdcd7e07d2a5e53e"


def replay(lake, destination, seconds, memory_mib):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Replay destination already exists")
    inputs = (ROOT / "tests/fixtures/e2e_trajectory/retained-history.json").read_bytes()
    if raw_digest(inputs) != HISTORY_DIGEST:
        raise ValueError("Archived trajectory input changed")
    declarations = render_document("archivedHistory", inputs, source_limit=1_048_576)
    source = (
        f"import {DOCUMENT_MODULE}\n"
        + declarations
        + "\n#print axioms archivedHistoryValid\n"
        + '#eval IO.FS.writeBinFile "reconstructed.json" (ByteArray.mk archivedHistoryBytes.toArray)\n'
    )
    template = (ROOT / "tests/lean/support/ArchivedForcedHistory.lean").read_bytes()
    subprocess.run([lake, "build", "+" + MODULE, "+" + DOCUMENT_MODULE], cwd=ROOT, check=True)
    lean = subprocess.check_output([lake, "env", "which", "lean"], cwd=ROOT, text=True).strip()
    imports = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    revision = subprocess.check_output([lean, "--githash"], text=True).strip()
    flags = ["-j", "1", "--tstack=65536", "-M", str(memory_mib)]

    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-forced-history-", dir=destination.parent) as scratch:
        output = Path(scratch) / "replay"
        output.mkdir()
        environment = {**os.environ, "LEAN_PATH": str(output) + os.pathsep + imports}
        reconstructed = output / "reconstructed.json"
        receipts = {}
        for name, content, names in (
            ("ArchivedHistorySyntax", source.encode("utf-8"), ["archivedHistoryValid"]),
            ("ArchivedForcedHistory", template, [
                "ArchivedForcedHistory.exact_replay", "ArchivedForcedHistory.original_enclosure",
            ]),
        ):
            proof = output / (name + ".lean")
            compiled = proof.with_suffix(".olean")
            proof.write_bytes(content)
            command = [lean, *flags, "-o", compiled.name, proof.name]
            run = subprocess.run(command, cwd=output, env=environment, timeout=seconds,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            audits = audit(run.stdout, names)
            if run.returncode or not all(result["passed"] for result in audits.values()) or not compiled.is_file():
                raise RuntimeError(run.stdout)
            receipts[name] = {
                "audit": audits,
                "source_sha256": raw_digest(proof.read_bytes()),
                "object_sha256": raw_digest(compiled.read_bytes()),
            }
        if reconstructed.read_bytes() != inputs:
            raise RuntimeError("The kernel-checked document did not reconstruct the archived source bytes")
        reconstructed.unlink()
        report = {
            "format": "geolean-retained-forced-history/1",
            "scope": "Archived trajectory and readout enclosure under the declared forcing law",
            "history_sha256": HISTORY_DIGEST,
            "macrosteps": 32,
            "trajectory_points": 33,
            "readout_rows": 4,
            "output_tolerance": "1/10",
            "max_radius_strictly_above_tolerance": True,
            "max_radius_upper": "6/1",
            "useful_replay": False,
            "lean_commit": revision,
            "compiler_flags": flags,
            "proofs": receipts,
            "independent_host_approval": False,
        }
        (output / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        if destination.exists() or destination.is_symlink():
            raise ValueError("Replay destination appeared concurrently")
        output.rename(destination)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--destination", required=True, type=Path)
    parser.add_argument("--seconds", type=int, default=180)
    parser.add_argument("--memory-mib", type=int, default=24576)
    args = parser.parse_args()
    if args.seconds < 1 or args.memory_mib < 1:
        parser.error("Set positive time and memory limits")
    command = str(Path(args.lake).resolve()) if "/" in args.lake else args.lake
    result = replay(command, args.destination.absolute(), args.seconds, args.memory_mib)
    print(json.dumps({key: result[key] for key in ("macrosteps", "readout_rows", "useful_replay")}))


if __name__ == "__main__":
    main()
