#!/usr/bin/env python3
"""Prepare a scoped Reservoir R01 original-input binding for proof review."""

import argparse
from contextlib import ExitStack
import os
from pathlib import Path
import stat

from geolean.core.codec import canonical
from geolean.core.errors import VerificationError, require
from geolean.core.reservoir_r01_comparison_proof import stage
from geolean.core.reservoir_r01_dose_proof import stage_dose
from geolean.core.reservoir_r01_request import bind, _LIMITS, _SELECTION_MAX


def _read(directory, relative, maximum):
    """Open a pinned, non-aliased path through the host-selected directory."""
    flags = os.O_RDONLY | os.O_NOFOLLOW
    code = "RESERVOIR_R01_REQUEST_FILE"
    *parents, name = Path(relative).parts
    with ExitStack() as opened:
        parent = directory
        for part in parents:
            parent = os.open(part, flags | os.O_DIRECTORY, dir_fd=parent)
            opened.callback(os.close, parent)
        stream = opened.enter_context(os.fdopen(os.open(name, flags | os.O_NONBLOCK, dir_fd=parent), "rb"))
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and 0 < before.st_size <= maximum, code, relative)
        raw = stream.read(before.st_size + 1)
        after = os.stat(name, dir_fd=parent, follow_symlinks=False)
        identities = ("st_dev", "st_ino", "st_mode", "st_nlink", "st_size", "st_mtime_ns", "st_ctime_ns")
        require(len(raw) == before.st_size and all(getattr(before, key) == getattr(after, key) for key in identities),
                code, relative)
        return raw


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("selection", "review", "checker-source"):
        parser.add_argument("--" + name, type=Path, required=True)
    for name in ("selection-sha256", "review-sha256", "proof-request-sha256", "trust-sha256", "source-digest",
                 "build-digest", "registry-digest"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--unavailable", action="append", default=[])
    parser.add_argument("--proof-output", type=Path, help="Write the exact score originals and Lean proof to a new directory")
    parser.add_argument("--thermal-report", type=Path, help="Include the independently selected thermal execution report and dose proof")
    parser.add_argument("--thermal-report-sha256")
    args = parser.parse_args(argv)
    if (args.thermal_report is None) != (args.thermal_report_sha256 is None) or (args.thermal_report and not args.proof_output):
        parser.error("Use --thermal-report and --thermal-report-sha256 together with --proof-output")

    try:
        with ExitStack() as opened:
            def selected(path):
                fd = os.open(path.parent, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY)
                opened.callback(os.close, fd)
                return fd

            root = selected(args.selection)
            measured = {}

            def original(ref, limit):
                data = _read(root, ref["path"], limit)
                if args.proof_output is not None:
                    measured[ref["sha256"]] = data
                return data

            review = _read(selected(args.review), args.review.name, _LIMITS.bytes)
            record = bind(_read(root, args.selection.name, _SELECTION_MAX), review,
                          selection_sha256=args.selection_sha256, review_sha256=args.review_sha256,
                          proof_request_sha256=args.proof_request_sha256, trust_sha256=args.trust_sha256,
                          candidate={name: getattr(args, name) for name in ("source_digest", "build_digest", "registry_digest")},
                          checker_source=_read(selected(args.checker_source), args.checker_source.name, _SELECTION_MAX),
                          read_original=original,
                          unavailable=frozenset(args.unavailable))
            if args.proof_output is not None:
                materials = stage(record, measured, review)
                if args.thermal_report is not None:
                    thermal = _read(selected(args.thermal_report), args.thermal_report.name, _LIMITS.bytes)
                    dose = stage_dose(record, measured, thermal, args.thermal_report_sha256,
                                      unavailable=frozenset(args.unavailable))
                    require(all(materials[key] == dose[key] for key in materials.keys() & dose.keys()),
                            "RESERVOIR_R01_PROOF_ORIGINAL_CONFLICT")
                    materials.update(dose)
        if args.proof_output is not None:
            args.proof_output.mkdir()
            for name, data in materials.items():
                with (args.proof_output / name).open("xb") as stream:
                    stream.write(data)
        print(canonical(record, _LIMITS).decode("ascii"))
    except (VerificationError, OSError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
