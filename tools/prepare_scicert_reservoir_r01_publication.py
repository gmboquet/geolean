#!/usr/bin/env python3
"""Bind a SciCert Reservoir R01 archive and optionally stage its comparison proof."""

import argparse
from contextlib import ExitStack
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from geolean.core.codec import canonical
from geolean.core.errors import VerificationError, require
from geolean.core import reservoir_r01_publication as publication
from geolean.core.reservoir_r01_comparison_proof import stage
from geolean.core.reservoir_r01_dose_proof import stage_dose
from tools.prepare_scicert_reservoir_r01_request import _read


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", type=Path, required=True)
    for name in ("publication-sha256", "proof-request-sha256", "trust-sha256", "source-digest", "build-digest", "registry-digest"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--unavailable", action="append", default=[])
    parser.add_argument("--proof-output", type=Path)
    parser.add_argument("--thermal-report", type=Path, help="Stage the separately selected thermal execution report and dose proof")
    parser.add_argument("--thermal-report-sha256")
    args = parser.parse_args(argv)
    if (args.thermal_report is None) != (args.thermal_report_sha256 is None) or (args.thermal_report and not args.proof_output):
        parser.error("Use --thermal-report and --thermal-report-sha256 together with --proof-output")

    code = "RESERVOIR_R01_PUBLICATION_DIRECTORY"
    try:
        require(args.publication.name == publication.MANIFEST, code)
        with ExitStack() as opened:
            flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY
            package = os.open(args.publication.parent, flags)
            opened.callback(os.close, package)
            objects = os.open("objects", flags, dir_fd=package)
            opened.callback(os.close, objects)
            raw = _read(package, publication.MANIFEST, publication.r01._SELECTION_MAX)
            manifest = publication.manifest(raw, args.publication_sha256)
            inventory = manifest["files"]
            unavailable = frozenset(args.unavailable)

            def check_directory():
                require(set(os.listdir(package)) == {"objects", publication.MANIFEST}
                        and set(os.listdir(objects)) == {pin[7:] for pin in inventory}, code)

            check_directory()
            result, original, review = publication.bind(raw, publication_sha256=args.publication_sha256,
                proof_request_sha256=args.proof_request_sha256, trust_sha256=args.trust_sha256,
                candidate={name: getattr(args, name) for name in ("source_digest", "build_digest", "registry_digest")},
                original=lambda pin, size: _read(objects, pin[7:], size), unavailable=unavailable)
            check_directory()
            require(_read(package, publication.MANIFEST, publication.r01._SELECTION_MAX) == raw, code)
            thermal = None
            if args.thermal_report is not None:
                trust = publication._trust(original[manifest["roles"]["trust"]], args.trust_sha256)
                unavailable |= frozenset(trust)
                pin = args.thermal_report_sha256
                require(publication.r01._pin(pin) and pin not in {*inventory, *result["unopened_protected_sha256s"],
                        args.publication_sha256, args.trust_sha256, result["result_sha256"], *result["candidate"].values(),
                        *unavailable}, "RESERVOIR_R01_PUBLICATION_THERMAL_REPORT")
                parent = os.open(args.thermal_report.parent, flags)
                opened.callback(os.close, parent)
                thermal = _read(parent, args.thermal_report.name, publication.r01._LIMITS.bytes)
        if args.proof_output is not None:
            output = args.proof_output.absolute()
            require(not output.exists() and not output.is_symlink(), code)
            materials = stage(result, original, review)
            if thermal is not None:
                dose = stage_dose(result, original, thermal, args.thermal_report_sha256, unavailable=unavailable)
                require(all(materials[key] == dose[key] for key in materials.keys() & dose.keys()),
                        "RESERVOIR_R01_PROOF_ORIGINAL_CONFLICT")
                materials.update(dose)
            with TemporaryDirectory(prefix=".reservoir-r01-", dir=output.parent) as scratch:
                prepared = Path(scratch) / "prepared"
                prepared.mkdir()
                for name, data in materials.items():
                    (prepared / name).write_bytes(data)
                require(not output.exists() and not output.is_symlink(), code)
                prepared.rename(output)
        print(canonical(result, publication.r01._LIMITS).decode("ascii"))
    except (VerificationError, OSError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
