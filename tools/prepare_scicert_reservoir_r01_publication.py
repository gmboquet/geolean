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
from tools.prepare_scicert_reservoir_r01_request import _read


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", type=Path, required=True)
    for name in ("publication-sha256", "proof-request-sha256", "trust-sha256", "source-digest", "build-digest", "registry-digest"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--unavailable", action="append", default=[])
    parser.add_argument("--proof-output", type=Path)
    args = parser.parse_args(argv)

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
            inventory = publication.manifest(raw, args.publication_sha256)["files"]

            def check_directory():
                require(set(os.listdir(package)) == {"objects", publication.MANIFEST}
                        and set(os.listdir(objects)) == {pin[7:] for pin in inventory}, code)

            check_directory()
            result, original, review = publication.bind(raw, publication_sha256=args.publication_sha256,
                proof_request_sha256=args.proof_request_sha256, trust_sha256=args.trust_sha256,
                candidate={name: getattr(args, name) for name in ("source_digest", "build_digest", "registry_digest")},
                original=lambda pin, size: _read(objects, pin[7:], size), unavailable=frozenset(args.unavailable))
            check_directory()
            require(_read(package, publication.MANIFEST, publication.r01._SELECTION_MAX) == raw, code)
        if args.proof_output is not None:
            output = args.proof_output.absolute()
            require(not output.exists() and not output.is_symlink(), code)
            materials = stage(result, original, review)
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
