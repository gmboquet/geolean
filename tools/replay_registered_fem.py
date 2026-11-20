#!/usr/bin/env python3
"""Replay the exact registered FEM, trajectory, and published stage bounds."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core.budget import Budget, Limits  # noqa: E402
from geolean.core.lean_bridge import LeanInstallation  # noqa: E402
from geolean.core.registered_fem_native import replay  # noqa: E402

DOCUMENTS = ("numerical", "request", "registration", "affine-source", "history", "publication")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in DOCUMENTS:
        parser.add_argument("--" + name, required=True, type=Path)
    for name in ("coordinate-radius", "discrete-output", "lower", "upper"):
        parser.add_argument("--" + name, required=True, type=Fraction)
    parser.add_argument("--bundle", required=True, type=Path)
    parser.add_argument("--expected", required=True, help="Independent proof-environment manifest pin")
    parser.add_argument("--destination", required=True, type=Path)
    parser.add_argument("--seconds", type=int, default=1200, help="Total proof budget in seconds")
    args = parser.parse_args()
    limits = Limits(seconds=args.seconds)
    original_documents = []
    for name in DOCUMENTS:
        path = getattr(args, name.replace("-", "_"))
        with path.open("rb") as stream:
            original_documents.append(stream.read(limits.bytes + 1))
    dest = args.destination.absolute()
    if dest.exists() or dest.is_symlink():
        parser.error("Replay destination already exists")

    bundle = args.bundle.resolve()
    installation = LeanInstallation(
        bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
        environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
        expected_environment=args.expected, timeout=args.seconds, measure_compiler=True,
    )
    dest.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-registered-fem-", dir=dest.parent) as scratch:
        output = Path(scratch) / "replay"
        receipt = replay(
            *original_documents, installation, output / "Proof.lean",
            coordinate_radius=args.coordinate_radius, discrete_output=args.discrete_output,
            lower=args.lower, upper=args.upper, budget=Budget(limits),
        )
        (output / "report.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        if dest.exists() or dest.is_symlink():
            raise RuntimeError("Replay destination appeared concurrently")
        output.rename(dest)
    print(json.dumps({"accepted": receipt["theorem"], "useful": receipt["useful"]}))


if __name__ == "__main__":
    main()
