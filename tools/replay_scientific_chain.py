#!/usr/bin/env python3
"""Replay an independently selected original scientific chain with GeoLean."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core import scientific_chain_native as native  # noqa: E402
from geolean.core.budget import Budget, Limits  # noqa: E402
from geolean.core.codec import raw_digest  # noqa: E402
from geolean.core.errors import VerificationError, require  # noqa: E402
from geolean.core.lean_bridge import LeanInstallation  # noqa: E402


def read_original(path, maximum):
    require(path.is_file(), "SCIENTIFIC_INPUT_FILE", str(path))
    with path.open("rb") as stream:
        data = stream.read(maximum + 1)
    require(len(data) <= maximum, "SCIENTIFIC_INPUT_BYTES", str(path))
    return data


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n", encoding="utf-8")


def publish(stage, destination):
    try:
        destination.mkdir(mode=0o700)
    except FileExistsError:
        raise VerificationError("SCIENTIFIC_OUTPUT_EXISTS", str(destination)) from None
    moved = []
    try:
        receipt = stage / "receipt.json"
        for item in sorted(stage.iterdir()):
            if item != receipt:
                item.rename(destination / item.name)
                moved.append(item)
        receipt.rename(destination / receipt.name)
    except BaseException:
        for item in reversed(moved):
            (destination / item.name).rename(item)
        destination.rmdir()
        raise


def replay_candidate(args):
    destination = args.destination.absolute()
    require(not destination.exists() and not destination.is_symlink(), "SCIENTIFIC_OUTPUT_EXISTS")
    budget = Budget(Limits(seconds=args.seconds))
    roles = ("source", "request", "physics")
    expected = {role: getattr(args, role + "_sha256") for role in roles}
    originals = {role: read_original(getattr(args, role), 1_048_576) for role in roles}
    require(all(raw_digest(raw) == expected[role] for role, raw in originals.items()),
            "SCIENTIFIC_ORIGINAL_IDENTITY")
    attachments = {}
    require(len(args.attachment) <= 512, "SCIENTIFIC_ATTACHMENT_SET")
    for pin, name in args.attachment:
        require(pin not in attachments, "SCIENTIFIC_ATTACHMENT_SET", pin)
        raw = read_original(Path(name), 1_048_576)
        require(raw_digest(raw) == pin, "SCIENTIFIC_ATTACHMENT_IDENTITY", pin)
        attachments[pin] = raw

    bundle = args.bundle.resolve()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-scientific-chain-", dir=destination.parent) as scratch:
        stage = Path(scratch)
        installation = LeanInstallation(
            bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
            environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
            expected_environment=args.environment_sha256, timeout=args.seconds, measure_compiler=True,
            artifact_directory=stage / "imports" if args.retain_imports else None,
        )
        proof = stage / "Proof.lean"
        receipt = native.replay(
            originals["source"], originals["request"], originals["physics"], attachments, expected,
            installation, proof, budget=budget, refusal=args.expect_refusal,
        )
        inputs = stage / "originals"
        inputs.mkdir()
        for role, data in originals.items():
            (inputs / f"{role}.json").write_bytes(data)
        assets = inputs / "attachments"
        assets.mkdir()
        for pin, data in attachments.items():
            (assets / pin.removeprefix("sha256:")).write_bytes(data)
        write_json(stage / "compiler-executions.json", installation.compiler_measurements)
        write_json(stage / "receipt.json", receipt)
        publish(stage, destination)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("source", "request", "physics"):
        parser.add_argument(f"--{role}", required=True, type=Path)
        parser.add_argument(f"--{role}-sha256", required=True)
    parser.add_argument("--attachment", nargs=2, metavar=("SHA256", "FILE"), action="append", default=[])
    parser.add_argument("--bundle", required=True, type=Path)
    parser.add_argument("--environment-sha256", required=True)
    parser.add_argument("--destination", required=True, type=Path)
    parser.add_argument("--seconds", type=int, default=1200)
    parser.add_argument("--expect-refusal", action="store_true")
    parser.add_argument("--retain-imports", action="store_true",
                        help="Publish the owned import sources, objects and manifest under imports/")
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    try:
        receipt = replay_candidate(args)
    except (OSError, VerificationError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps({"refused": receipt["refused"], "report_sha256": receipt["report_sha256"]}))


if __name__ == "__main__":
    main()
