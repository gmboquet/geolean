#!/usr/bin/env python3
"""Replay a historical identification claim over one selected original study."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools.replay_e2e_forward import read_candidate
from geolean.core import shared_study_native
from geolean.core.budget import Budget, Limits
from geolean.core.errors import VerificationError, require
from geolean.core.lean_bridge import LeanInstallation


def replay_candidate(args):
    destination = args.destination.absolute()
    require(not destination.exists() and not destination.is_symlink(), "IDENTIFICATION_OUTPUT_EXISTS")
    budget = Budget(Limits(seconds=args.seconds))
    forward, selection = read_candidate(
        args.forward_inventory, args.forward_inventory_sha256, args.forward_request, args.forward_request_sha256,
        args.forward_source_map, budget=budget,
    )
    bundle = args.bundle.resolve()
    installation = LeanInstallation(
        bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
        environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
        expected_environment=args.expected, timeout=args.seconds, measure_compiler=True,
    )
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-identification-", dir=destination.parent) as scratch:
        output = Path(scratch) / "replay"
        staged_options = {"staged_interface": True} if getattr(args, "staged_interface", False) else {}
        receipt = shared_study_native.replay(
            args.inverse_inventory, args.inverse_inventory_sha256, args.inverse_request_sha256,
            forward, selection.get("custody"), selection.get("requested_fem_bounds"),
            installation, output / "Proof.lean", budget=budget,
            proof_request=args.inverse_request, expected_identification=args.identification_sha256,
            forward_inventory=args.forward_inventory, expected_forward_inventory=args.forward_inventory_sha256,
            **staged_options,
        )
        receipt["selection"] = {
            "forward_inventory_sha256": args.forward_inventory_sha256,
            "forward_request_sha256": args.forward_request_sha256,
            "forward_source_map_sha256": selection["producer_source_map_sha256"],
            "forward_source_commit": selection["source_commit"],
            "identification_sha256": args.identification_sha256,
        }
        (output / "report.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        require(not destination.exists() and not destination.is_symlink(), "IDENTIFICATION_OUTPUT_EXISTS")
        output.rename(destination)
    return receipt


def add_selection_arguments(parser):
    files = (
        ("--forward-inventory", "Original forward-original-inputs.json"),
        ("--forward-request", "Original forward proof request"),
        ("--forward-source-map", "Original role map selected by the forward request"),
        ("--inverse-inventory", "Original geolean-original-inputs.json"),
        ("--inverse-request", "Original shared-study inverse proof request"),
        ("--bundle", "Approved proof environment bundle"),
        ("--destination", "Fresh output directory"),
    )
    for flag, help_text in files:
        parser.add_argument(flag, required=True, type=Path, help=help_text)
    digests = (
        ("--forward-inventory-sha256", "Independently selected forward inventory digest"),
        ("--forward-request-sha256", "Independently selected forward request digest"),
        ("--inverse-inventory-sha256", "Independently selected inverse inventory digest"),
        ("--inverse-request-sha256", "Independently selected inverse request digest"),
        ("--identification-sha256", "Independently selected original identification file digest"),
        ("--expected", "Independently selected proof environment digest"),
    )
    for flag, help_text in digests:
        parser.add_argument(flag, required=True, help=help_text)
    parser.add_argument("--seconds", type=int, default=1200, help="Replay wall budget in seconds")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    add_selection_arguments(parser)
    parser.add_argument("--staged-interface", action="store_true",
                        help="Check the candidate-indexed theorem that consumes separate formal proof equations")
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    try:
        receipt = replay_candidate(args)
    except VerificationError as error:
        parser.exit(1, f"{error}\n")
    result = "staged_interface_checked" if args.staged_interface else "accepted"
    print(json.dumps({result: receipt["theorem"], "identification_sha256": args.identification_sha256}))


if __name__ == "__main__":
    main()
