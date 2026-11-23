#!/usr/bin/env python3
"""Replay witnessed statistical coverage for one independently selected shared study."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import replay_e2e_forward
import replay_e2e_identification
from tools import replay_fixed_campaign, replay_witnessed_campaign
from geolean.core import shared_study_coverage_native
from geolean.core.budget import Budget, Limits
from geolean.core.codec import raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_bridge import LeanInstallation


def replay_candidate(args):
    destination = args.destination.absolute()
    require(not destination.exists() and not destination.is_symlink(), "SHARED_COVERAGE_OUTPUT_EXISTS")
    budget = Budget(Limits(seconds=args.seconds, nodes=250_000))
    paths = [Path(module.__file__).resolve() for module in (
        replay_e2e_forward, replay_e2e_identification, replay_fixed_campaign, replay_witnessed_campaign,
    )] + [Path(__file__).resolve()]
    helpers = {path.name: raw_digest(path.read_bytes()) for path in paths}
    forward, selection = replay_e2e_forward.read_candidate(
        args.forward_inventory, args.forward_inventory_sha256, args.forward_request, args.forward_request_sha256,
        args.forward_source_map, budget=budget,
    )
    bundle = args.bundle.resolve()
    installation = LeanInstallation(
        bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
        environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
        expected_environment=args.expected, timeout=args.seconds, measure_compiler=True,
    )

    def prepare(execution):
        pins = {role: getattr(args, f"{role}_sha256") for role in replay_witnessed_campaign.FILES}
        return replay_witnessed_campaign.prepare_originals(
            args.campaign_directory, pins, args.word_approval, args.word_approval_sha256, args.local_trust_sha256,
            execution=execution, statistics_pin=args.statistics_sha256,
        )

    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-study-coverage-", dir=destination.parent) as scratch:
        output = Path(scratch) / "replay"
        receipt = shared_study_coverage_native.replay(
            args.inverse_inventory, args.inverse_inventory_sha256, args.inverse_request_sha256,
            forward, selection["custody"], selection["requested_fem_bounds"], prepare,
            installation, output / "Proof.lean", budget=budget,
            proof_request=args.inverse_request, expected_identification=args.identification_sha256,
            forward_inventory=args.forward_inventory, expected_forward_inventory=args.forward_inventory_sha256,
        )
        require(all(raw_digest(path.read_bytes()) == helpers[path.name] for path in paths), "SHARED_COVERAGE_HELPER_CHANGED")
        receipt["host_selection"] = {
            "forward_inventory_sha256": args.forward_inventory_sha256,
            "forward_request_sha256": args.forward_request_sha256,
            "forward_source_map_sha256": selection["producer_source_map_sha256"],
            "forward_source_commit": selection["source_commit"],
            "inverse_inventory_sha256": args.inverse_inventory_sha256,
            "inverse_request_sha256": args.inverse_request_sha256,
            "identification_sha256": args.identification_sha256,
        }
        receipt["host_helper_sources"] = helpers
        (output / "report.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        require(not destination.exists() and not destination.is_symlink(), "SHARED_COVERAGE_OUTPUT_EXISTS")
        output.rename(destination)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    replay_e2e_identification.add_selection_arguments(parser)
    parser.add_argument("--campaign-directory", required=True, type=Path, help="Selected original campaign publication")
    parser.add_argument("--word-approval", required=True, type=Path, help="Original word-source approval")
    for role in (*replay_witnessed_campaign.FILES, "statistics", "word-approval", "local-trust"):
        parser.add_argument(f"--{role}-sha256", required=True, help=f"Independently selected {role} identity")
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    try:
        receipt = replay_candidate(args)
    except (VerificationError, ValueError, OSError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps({"theorem": receipt["theorem"], "destination": str(args.destination)}))


if __name__ == "__main__":
    main()
