#!/usr/bin/env python3
"""Replay an independently approved Water–Carbon original-role directory."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core import water_carbon_feedback_native as native  # noqa: E402
from geolean.core.budget import Budget, Limits  # noqa: E402
from geolean.core.errors import VerificationError, require  # noqa: E402
from geolean.core.lean_bridge import LeanInstallation  # noqa: E402
from tools.replay_scientific_chain import publish, write_json  # noqa: E402


def replay_candidate(args):
    destination = args.destination.absolute()
    require(not destination.exists() and not destination.is_symlink(), "WATER_CARBON_OUTPUT_EXISTS")
    budget = Budget(Limits(seconds=args.seconds))
    selected = native.read_selected(
        args.approval, args.approval_sha256, args.originals, args.claim, args.claim_sha256, budget=budget,
    )
    bundle = args.bundle.resolve()
    installation = LeanInstallation(
        bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
        environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
        expected_environment=args.environment_sha256, timeout=args.seconds, measure_compiler=True,
    )
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-water-carbon-", dir=destination.parent) as scratch:
        stage = Path(scratch)
        receipt = native.replay(selected, installation, stage, budget=budget)
        write_json(stage / "compiler-executions.json", installation.compiler_measurements)
        write_json(stage / "receipt.json", receipt)
        publish(stage, destination)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--originals", type=Path, required=True, help="Directory of approved role JSON files")
    parser.add_argument("--approval", type=Path, required=True, help="Canonical host-selected role and field approval")
    parser.add_argument("--approval-sha256", required=True, help="Independent digest of the approval bytes")
    parser.add_argument("--claim", type=Path, required=True, help="Original conditional balance and control claim")
    parser.add_argument("--claim-sha256", required=True, help="Independent digest of the claim bytes")
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--environment-sha256", required=True)
    parser.add_argument("--destination", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=1200)
    args = parser.parse_args()
    try:
        receipt = replay_candidate(args)
    except (OSError, VerificationError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps({"kernel_checked": receipt["kernel_checked"],
                      "compiled_original_replay": receipt["compiled_original_replay"],
                      "per_input_kernel_proof": receipt["per_input_kernel_proof"],
                      "conditional_status": receipt["conditional_status"],
                      "claim_sha256": receipt["claim_sha256"]}, sort_keys=True))


if __name__ == "__main__":
    main()
