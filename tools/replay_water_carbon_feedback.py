#!/usr/bin/env python3
"""Replay Water–Carbon feedback from an approved role directory or a staged signed request."""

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
from geolean.core.water_carbon_signed_feedback import select_feedback_replay_files, select_feedback_statement  # noqa: E402
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs  # noqa: E402
from tools.replay_scientific_chain import publish, write_json  # noqa: E402


def replay_candidate(args):
    destination = args.destination.absolute()
    require(not destination.exists() and not destination.is_symlink(), "WATER_CARBON_OUTPUT_EXISTS")
    budget = Budget(Limits(seconds=args.seconds))
    signed_request = getattr(args, "signed_request", None)
    signed_inputs = None
    if signed_request is None:
        selected = native.read_selected(
            args.approval, args.approval_sha256, args.originals, args.claim, args.claim_sha256, budget=budget,
        )
    else:
        with open_signed_replay_inputs(signed_request, budget=budget) as inputs:
            request = inputs.request
            require(request["proof_environment_sha256"] == args.environment_sha256, "WATER_CARBON_SIGNED_ENVIRONMENT")
            selected = select_feedback_replay_files(inputs, budget=budget)
            statement = select_feedback_statement(inputs, selected, budget=budget)
            signed_inputs = {
                "request_sha256": inputs.request_sha256,
                "publication_sha256": request["inputs"]["publication"],
                "link_graph_sha256": request["inputs"]["link_graph"],
            }
            expected_compiler = request["compiler_sha256"]
    bundle = args.bundle.resolve()
    installation = LeanInstallation(
        bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
        environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
        expected_environment=args.environment_sha256, timeout=args.seconds, measure_compiler=True,
    )
    if signed_inputs is not None:
        require(installation.compiler_digest == expected_compiler, "WATER_CARBON_SIGNED_COMPILER")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-water-carbon-", dir=destination.parent) as scratch:
        stage = Path(scratch)
        if signed_inputs is None:
            receipt = native.replay(selected, installation, stage, budget=budget)
        else:
            receipt = native.replay_projected(selected, installation, stage, budget=budget, statement=statement)
            receipt["signed_feedback_input"] = signed_inputs
        write_json(stage / "compiler-executions.json", installation.compiler_measurements)
        write_json(stage / "receipt.json", receipt)
        publish(stage, destination)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--originals", type=Path, help="Directory of approved role JSON files")
    inputs.add_argument("--signed-request", type=Path, help="Host-staged request for a projected feedback claim")
    parser.add_argument("--approval", type=Path, help="Canonical host-selected role and field approval")
    parser.add_argument("--approval-sha256", help="Independent digest of the approval bytes")
    parser.add_argument("--claim", type=Path, help="Original conditional balance and control claim")
    parser.add_argument("--claim-sha256", help="Independent digest of the claim bytes")
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--environment-sha256", required=True)
    parser.add_argument("--destination", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=1200)
    args = parser.parse_args()
    legacy = (args.approval, args.approval_sha256, args.claim, args.claim_sha256)
    if args.originals is not None and any(value is None for value in legacy):
        parser.error("--originals requires --approval, --approval-sha256, --claim and --claim-sha256")
    if args.signed_request is not None and any(value is not None for value in legacy):
        parser.error("--signed-request selects its own role approvals and generates the claim")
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
