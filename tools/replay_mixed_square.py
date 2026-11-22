#!/usr/bin/env python3
"""Replay the retained two-cell numerical report and exact-request controls."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core.budget import Budget, Limits  # noqa: E402
from geolean.core.codec import raw_digest  # noqa: E402
from geolean.core.errors import VerificationError  # noqa: E402
from geolean.core.lean_bridge import LeanInstallation  # noqa: E402
from geolean.core.mixed_square_native import replay  # noqa: E402

FIXTURES = ROOT / "tests/fixtures/e2e_two_cell"
REPORT_SHA = "sha256:0eb53500ca6e98ad4a68f24c2e90434dde5bc22b05e2bc05d1a131a59a76530b"
REQUEST_SHA = "sha256:a2ac87d7d7d36907b7bbdaae7b9ada10c587d530598be9f2094e98f2c4fce1f8"


def _replace_field(raw, old, new, expected_count):
    if raw.count(old) != expected_count:
        raise ValueError(f"Fixture mutation does not address the intended field: {old!r}")
    return raw.replace(old, new)


def _request_controls(request):
    return (
        ("changed_separate_request",
         _replace_field(request, b'"energy_error_bound": "2/1"', b'"energy_error_bound": "3/1"', 1)),
        ("changed_request_material",
         _replace_field(request, b'"tensor": [\n          [\n            "1/1"',
                        b'"tensor": [\n          [\n            "2/1"', 2)),
        ("changed_request_boundary",
         _replace_field(request, b'"kind": "neumann/v1"', b'"kind": "dirichlet/v1"', 2)),
        ("changed_request_qoi_weights", _replace_field(request, b'"1/2"', b'"3/4"', 1)),
    )


def replay_fixtures(bundle, expected, destination, seconds):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Replay destination already exists")
    report = (FIXTURES / "numerical_result.json").read_bytes()
    request = (FIXTURES / "request.json").read_bytes()
    if (raw_digest(report), raw_digest(request)) != (REPORT_SHA, REQUEST_SHA):
        raise ValueError("Retained two-cell fixture identity mismatch")
    installation = LeanInstallation(
        bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
        environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
        expected_environment=expected, timeout=seconds, measure_compiler=True,
    )

    def run(original, goal, path):
        return replay(
            original, goal, installation, path,
            coordinate_radius=Fraction(3, 16), discrete_output=Fraction(3, 32),
            lower=Fraction(-125, 64), upper=Fraction(131, 64),
            budget=Budget(Limits(seconds=seconds)),
        )

    wrong_report = _replace_field(report, b'"lower": "-125/64"', b'"lower": "0/1"', 2)
    changed_request = "error: decodeRequest: kernel confirmed request substitution"
    cases = [
        ("substituted_published_qoi", wrong_report, request,
         "error: checkPublished: kernel confirmed published-bound substitution"),
        *((name, report, goal, changed_request) for name, goal in _request_controls(request)),
    ]
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-mixed-square-", dir=destination.parent) as scratch:
        output = Path(scratch) / "replay"
        positive = run(report, request, output / "original" / "Proof.lean")
        controls = {}
        for name, original, goal, diagnostic in cases:
            proof = output / name / "Proof.lean"
            try:
                run(original, goal, proof)
            except VerificationError as error:
                if (error.code != "INPUT_KERNEL_REJECTED"
                        or not any(line.endswith(diagnostic) for line in error.message.splitlines())):
                    raise
                controls[name] = {
                    "report_sha256": raw_digest(original),
                    "request_sha256": raw_digest(goal),
                    "generated_source_sha256": raw_digest(proof.read_bytes()),
                    "diagnostic": error.diagnostic(),
                }
            else:
                raise RuntimeError(f"Negative control {name} was accepted")
        result = {
            "format": "geolean-retained-two-cell-fem-replay/1",
            "scope": "Original archived affine-remapped numerical report and separate FEM request",
            "upstream_artifact_commit": "a7d57c3c9e264bf351ec46170463d82f959c2515",
            "upstream_archive_sha256": "sha256:2ef0da84570a4575c6927d4afa246ebf303d4c63d0762a688f122502515b2e5d",
            "runner_sha256": raw_digest(Path(__file__).read_bytes()),
            "original": positive,
            "controls": controls,
            "input_compiler_processes": [
                row for row in installation.compiler_measurements if row["kind"] == "input"
            ],
        }
        (output / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        if destination.exists() or destination.is_symlink():
            raise ValueError("Replay destination appeared concurrently")
        output.rename(destination)
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", required=True, type=Path, help="Host-selected proof environment bundle")
    parser.add_argument("--expected", required=True, help="Independent SHA-256 pin of the manifest")
    parser.add_argument("--destination", required=True, type=Path, help="Fresh output directory")
    parser.add_argument("--seconds", type=int, default=360, help="Wall budget per replay")
    args = parser.parse_args()
    result = replay_fixtures(args.bundle.resolve(), args.expected, args.destination.absolute(), args.seconds)
    print(json.dumps({"accepted": result["original"]["theorem"], "rejected": list(result["controls"])}))


if __name__ == "__main__":
    main()
