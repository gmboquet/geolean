#!/usr/bin/env python3
"""Replay the archived controlled-study observations and substitution controls."""

import argparse
from dataclasses import dataclass, replace
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core.budget import Budget, Limits  # noqa: E402
from geolean.core.codec import canonical, decode, raw_digest  # noqa: E402
from geolean.core.lean_bridge import LeanInstallation  # noqa: E402
from geolean.core.observation_native import prove_refusal, replay  # noqa: E402

FIXTURES = ROOT / "tests/fixtures/e2e_observations"
ARCHIVED = (
    ("protocol.json", "fa3eeb56756f179f8b530f67c7ee6ca8c7850244a6bf936bcdbd3041deaf8d04"),
    ("context.json", "8e1e104c6baf391156feec327d802ddbc00b142a21d2a32d155ed8b5f4b292cc"),
    ("chronology.csv", "86686573edbf97a98d69ac98d332c4622735d173b1ec3ae2b0fff6bd5fa31fb8"),
    ("fossil_counts.csv", "83039fdef561256498cda81c9fe54a7b60d106d86ed866e774181eedaa9dbe1a"),
)


@dataclass(frozen=True)
class Inputs:
    protocol: bytes
    context: bytes
    chronology: bytes
    fossils: bytes
    publication: bytes

    def identities(self):
        return {name: raw_digest(raw) for name, raw in vars(self).items()}


def fixture():
    originals = []
    for filename, digest in ARCHIVED:
        raw = (FIXTURES / filename).read_bytes()
        if raw_digest(raw) != "sha256:" + digest:
            raise ValueError(f"Archived input identity mismatch for {filename}")
        originals.append(raw)
    return Inputs(*originals, (FIXTURES / "publication.json").read_bytes())


def mutations(inputs):
    epoch = decode(inputs.context)
    epoch["epoch_map"]["reference_epoch_ce"] = "1900/1"
    yield "world_epoch", replace(inputs, context=canonical(epoch))

    if inputs.fossils.count(b"fit-specimen-a") != 1:
        raise ValueError("Fossil custody mutation does not address the intended record")
    changed_fossils = inputs.fossils.replace(b"fit-specimen-a", b"fit-specimen-z")
    yield "specimen_bytes", replace(inputs, fossils=changed_fossils)

    bounds = decode(inputs.publication)
    bounds["count_bands"][0]["upper"] = bounds["count_bands"][0]["lower"]
    yield "narrowed_count_bound", replace(inputs, publication=canonical(bounds))

    protocol = decode(inputs.protocol)
    protocol["observation_laws"]["measurement_uncertainty"] = "Independent unregistered Gaussian measurement error."
    changed_protocol = canonical(protocol)
    context = decode(inputs.context)
    context["protocol"]["source_sha256"] = raw_digest(changed_protocol)
    yield "unregistered_uncertainty", replace(inputs, protocol=changed_protocol, context=canonical(context))


def replay_fixtures(bundle, expected, dest, seconds, *, fitted=False):
    if dest.exists() or dest.is_symlink():
        raise ValueError("Replay destination already exists")
    inputs = fixture()
    installation = LeanInstallation(
        bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
        environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
        expected_environment=expected, timeout=seconds, measure_compiler=True,
    )

    dest.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-observations-", dir=dest.parent) as scratch:
        output = Path(scratch) / "replay"
        original = replay(
            inputs.protocol, inputs.context, inputs.chronology, inputs.fossils, inputs.publication,
            installation, output / "original" / "Proof.lean", budget=Budget(Limits(seconds=seconds)), fitted=fitted,
        )
        controls = {}
        for name, changed in mutations(inputs):
            proof = output / name / "Proof.lean"
            refusal = prove_refusal(
                changed.protocol, changed.context, changed.chronology, changed.fossils, changed.publication,
                installation, proof, budget=Budget(Limits(seconds=seconds)), refusal=name,
            )
            controls[name] = {"inputs": changed.identities(), **refusal}
        report = {
            "format": "geolean-retained-observations-replay/1",
            "scope": "Frozen controlled date groups and conditional classified-count likelihoods",
            "upstream_commit": "70bedd863f9854d7c922280b2efc7a35a4ca5fca",
            "original": original,
            "controls": controls,
            "runner_sha256": raw_digest(Path(__file__).read_bytes()),
            "input_compiler_processes": [
                row for row in installation.compiler_measurements if row["kind"] == "input"
            ],
        }
        if fitted:
            report["scope"] += " with source-bound fitted count products"
        (output / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        if dest.exists() or dest.is_symlink():
            raise ValueError("Replay destination appeared concurrently")
        output.rename(dest)
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", required=True, type=Path, help="Host-selected proof environment bundle")
    parser.add_argument("--expected", required=True, help="Independent SHA-256 pin of the manifest")
    parser.add_argument("--destination", required=True, type=Path, help="Fresh output directory")
    parser.add_argument("--seconds", type=int, default=360, help="Wall budget per replay")
    parser.add_argument("--fitted", action="store_true", help="Also prove the fit and calibration count products")
    args = parser.parse_args()
    result = replay_fixtures(args.bundle.resolve(), args.expected, args.destination.absolute(), args.seconds,
                             fitted=args.fitted)
    print(json.dumps({"accepted": result["original"]["theorem"], "rejected": list(result["controls"])}))


if __name__ == "__main__":
    main()
