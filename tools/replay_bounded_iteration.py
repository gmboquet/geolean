#!/usr/bin/env python3
"""Replay the three repository-owned bounded-iteration fixtures in GeoLean."""
import argparse
import json
from pathlib import Path
import re
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core.budget import Budget, Limits  # noqa: E402
from geolean.core.codec import raw_digest  # noqa: E402
from geolean.core.errors import VerificationError  # noqa: E402
from geolean.core.identity import build_identity  # noqa: E402
from geolean.core.lean_bridge import LeanInstallation  # noqa: E402
from geolean.core.owned_kernel import check_owned_source  # noqa: E402
from geolean.core.proof_environment import file_hash  # noqa: E402

ARCHIVE_PREFIX = "release/parallel-runs/PP02/2026-11-19-bounded-iteration"
CASES = ("for_accumulation", "while_bound_once", "while_exhaustion")
MODULE = "GeoLean.Language.V1.CompilerIteration"
ORIGINAL = re.compile(r"^def original : List UInt8 := (\[[0-9, ]+\])$", re.MULTILINE)


def fixture(archive, case):
    def read(filename):
        name = f"{ARCHIVE_PREFIX}/{case}/{filename}"
        member = archive.getmember(name)
        if not member.isfile():
            raise ValueError(f"Invalid retained fixture {name}")
        with archive.extractfile(member) as stream:
            return stream.read()

    source = read("source.sci")
    proof = read("proof.lean")
    reference = read("reference.json")
    packet = proof.decode("utf-8").replace("SciCert.", "GeoLean.")
    origin = ORIGINAL.search(packet)
    if origin is None or bytes(json.loads(origin[1])) != source:
        raise ValueError(f"The proof template does not bind {case}'s exact source")
    audits = tuple(re.findall(r"^#print axioms (\S+)$", packet, re.MULTILINE))
    return source, proof, reference, packet, audits


def replay(bundle, expected, destination, seconds):
    destination = destination.absolute()
    if destination.exists() or destination.is_symlink():
        raise ValueError("Replay destination already exists")
    bundle = bundle.resolve()
    data = bundle / "data"
    provenance = ROOT / "provenance/source.json"
    provenance_raw = provenance.read_bytes()
    source_record = json.loads(provenance_raw)
    archive_path = ROOT / source_record["replay_archive"]["path"]
    archive_sha = file_hash(archive_path)
    if archive_sha != "sha256:" + source_record["replay_archive"]["sha256"]:
        raise ValueError("Retained fixture archive digest mismatch")
    checker_sha = build_identity()
    runner_path = Path(__file__).resolve()
    runner_sha = file_hash(runner_path)
    installation = LeanInstallation(
        data / "toolchain/bin/lean", data / "project/.lake/packages",
        environment_root=data, environment_manifest=bundle / "manifest.json",
        expected_environment=expected, timeout=seconds,
    )
    destination.parent.mkdir(parents=True, exist_ok=True)

    def check(packet, path, names):
        return check_owned_source(
            installation, [MODULE], [MODULE + ".translation_preserves"],
            names, packet, path, Budget(Limits(seconds=seconds)),
        )

    with tempfile.TemporaryDirectory(prefix=".geolean-iteration-", dir=destination.parent) as temporary, \
            tarfile.open(archive_path, "r:gz") as archive:
        output = Path(temporary) / "replay"
        output.mkdir()
        cases = {}
        for case in CASES:
            source, original_proof, reference, packet, names = fixture(archive, case)
            folder = output / case
            result = check(packet, folder / "Proof.lean", names)
            if result["checker_build"] != checker_sha:
                raise ValueError("GeoLean source changed during fixture replay")
            (folder / "source.sci").write_bytes(source)
            (folder / "reference.json").write_bytes(reference)
            cases[case] = {
                "original_source_sha256": raw_digest(source),
                "upstream_proof_sha256": raw_digest(original_proof),
                "retained_reference_sha256": raw_digest(reference),
                "proof": result,
            }

        source, _, _, packet, names = fixture(archive, "for_accumulation")
        mutated = source.replace(b"20[mm]", b"21[mm]", 1)
        wrong_source = ORIGINAL.sub(lambda m: m[0].replace(m[1], str(list(mutated)), 1), packet)
        wrong_result = packet.replace(
            "execute limits ir = some expected := by decide +kernel",
            "execute limits ir = none := by decide +kernel",
            1,
        )
        controls = {}
        for name, changed in (("changed_source", wrong_source), ("wrong_result", wrong_result)):
            if changed == packet:
                raise ValueError(f"Negative control {name} has no mutation")
            try:
                check(changed, output / name / "Proof.lean", names)
            except VerificationError as error:
                if error.code != "INPUT_KERNEL_REJECTED" or "false" not in error.message.lower():
                    raise
                controls[name] = {"diagnostic": error.diagnostic(), "proof_source_sha256": raw_digest(changed.encode())}
            else:
                raise RuntimeError(f"Negative control {name} was accepted")
        if (build_identity() != checker_sha or provenance.read_bytes() != provenance_raw
                or file_hash(archive_path) != archive_sha
                or file_hash(runner_path) != runner_sha):
            raise ValueError("Replay source changed during fixture replay")
        report = {
            "format": "geolean-bounded-iteration-fixture-replay/1",
            "scope": "Three retained bounded-iteration fixtures replayed through GeoLean's owned proof runtime",
            "upstream_commit": source_record["upstream_commit"],
            "upstream_archive_sha256": "sha256:" + source_record["archive"]["sha256"],
            "replay_archive_sha256": archive_sha,
            "runner_sha256": runner_sha,
            "checker_build": checker_sha,
            "proof_environment": installation.proof_environment.receipt(),
            "cases": cases,
            "controls": controls,
        }
        (output / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        if destination.exists() or destination.is_symlink():
            raise ValueError("Replay destination appeared concurrently")
        output.rename(destination)
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", required=True, type=Path, help="Host-selected proof environment bundle")
    parser.add_argument("--expected", required=True, help="Independent SHA-256 pin of its manifest")
    parser.add_argument("--destination", required=True, type=Path, help="Fresh output directory")
    parser.add_argument("--seconds", type=int, default=180, help="Wall budget per replay")
    args = parser.parse_args()
    report = replay(args.bundle, args.expected, args.destination, args.seconds)
    print(json.dumps({"accepted_cases": list(report["cases"]), "rejected_controls": list(report["controls"])}))


if __name__ == "__main__":
    main()
