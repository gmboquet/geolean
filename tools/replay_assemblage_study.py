#!/usr/bin/env python3
"""Verify and archive one selected original fossil assemblage study."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core import assemblage_study_native as native  # noqa: E402
from geolean.core.budget import Budget, Limits  # noqa: E402
from geolean.core.codec import raw_digest  # noqa: E402
from geolean.core.errors import VerificationError, require  # noqa: E402
from geolean.core.lean_bridge import LeanInstallation  # noqa: E402
from geolean.core.store import ContentStore, StoredAttachments  # noqa: E402


class _RecordingAttachments(StoredAttachments):
    def __init__(self, store):
        super().__init__(store)
        self.originals = {}

    def get_bounded(self, key, maximum_bytes):
        raw = super().get_bounded(key, maximum_bytes)
        if raw is not None:
            self.originals[key] = raw
        return raw


def prepare_study(manifest_path, expected_manifest, store_path, *, budget, refusal=None):
    """Resolve only the approved roles and retain their measured bytes."""
    require(manifest_path.is_file(), "ASSEMBLAGE_MANIFEST_FILE")
    maximum = min(budget.limits.bytes, native.SOURCE_LIMIT) // 2
    with manifest_path.open("rb") as stream:
        manifest = stream.read(maximum + 1)
    require(len(manifest) <= maximum, "BYTE_LIMIT")
    require(store_path.is_dir(), "ASSEMBLAGE_ATTACHMENT_STORE")
    attachments = _RecordingAttachments(ContentStore(store_path))
    native.render_source(manifest, expected_manifest, attachments, budget=budget, refusal=refusal)
    return manifest, attachments.originals


def _json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("utf-8")


def _input_execution(installation, evidence):
    pin = evidence.get("compiler_execution_sha256")
    rows = installation.compiler_measurements
    require(type(pin) is str and type(rows) is list, "ASSEMBLAGE_EXECUTION_MISSING")
    selected = [row for row in rows if row["kind"] == "input" and row["execution_sha256"] == pin]
    require(len(selected) == 1, "ASSEMBLAGE_EXECUTION_MISSING")
    row = selected[0]
    identity = {key: value for key, value in row.items() if key != "execution_sha256"}
    raw = json.dumps(identity, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")
    require(raw_digest(raw) == pin and row["returncode"] == 0 and not row["timed_out"]
            and row["source_sha256"] == evidence["proof_source_sha256"]
            and row["object_sha256"] == evidence["proof_object_sha256"]
            and row["compiler_sha256"] == evidence["input_command"]["compiler_sha256"]
            and row["diagnostics_sha256"] == raw_digest(evidence["input_diagnostics"].encode("utf-8"))
            and row["environment_sha256"] == evidence["proof_environment"]["manifest_sha256"],
            "ASSEMBLAGE_EXECUTION_IDENTITY")
    return row


def _publish(stage, destination):
    # Reserve the final directory exclusively. Its receipt is the completion marker.
    try:
        destination.mkdir(mode=0o700)
    except FileExistsError:
        raise VerificationError("ASSEMBLAGE_ARCHIVE_EXISTS") from None
    moved = []
    receipt = stage / "receipt.json"
    try:
        for item in sorted(stage.iterdir()):
            if item == receipt:
                continue
            item.rename(destination / item.name)
            moved.append(item)
        receipt.rename(destination / receipt.name)
    except BaseException:
        for item in reversed(moved):
            (destination / item.name).rename(item)
        destination.rmdir()
        raise


def archive_replay(manifest, expected_manifest, originals, installation, destination, *, budget, refusal=None):
    """Publish one complete replay or refusal archive at a fresh path."""
    require(not destination.exists() and not destination.is_symlink(), "ASSEMBLAGE_ARCHIVE_EXISTS")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-assemblage-", dir=destination.parent) as scratch:
        stage = Path(scratch)
        proof = stage / "Proof.lean"
        args = (manifest, expected_manifest, originals, installation, proof)
        if refusal is None:
            receipt = native.replay(*args, budget=budget)
            (stage / "report.json").write_bytes(native.retained_report_bytes(receipt))
        else:
            receipt = native.prove_refusal(*args, budget=budget, refusal=refusal)
        evidence = receipt["kernel_evidence"]
        execution = _input_execution(installation, evidence)
        (stage / "compiler-execution.json").write_bytes(_json_bytes(execution))
        (stage / "selected-manifest.json").write_bytes(manifest)
        store = ContentStore(stage / "originals")
        attachment_pins = []
        for digest, raw in sorted(originals.items()):
            budget.tick()
            require(store.put_attachment(raw) == digest, "ASSEMBLAGE_ATTACHMENT_IDENTITY", path=digest)
            attachment_pins.append({"sha256": digest, "bytes": len(raw)})
        receipt["archive"] = {
            "runner_sha256": raw_digest(Path(__file__).read_bytes()),
            "originals": attachment_pins,
            "artifacts": {
                item.name: raw_digest(item.read_bytes()) for item in sorted(stage.iterdir()) if item.is_file()
            },
        }
        artifacts = receipt["archive"]["artifacts"]
        require(artifacts.get("Proof.lean") == evidence["proof_source_sha256"]
                and artifacts.get("Proof.olean") == evidence["proof_object_sha256"]
                and artifacts["selected-manifest.json"] == receipt["manifest"]["sha256"]
                and artifacts.get("report.json") == receipt.get("report_sha256"),
                "ASSEMBLAGE_ARCHIVE_IDENTITY")
        (stage / "receipt.json").write_bytes(_json_bytes(receipt))
        budget.tick()
        _publish(stage, destination)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True, type=Path, help="Original study role manifest")
    parser.add_argument("--expected-manifest", required=True, help="Independent SHA-256 pin of the study manifest")
    parser.add_argument("--original-store", required=True, type=Path, help="Content store for selected originals")
    parser.add_argument("--bundle", required=True, type=Path, help="Host-selected proof environment bundle")
    parser.add_argument("--expected-environment", required=True, help="Independent proof environment manifest pin")
    parser.add_argument("--destination", required=True, type=Path, help="Fresh output directory")
    parser.add_argument("--seconds", type=int, default=360, help="Wall budget in seconds")
    parser.add_argument("--refusal", choices=native.REFUSAL_KINDS, help="Prove a specified adverse control")
    args = parser.parse_args()
    try:
        destination = args.destination.absolute()
        require(not destination.exists() and not destination.is_symlink(), "ASSEMBLAGE_ARCHIVE_EXISTS")
        budget = Budget(Limits(seconds=args.seconds))
        manifest, originals = prepare_study(
            args.manifest, args.expected_manifest, args.original_store, budget=budget, refusal=args.refusal,
        )
        bundle = args.bundle.resolve()
        installation = LeanInstallation(
            bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
            environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
            expected_environment=args.expected_environment, timeout=args.seconds, measure_compiler=True,
        )
        receipt = archive_replay(
            manifest, args.expected_manifest, originals, installation, destination,
            budget=budget, refusal=args.refusal,
        )
    except VerificationError as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps({
        "theorem": receipt["theorem"], "manifest_sha256": receipt["manifest"]["sha256"],
        "receipt_sha256": raw_digest((destination / "receipt.json").read_bytes()),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
