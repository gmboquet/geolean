#!/usr/bin/env python3
"""Stage the exact signed River R03 topology return and originals for SciCert."""

import argparse
from contextlib import suppress
from pathlib import Path
from tempfile import TemporaryDirectory

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.store import ContentStore
from tools import prepare_scicert_river_r03_intake as common
from tools import prepare_scicert_river_r03_topology_publication as topology
from tools import prepare_scicert_river_r03_topology_signed_return as signing
from tools import replay_scicert_river_r03_topology_publication as runner
from tools.approved_publication_replay import _MAX_LOG, _MAX_PROOF, read_original


TRANSPORT = "geolean-river-r03-topology-intake-transport/1"
SELECTION_NAME = common.SELECTION_NAME
_CODE = "RIVER_R03_TOPOLOGY_INTAKE_TRANSPORT"
_REPLAY_FILES = (
    ("request", "replay-request.json", runner._META.bytes),
    ("publication", topology.MANIFEST, topology._META.bytes),
    ("approval", "approval.json", runner._META.bytes),
    ("preparation", "preparation.json", runner._META.bytes),
    ("proof_environment", "proof-environment.json", runner.MAX_MANIFEST),
    ("import_inventory", "import-inventory.json", runner.IMPORT_LIMITS.bytes),
    ("proof_source", topology.DRIVER, runner._META.bytes),
    ("proof_object", Path(topology.DRIVER).with_suffix(".olean"), _MAX_PROOF),
    ("axiom_log", "axioms.log", _MAX_LOG),
)


def prepare_intake(signed_return, *, selection_sha256, replay, publication, environment, runner_original, output):
    """Reopen the selected replay and retain its publication, proof and detached return."""
    signed_return, replay, publication, environment = (
        Path(root).resolve(strict=True) for root in (signed_return, replay, publication, environment)
    )
    output = Path(output)
    require(not output.is_symlink(), _CODE + "_OUTPUT")
    output = output.resolve()
    runner_original = Path(runner_original).resolve(strict=True)
    roots = (signed_return, replay, publication, environment)
    require(all(root.is_dir() for root in roots) and not output.exists()
            and all(not output.is_relative_to(root) for root in roots), _CODE + "_OUTPUT")

    selection_raw, selected, registered = common._selection(
        signed_return, selection_sha256, selection_format=signing.SELECTION, prefix=_CODE,
    )
    registered["format"] = signing.REGISTRATION
    report_raw = signing._check_replay(replay, selected["report_sha256"], registered)
    report = decode(report_raw, runner._META)
    approval = topology._approval(replay / "approval.json", report["approval_sha256"])[1]
    manifest_raw, manifest, staged, _ = topology._read_publication(publication / topology.MANIFEST, approval)
    require(raw_digest(manifest_raw) == report["publication_sha256"]
            and manifest["roles"]["trust_original"] == selected["publication_trust_sha256"]
            and all(manifest[key] == report[key] for key in ("candidate", "ordered_geometry", "supporting", "comparison_status")),
            _CODE + "_PUBLICATION")

    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".river-r03-topology-intake-", dir=output.parent) as scratch:
        stage = Path(scratch) / "prepared"
        stage.mkdir(mode=0o700)
        store = ContentStore(stage / "store")
        roster = {}
        remaining = common._MAX_STORE

        def include(path, pin, limit):
            nonlocal remaining
            require(topology._pin(pin), _CODE + "_ORIGINAL")
            raw = read_original(Path(path).absolute(), min(limit, roster.get(pin, remaining)), _CODE + "_ORIGINAL")
            require(raw_digest(raw) == pin, _CODE + "_ORIGINAL", str(path))
            if pin not in roster:
                require(store.put_attachment(raw) == pin, _CODE + "_ORIGINAL", str(path))
                roster[pin] = len(raw)
                remaining -= len(raw)
            return raw

        common._retain_signatures(signed_return, selected, selection_sha256, include, kind="topology", prefix=_CODE)
        include(runner_original, selected["runner_sha256"], runner._META.bytes)
        include(replay / "report.json", selected["report_sha256"], runner._META.bytes)
        for role, name, maximum in _REPLAY_FILES:
            include(replay / name, report[role + "_sha256"], maximum)
        for pin, entry in manifest["files"].items():
            size = entry["bytes"]
            require(len(include(publication / entry["path"], pin, size)) == size, _CODE + "_PUBLICATION", pin)

        encodings = report["binary_encodings"]
        require(set(encodings) == {pin for pin, raw in staged.items() if topology._binary(raw)}, _CODE + "_BINARY")
        for pin, entry in encodings.items():
            require(entry["path"] == "hex/" + pin[7:] and entry["sha256"] not in roster, _CODE + "_BINARY", pin)
            raw = include(replay / entry["path"], entry["sha256"], entry["bytes"])
            require(raw == staged[pin].hex().encode("ascii"), _CODE + "_BINARY", pin)
        imports = common._retain_environment(
            replay, environment, report, include, imports_format=runner.IMPORTS_FORMAT, prefix=_CODE,
        )
        receipt = {
            "format": TRANSPORT, "task_id": topology.HANDOFF, "status": "ORIGINALS_STAGED_FOR_SCICERT_INTAKE",
            "selection_sha256": selection_sha256, "report_sha256": selected["report_sha256"],
            "publication_sha256": report["publication_sha256"], "candidate": report["candidate"],
            "ordered_geometry": report["ordered_geometry"], "supporting": report["supporting"],
            "binary_encodings": encodings, "comparison_status": report["comparison_status"],
            "compiler_sha256": report["compiler_sha256"], "import_module_count": imports,
            "attachments": roster, "signatures_reauthenticated": False, "scicert_intake_run": False,
            "field_qualification_established": False,
            **({topology.SURVEY_DESIGN: report[topology.SURVEY_DESIGN]} if topology.SURVEY_DESIGN in report else {}),
        }
        (stage / SELECTION_NAME).write_bytes(selection_raw)
        (stage / "transport.json").write_bytes(canonical(receipt, topology._META))
        output.mkdir(mode=0o700)
        try:
            stage.rename(output)
        except OSError:
            with suppress(OSError):
                output.rmdir()
            raise
    return receipt


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("signed_return", type=Path)
    parser.add_argument("--selection-sha256", required=True)
    for name in ("replay", "publication", "environment", "runner-original", "output"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    try:
        receipt = prepare_intake(**vars(parser.parse_args(argv)))
    except (OSError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    print(raw_digest(canonical(receipt, topology._META)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
