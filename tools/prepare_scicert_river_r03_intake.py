#!/usr/bin/env python3
"""Stage the complete original store for SciCert's selected River R03 return."""

import argparse
from contextlib import suppress
from pathlib import Path
from tempfile import TemporaryDirectory

from geolean.core import proof_environment
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.store import ContentStore
from tools import prepare_scicert_river_r03_publication as river
from tools import prepare_scicert_river_r03_signed_return as signing
from tools import replay_scicert_river_r03_publication as runner
from tools.approved_publication_replay import _MAX_LOG, _MAX_PROOF, _approved_imports, read_original


SELECTION = "scicert-river-r03-geolean-migration-return-selection/1"
TRANSPORT = "geolean-river-r03-scicert-intake-transport/1"
SELECTION_NAME = "return-selection.json"
_CODE = "RIVER_R03_INTAKE_TRANSPORT"
_SIGNED = ("commitment", "observation", "review")
_TWO_CLOCKS = ("started_at", "finished_at")
_REPLAY_FILES = (
    ("request", "replay-request.json", runner._META.bytes),
    ("publication", river.MANIFEST, river._META.bytes),
    ("approval", "approval.json", runner._META.bytes),
    ("preparation", "preparation.json", runner._META.bytes),
    ("proof_environment", "proof-environment.json", runner.MAX_MANIFEST),
    ("import_inventory", "import-inventory.json", runner.IMPORT_LIMITS.bytes),
    ("proof_source", river.DRIVER, runner._META.bytes),
    ("proof_object", Path(river.DRIVER).with_suffix(".olean"), _MAX_PROOF),
    ("axiom_log", "axioms.log", _MAX_LOG),
)
_MAX_STORE = 512 * 1024 * 1024


def _selection(folder, pin, *, selection_format=SELECTION, prefix=_CODE):
    code = prefix + "_SELECTION"
    raw = signing._raw(folder / SELECTION_NAME, pin, code=code)
    selected = signing._document(raw, code)
    river._fields(selected, ("format", *signing._REGISTERED, "report_sha256", *_TWO_CLOCKS,
                            *(role + "_sha256" for role in _SIGNED)), code)
    require(selected["format"] == selection_format, code)
    registered = signing._registered({"format": signing.REGISTRATION,
                                      **{key: selected[key] for key in signing._REGISTERED}})
    start, finish = (selected[name] for name in _TWO_CLOCKS)
    require(type(start) is int and type(finish) is int and 0 < start <= finish, code)
    return raw, selected, registered


def _retain_signatures(folder, selected, selection_pin, include, *, kind="migration", prefix=_CODE):
    registered = {key: selected[key] for key in signing._REGISTERED}
    observation = {**registered, "commitment_sha256": selected["commitment_sha256"],
                   "report_sha256": selected["report_sha256"], **{name: selected[name] for name in _TWO_CLOCKS}}
    statements = {
        "commitment": {"format": f"scicert-river-r03-geolean-{kind}-commitment/1", **registered},
        "observation": {"format": f"scicert-river-r03-geolean-{kind}-observation/1", **observation},
        "review": {"format": f"scicert-river-r03-geolean-{kind}-review/1", **observation,
                   "observation_sha256": selected["observation_sha256"]},
    }
    code = prefix + "_SIGNED_ORIGINALS"
    occupied = {selection_pin, selected["request_sha256"], selected["report_sha256"], selected["publication_trust_sha256"],
                selected["runner_sha256"]}
    time = {}
    for role, signer, subject, purpose in (
        ("commitment", "approver", "request_sha256", "protocol-commitment"),
        ("observation", "observer", "report_sha256", "origin"),
        ("review", "reviewer", "report_sha256", "review"),
    ):
        pin = selected[role + "_sha256"]
        envelope = signing._document(include(folder / (role + "-attestation.json"), pin, runner._META.bytes), code)
        river._fields(envelope, ("subject", "purpose", "signer_id", "issued_at", "payload", "signature"), code)
        require((envelope["subject"], envelope["purpose"], envelope["signer_id"])
                == (selected[subject], purpose, selected[signer]) and type(envelope["issued_at"]) is int, code, role)
        time[role] = envelope["issued_at"]
        refs = []
        for kind, extension, limit, media_type in (
            ("payload", "-payload.json", runner._META.bytes, "application/json"),
            ("signature", "-signature", 64, "application/octet-stream"),
        ):
            ref = river._fields(envelope[kind], ("sha256", "bytes", "media_type"), code)
            size = ref["bytes"]
            require(ref["media_type"] == media_type and type(size) is int and 0 < size <= limit, code, role)
            body = include(folder / (role + extension), ref["sha256"], size)
            require(len(body) == size and (body == canonical(statements[role]) if kind == "payload" else size == 64),
                    code, role)
            refs.append(ref["sha256"])
        require(len({pin, *refs}) == 3 and occupied.isdisjoint({pin, *refs}), code, role)
        occupied.update((pin, *refs))
    require(0 <= time["commitment"] < selected["started_at"] <= selected["finished_at"]
            <= time["observation"] <= time["review"], code)


def _retain_environment(replay, environment, report, include, *, imports_format=runner.IMPORTS_FORMAT, prefix=_CODE):
    code = prefix + "_ENVIRONMENT"
    original = replay / "proof-environment.json"
    approved = proof_environment.ProofEnvironment(environment, original, report["proof_environment_sha256"]).manifest
    require(approved["format"] == proof_environment.FORMAT, code)
    selected = {"proof_environment": {"sha256": report["proof_environment_sha256"]},
                "import_inventory": {"sha256": report["import_inventory_sha256"]},
                "compiler_sha256": report["compiler_sha256"]}
    modules = _approved_imports(selected, replay / "import-inventory.json", approved, imports_format, prefix)
    measured = {approved["compiler"]["relative_path"]: report["compiler_sha256"]}
    for module, entry in modules.items():
        stem = module.replace(".", "/")
        measured[f"project/lean/{stem}.lean"] = entry["source_sha256"]
        measured[f"project/.lake/build/lib/lean/{stem}.olean"] = entry["object_sha256"]
    for path, pin in measured.items():
        entry = approved["inventory"].get(path, {})
        size = entry.get("bytes")
        require(entry.get("type") == "file" and entry["sha256"] == pin
                and type(size) is int and 0 < size <= _MAX_PROOF, code, path)
        require(len(include(environment / proof_environment.safe_path(path), pin, size)) == size, code, path)
    return len(modules)


def prepare_intake(signed_return, *, selection_sha256, replay, publication, environment, runner_original, output):
    """Copy the independently selected replay closure into a new digest-keyed store."""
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
    selection_raw, selected, registered = _selection(signed_return, selection_sha256)
    report_raw = signing._check_replay(replay, selected["report_sha256"], registered)
    report = decode(report_raw, runner._META)
    approval = river._approval(replay / "approval.json", report["approval_sha256"])[1]
    manifest_raw = signing._raw(publication / river.MANIFEST, report["publication_sha256"], river._META.bytes)
    manifest = river._manifest(manifest_raw, approval)
    require({path.name for path in publication.iterdir()} == {river.MANIFEST, "objects"}
            and {path.name for path in (publication / "objects").iterdir()} == {pin[7:] for pin in manifest["files"]},
            _CODE + "_PUBLICATION")

    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".river-r03-intake-", dir=output.parent) as scratch:
        stage = Path(scratch) / "prepared"
        stage.mkdir(mode=0o700)
        store = ContentStore(stage / "store")
        roster = {}
        remaining = _MAX_STORE

        def include(path, pin, limit):
            nonlocal remaining
            require(river._pin(pin), _CODE + "_ORIGINAL")
            raw = read_original(Path(path).absolute(), min(limit, roster[pin] if pin in roster else remaining),
                                _CODE + "_ORIGINAL")
            require(raw_digest(raw) == pin, _CODE + "_ORIGINAL", str(path))
            if pin not in roster:
                require(store.put_attachment(raw) == pin, _CODE + "_ORIGINAL", str(path))
                roster[pin] = len(raw)
                remaining -= len(raw)
            return raw

        _retain_signatures(signed_return, selected, selection_sha256, include)
        include(runner_original, selected["runner_sha256"], runner._META.bytes)
        include(replay / "report.json", selected["report_sha256"], runner._META.bytes)
        for role, name, maximum in _REPLAY_FILES:
            include(replay / name, report[role + "_sha256"], maximum)
        for pin, entry in manifest["files"].items():
            size = entry["bytes"]
            require(len(include(publication / entry["path"], pin, size)) == size, _CODE + "_PUBLICATION", pin)
        imports = _retain_environment(replay, environment, report, include)
        receipt = {
            "format": TRANSPORT, "task_id": river.HANDOFF, "status": "ORIGINALS_STAGED_FOR_SCICERT_INTAKE",
            "selection_sha256": selection_sha256, "report_sha256": selected["report_sha256"],
            "publication_sha256": report["publication_sha256"], "embedded_originals": report["embedded_originals"],
            "candidate": report["candidate"], "comparison_status": report["comparison_status"],
            "compiler_sha256": report["compiler_sha256"], "import_module_count": imports,
            "attachments": roster, "signatures_reauthenticated": False, "scicert_intake_run": False,
            "field_qualification_established": False,
        }
        (stage / SELECTION_NAME).write_bytes(selection_raw)
        (stage / "transport.json").write_bytes(canonical(receipt, river._META))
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
        parser.add_argument(f"--{name}", required=True, type=Path)
    try:
        receipt = prepare_intake(**vars(parser.parse_args(argv)))
    except (OSError, VerificationError, ValueError) as error:
        parser.exit(2, f"{error}\n")
    print(raw_digest(canonical(receipt, river._META)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
