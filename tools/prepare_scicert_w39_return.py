"""Capture clocked W39 proof originals and prepare a detached origin payload."""

import argparse
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
import tarfile
from tempfile import TemporaryDirectory
from time import time_ns

from geolean.core import owned_library, proof_environment
from geolean.core.budget import Budget, Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.identity import CONFIGURATION, ROOT as CHECKER_ROOT
from geolean.core.lean_bridge import LeanInstallation
from geolean.core.owned_kernel import check_owned_source
from geolean.core.store import ContentStore
from tools.approved_publication_replay import read_original


WIRE = "scicert-w39-compiler-geolean"
CAPTURE = "geolean-w39-return-capture/1"
CAPTURE_STATUS = "CHECKED_REPLAY_RETAINED"
CAPTURE_STATUSES = {CAPTURE_STATUS, "AWAITING_INDEPENDENT_ATTESTATIONS"}
ORIGIN_CONTEXT = "geolean-w39-return-origin-context/1"
LIMITS = Limits(bytes=4 * 1024 * 1024, depth=32, nodes=96_000)
MAX_ORIGINAL = 64 * 1024 * 1024
CODE = "W39_RETURN_PREPARATION"
SHA256 = re.compile(r"sha256:[0-9a-f]{64}")
REVISION = re.compile(r"[0-9a-f]{40}")
CLAIMS = {
    "W39-LANG01": {"linked_types": "GeoLean.W39PublishedLinkedTypes.original_linked_types"},
    "W39-LANG02": {
        "division_failure": "GeoLean.LoopFailureEvidence.division_failure_trace",
        "loop_exhaustion": "GeoLean.LoopFailureEvidence.while_limit_failure_trace",
        "changed_request_success": "GeoLean.LoopFailureEvidence.changed_request_succeeds",
        "no_failure_value": "GeoLean.LoopFailureEvidence.parallel_failures_do_not_project_to_legacy_results",
        "profile_rejection": "GeoLean.LoopFailureEvidence.profile_rejection_has_no_runtime_diagnostic",
    },
    "W39-LANG03": {
        "original_source": "GeoLean.CoupledTrajectoryEvidence.original_source",
        "original_request": "GeoLean.CoupledTrajectoryEvidence.original_request",
        "detailed_execution": "GeoLean.CoupledTrajectoryEvidence.original_full_detailed_replay",
        "translation": "GeoLean.CoupledTrajectoryEvidence.original_translation_preserves_execution",
        "ordered_trace": "GeoLean.CoupledTrajectoryEvidence.original_steps_and_events",
    },
}
UPSTREAM = {"GL-W06-HANDOFF", "GL-W07-A01-HANDOFF"}


def _read(path, pin, maximum=MAX_ORIGINAL):
    raw = read_original(Path(path).absolute(), maximum, CODE)
    require(type(pin) is str and raw_digest(raw) == pin, CODE + "_DIGEST", str(path))
    return raw


def _reference(root, ref, maximum=MAX_ORIGINAL):
    path = Path(ref["path"])
    require(not path.is_absolute() and ".." not in path.parts
            and type(ref["bytes"]) is int and 0 < ref["bytes"] <= maximum, CODE + "_PATH")
    raw = _read(root / path, ref["sha256"], ref["bytes"])
    require(len(raw) == ref["bytes"], CODE + "_SIZE", str(path))
    return raw


def _check_revision(root, revision):
    require(root == CHECKER_ROOT.resolve(), CODE + "_REVISION")
    git = ["git", "-C", str(root)]
    files = ("geolean", "lean", *CONFIGURATION)
    committed = subprocess.run([*git, "diff", "--quiet", revision, "--", *files],
                               capture_output=True, timeout=15, check=False)
    untracked = subprocess.run([*git, "ls-files", "--others", "--exclude-standard", "--", *files],
                               capture_output=True, timeout=15, check=False)
    require(committed.returncode == untracked.returncode == 0 and not untracked.stdout,
            CODE + "_REVISION")


def _owned_materials(binding, source_store, retained_store, cohort, selected_pin):
    ref = binding["owned_library_manifest"]
    require(ref["sha256"] == selected_pin, CODE + "_COHORT")
    manifest_raw = source_store.get_attachment(selected_pin, max_bytes=owned_library.METADATA_LIMITS.bytes)
    require(len(manifest_raw) == ref["bytes"], CODE + "_COHORT")
    manifest = owned_library._validate_metadata(decode(manifest_raw, owned_library.METADATA_LIMITS))
    library = manifest["binding"]
    (cohort / "manifest.json").write_bytes(manifest_raw)
    retained_store.put_attachment(manifest_raw)
    pairs = {}
    for module in library["modules"]:
        source_pin = library["sources"][module]
        entry = manifest["objects"][module]
        source = source_store.get_attachment(source_pin, max_bytes=MAX_ORIGINAL)
        obj = source_store.get_attachment(entry["sha256"], max_bytes=entry["bytes"])
        require(len(obj) == entry["bytes"], CODE + "_COHORT", module)
        path = cohort / "objects" / owned_library.object_name(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(obj)
        pairs[module] = {"source_sha256": retained_store.put_attachment(source),
                         "object_sha256": retained_store.put_attachment(obj)}
    return library, pairs


def _upstream_materials(root, upstream, store):
    require(set(upstream) == UPSTREAM, CODE + "_UPSTREAM")
    result = {}
    for role, entry in sorted(upstream.items()):
        prior = _reference(root, entry["handoff"])
        require(json.loads(prior)["task"] == role, CODE + "_UPSTREAM", role)
        archive = _reference(root, entry["proof_archive"])
        # Stage only the pinned member. Archive names are data and never extracted to paths.
        with tarfile.open(fileobj=BytesIO(archive), mode="r:gz") as package:
            member = package.getmember(entry["proof_archive_member"])
            require(member.isfile() and member.size == entry["proof_root_bytes"]
                    and 0 < member.size <= MAX_ORIGINAL, CODE + "_UPSTREAM", role)
            with package.extractfile(member) as stream:
                proof = stream.read(member.size + 1)
        require(raw_digest(proof) == entry["proof_root_sha256"], CODE + "_UPSTREAM", role)
        result[role] = {"handoff_sha256": store.put_attachment(prior), "proof_root_sha256": store.put_attachment(proof)}
    return result


def capture(args):
    raw = _read(args.binding, args.binding_sha256, LIMITS.bytes)
    binding = json.loads(raw)
    context = binding["scicert_return_context"]
    check = context["check_id"]
    require(check in CLAIMS and binding["task"] == f"GL-{check}-BIND-REQUEST"
            and binding["status"] == "ORIGINAL_REQUEST_MATCHED_TO_CHECKED_PROOF"
            and context["proof_request_sha256"] == binding["scicert_request"]["sha256"]
            and context["publication_sha256"] == binding["scicert_publication"]["sha256"]
            and REVISION.fullmatch(args.geolean_revision), CODE + "_BINDING")
    root = args.geolean.resolve(strict=True)
    _check_revision(root, args.geolean_revision)
    scicert = args.scicert.resolve(strict=True)
    environment = args.environment.resolve(strict=True)
    target = args.destination.absolute()
    require(not target.exists() and not target.is_symlink(), CODE + "_OUTPUT_EXISTS")
    environment_pin = binding["compiler_and_environment"]["manifest_sha256"]
    compiler_pin = binding["compiler_and_environment"]["compiler_sha256"]
    require(environment_pin == args.environment_sha256 and 0 < args.seconds <= 1800, CODE + "_SELECTION")
    environment_raw = _read(environment / "manifest.json", environment_pin, proof_environment.MAX_MANIFEST)
    environment_manifest = proof_environment.load_manifest(environment / "manifest.json", environment_pin)
    compiler_path = environment / "data" / environment_manifest["compiler"]["relative_path"]
    compiler_raw = _read(compiler_path, compiler_pin)
    request = json.loads(_reference(scicert, binding["scicert_request"]))
    require(request["requested_handoff"] == f"GL-{check}-HANDOFF"
            and request["proposition"] == binding["request_proposition"], CODE + "_BINDING")
    _reference(scicert, binding["scicert_publication"])
    if "public_check_sha256" in context:
        require(context["public_check_sha256"] == binding["scicert_public_check_publication"]["sha256"],
                CODE + "_BINDING")
        _reference(scicert, binding["scicert_public_check_publication"])
    proof = _reference(scicert, binding["proof_input"], LIMITS.bytes)
    source_store = ContentStore(args.library_store.resolve(strict=True))

    with TemporaryDirectory(prefix=".w39-return-", dir=target.parent) as directory:
        staging = Path(directory)
        packet = staging / "packet"
        store = ContentStore(packet / "store")
        cohort = staging / "cohort"
        cohort.mkdir()
        library, pairs = _owned_materials(binding, source_store, store, cohort, args.library_sha256)
        require(library["base_environment"] == environment_pin and library["compiler_sha256"] == compiler_pin,
                CODE + "_COHORT")
        inputs = CLAIMS[check]
        require(set(inputs.values()) == set(binding["named_statements"]), CODE + "_CLAIMS")
        claims = {}
        for role, declaration in inputs.items():
            statement = binding["named_statements"][declaration]
            original = statement["original_statement_text"].encode("utf-8")
            pin = store.put_attachment(original)
            require(pin == statement["statement_text_sha256"], CODE + "_CLAIMS", role)
            claims[role] = {"declaration": declaration, "statement_sha256": pin}
        store.put_attachment(environment_raw)
        store.put_attachment(compiler_raw)
        upstream = _upstream_materials(root, binding["matched_upstream"], store)
        owned = {"manifest_sha256": args.library_sha256, "library_binding_sha256": raw_digest(canonical(library)),
                 "checker_build": library["checker_build"], "registry": library["registry"]}
        imports_pin = store.put_attachment(canonical({
            "format": f"{WIRE}-imports/2", "proof_environment_sha256": environment_pin,
            "compiler_sha256": compiler_pin, "owned_library_manifest_sha256": args.library_sha256, "modules": pairs,
        }, LIMITS))
        selected = {**context, "geolean_revision": args.geolean_revision,
                    "proof_environment_sha256": environment_pin, "claims": claims, "upstream": upstream,
                    "remaining_premises": request["proposition"]["premises"], "owned_imports": owned}
        fixture_pin = store.put_attachment(canonical({"format": f"{WIRE}-fixture/2", **selected}, LIMITS))

        installation = LeanInstallation(
            compiler_path, environment / "data/project/.lake/packages", environment_root=environment / "data",
            environment_manifest=environment / "manifest.json", expected_environment=environment_pin,
            timeout=args.seconds, artifact_directory=store.root, owned_library=cohort,
            owned_library_digest=args.library_sha256, measure_compiler=True,
        )
        started = time_ns() // 1_000_000_000
        result = check_owned_source(
            installation, library["modules"], library["method_audits"], list(inputs.values()),
            proof.decode("utf-8"), staging / Path(binding["proof_input"]["path"]).name,
            Budget(Limits(seconds=args.seconds)), source_limit=LIMITS.bytes,
        )
        finished = time_ns() // 1_000_000_000
        _check_revision(root, args.geolean_revision)
        measured, = installation.compiler_measurements
        audits = result["input_audits"]
        require(0 < started <= finished and result["owned_library"]["origin"] == "host-pinned-import"
                and result["owned_library"]["manifest_sha256"] == args.library_sha256
                and result["proof_source_sha256"] == binding["proof_input"]["sha256"]
                and measured["returncode"] == 0 and measured["kind"] == "input"
                and result["compiler_execution_sha256"] == measured["execution_sha256"]
                and all(audits[name]["axioms"] == binding["named_statements"][name]["named_axioms"]
                        for name in inputs.values()), CODE + "_REPLAY")
        command = {
            "format": f"{WIRE}-command/1", "proof_environment_sha256": environment_pin,
            "compiler_sha256": compiler_pin, "fixture_sha256": fixture_pin,
            **{name: result[name] for name in ("proof_source_sha256", "proof_object_sha256")},
            "argv": measured["argv"],
        }
        proof_pins = {
            **{name: command[name] for name in (
                "compiler_sha256", "fixture_sha256", "proof_source_sha256", "proof_object_sha256",
            )},
            "import_inventory_sha256": imports_pin,
            "axiom_log_sha256": store.put_attachment(result["input_diagnostics"].encode("utf-8")),
            "command_sha256": store.put_attachment(canonical(command, LIMITS)),
        }
        replay = {
            "format": f"{WIRE}-checked-replay/2", "status": "COMPLETED", **selected, **proof_pins,
            "exit_code": 0, "started_at": started, "finished_at": finished,
            "named_axiom_audits": {role: audits[name] for role, name in inputs.items()},
        }
        replay_pin = store.put_attachment(canonical(replay, LIMITS))
        measurement_pin = store.put_attachment(canonical(measured, LIMITS))
        record = {
            "format": CAPTURE, "task_id": f"GL-{check}-HANDOFF", "status": CAPTURE_STATUS,
            "binding_sha256": args.binding_sha256, "replay_sha256": replay_pin,
            "compiler_measurement_sha256": measurement_pin, "observed_utc": {"started_at": started,
                                                                          "finished_at": finished},
        }
        output = canonical(record, LIMITS)
        (packet / "capture.json").write_bytes(output)
        require(not target.exists() and not target.is_symlink(), CODE + "_OUTPUT_EXISTS")
        packet.rename(target)
    return {**record, "capture_sha256": raw_digest(output)}


def prepare_origin(args):
    root = args.capture.resolve(strict=True)
    raw = _read(root / "capture.json", args.capture_sha256, LIMITS.bytes)
    record = decode(raw, LIMITS)
    require(record["format"] == CAPTURE and record["status"] in CAPTURE_STATUSES
            and args.origin_issuer and args.review_issuer and args.origin_issuer != args.review_issuer,
            CODE + "_ORIGIN")
    store = ContentStore(root / "store")
    replay_pin = record["replay_sha256"]
    replay = decode(store.get_attachment(replay_pin, max_bytes=LIMITS.bytes), LIMITS)
    require(replay["format"] == f"{WIRE}-checked-replay/2"
            and replay["status"] == "COMPLETED" and type(replay["exit_code"]) is int and replay["exit_code"] == 0
            and record["task_id"] == f"GL-{replay['check_id']}-HANDOFF"
            and record["observed_utc"] == {key: replay[key] for key in ("started_at", "finished_at")},
            CODE + "_ORIGIN")
    body = {key: value for key, value in replay.items() if key not in (
        "format", "exit_code", "started_at", "finished_at", "named_axiom_audits",
    )}
    handoff = {
        **body, "format": f"{WIRE}-handoff/2", "task_id": record["task_id"], "replay_sha256": replay_pin,
        "origin_issuer": args.origin_issuer, "review_issuer": args.review_issuer,
    }
    handoff_raw = canonical(handoff, LIMITS)
    handoff_pin = raw_digest(handoff_raw)
    payload = canonical({
        "format": f"{WIRE}-origin/1", "handoff_sha256": handoff_pin,
        "publication_sha256": handoff["publication_sha256"], "replay_sha256": replay_pin,
    }, LIMITS)
    origin_context = canonical({
        "format": ORIGIN_CONTEXT, "capture_sha256": args.capture_sha256,
        "handoff_sha256": handoff_pin, "origin_payload_sha256": raw_digest(payload),
    }, LIMITS)
    target = args.destination.absolute()
    require(not target.exists() and not target.is_symlink(), CODE + "_OUTPUT_EXISTS")
    with TemporaryDirectory(prefix=".w39-origin-", dir=target.parent) as directory:
        output = Path(directory) / "origin"
        output.mkdir()
        (output / "handoff.json").write_bytes(handoff_raw)
        (output / "origin-payload.json").write_bytes(payload)
        (output / "origin-context.json").write_bytes(origin_context)
        require(not target.exists() and not target.is_symlink(), CODE + "_OUTPUT_EXISTS")
        output.rename(target)
    return {"status": "AWAITING_ORIGIN_SIGNATURE", "handoff_sha256": handoff_pin,
            "origin_payload_sha256": raw_digest(payload), "origin_context_sha256": raw_digest(origin_context)}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    replay = commands.add_parser("capture")
    for key in ("binding", "geolean", "scicert", "environment", "library-store", "destination"):
        replay.add_argument(f"--{key}", required=True, type=Path)
    for key in ("binding-sha256", "environment-sha256", "library-sha256", "geolean-revision"):
        replay.add_argument(f"--{key}", required=True)
    replay.add_argument("--seconds", type=int, required=True)
    origin = commands.add_parser("prepare-origin")
    for key in ("capture", "destination"):
        origin.add_argument(f"--{key}", required=True, type=Path)
    for key in ("capture-sha256", "origin-issuer", "review-issuer"):
        origin.add_argument(f"--{key}", required=True)
    args = parser.parse_args(argv)
    try:
        result = capture(args) if args.command == "capture" else prepare_origin(args)
    except (VerificationError, OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
