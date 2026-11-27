#!/usr/bin/env python3
"""Reopen the exact installed W39 bounded-worker inputs for formal binding."""

import argparse
import json
from pathlib import Path
import re
import sys

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require


PUBLICATION = "scicert-w39-compiler-original-publication/1"
SELECTION = "scicert-w39-compiler-publication-selection/1"
PROFILE = "canonical-bounded-workers/1"
SOURCE_MAP = "original-module-and-utf8-byte-spans/1"
CODE = "W39_COMPILER_ORIGINAL"
LIMITS = Limits(bytes=16_000_000, nodes=400_000)
DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
SOURCE = "original_language_1_0_source"
INPUT = "original_compiler_input_request"
ARCHIVE = "archived_lowering_and_expected_value"
REQUEST_ORIGINALS = {SOURCE, INPUT, ARCHIVE}
ROLES = REQUEST_ORIGINALS | {
    "proof_request", "selection", "compilation", "module_lock", "typed_ir", "execution_plan",
    "execution_receipt", "positioned_trace", "worker_source_rows", "worker_lowered_rows",
    "worker_preparation", "expected_result",
}
TASKS = {
    "task_id": "PROOF-REQUEST-W39-LANG03", "original_publication_task": "W39-LANG03-PUBLISH-INPUTS",
    "formal_task": "GL-W39-LANG03", "requested_handoff": "GL-W39-LANG03-HANDOFF",
    "scicert_intake_task": "GEOLEAN-IN-W39-LANG03",
}
EVENT_ROWS = {
    "call": ("call", "emitCall"), "return": ("call", "emitCall"), "binding": ("binding",),
    "iteration": ("forLoop", "whileLoop"), "break": ("stopLoop",), "continue": ("nextLoop",),
    "parallel_start": ("parallelCollect",), "task_start": ("parallelCollect",), "task_success": ("parallelCollect",),
}


def _match(value, expected, code):
    require(type(value) is dict and all(key in value and value[key] == item for key, item in expected.items()), code)


def _pin(value):
    return type(value) is str and DIGEST.fullmatch(value) is not None


def _sha(value):
    # SciCert's compiler hashes canonical JSON with no domain separator.
    return raw_digest(canonical(value, LIMITS))


def _read_originals(marker, expected_request, original):
    index = marker.get("roles")
    require(type(index) is dict and index.keys() == ROLES, CODE + "_ROLES")
    for role, ref in index.items():
        require(type(ref) is dict and ref.keys() == {"sha256", "bytes"} and _pin(ref["sha256"])
                and type(ref["bytes"]) is int and 0 < ref["bytes"] <= LIMITS.bytes, CODE + "_ROLES", role)
    require(sum(ref["bytes"] for ref in index.values()) <= LIMITS.bytes, CODE + "_ROLES")
    require(index["proof_request"]["sha256"] == expected_request, CODE + "_REQUEST_PIN")
    files = {}
    for role, ref in index.items():
        raw = original(ref["sha256"], ref["bytes"])
        require(type(raw) is bytes and len(raw) == ref["bytes"] and raw_digest(raw) == ref["sha256"],
                CODE + "_BYTES", role)
        files[role] = raw
    return files


def _request(marker, files):
    index = marker["roles"]
    selected = decode(files["selection"], LIMITS)
    _match(selected, {"format": SELECTION, "source_commit": marker["source_commit"],
                      "candidate": marker["candidate"]}, CODE + "_SELECTION")
    reference = selected.get("proof_request")
    _match(reference, {"sha256": index["proof_request"]["sha256"]}, CODE + "_SELECTION")
    require(set(selected) == {"format", "source_commit", "candidate", "proof_request"}
            and set(reference) == {"path", "sha256"} and type(reference["path"]) is str
            and reference["path"] and canonical(selected, LIMITS) == files["selection"], CODE + "_SELECTION")
    requested = decode(files["proof_request"], LIMITS)
    _match(requested, {"format": "scicert-formal-proof-request/1", **TASKS}, CODE + "_REQUEST")
    scope = requested.get("candidate")
    _match(scope, {"id": "W39-LANG03-coupled-diffusion", "language_version": "1.0",
                   "translation_receipt_format": "scicert-v1-native-translation-certificate/1"}, CODE + "_REQUEST")
    refs = scope["original_inputs"]
    for role in REQUEST_ORIGINALS:
        _match(refs[role], index[role], CODE + "_REQUEST_ORIGINAL")
        revision, path = refs[role].get("revision"), refs[role].get("path")
        require(type(revision) is str and COMMIT.fullmatch(revision) and type(path) is str and path,
                CODE + "_REQUEST_ORIGINAL", role)
    inputs = decode(files[INPUT], LIMITS)
    pairs = refs.get("ordered_rational_bindings")
    require(type(inputs) is dict and type(pairs) is list and all(
        type(pair) is list and len(pair) == 2 and all(type(item) is str for item in pair) for pair in pairs
    ) and [pair[0] for pair in pairs] == list(inputs)
        and inputs == {name: {"kind": "number", "value": value} for name, value in pairs}, CODE + "_INPUT")
    return inputs, scope["target"], requested["proposition"], requested["receipt_roles"]


def _worker(raw, files):
    # This compiler wire embeds source and request text including line breaks.
    # Compare those two strings to the exact originals before validating the remaining fields.
    worker = json.loads(raw)
    require(type(worker) is dict, CODE + "_WORKER")
    require(worker.pop("source_bytes", None) == files[SOURCE].decode("ascii")
            and worker.pop("input_request_bytes", None) == files[INPUT].decode("ascii"), CODE + "_WORKER_BYTES")
    canonical(worker, LIMITS)
    restored = {**worker, "source_bytes": files[SOURCE].decode("ascii"),
                "input_request_bytes": files[INPUT].decode("ascii")}
    require(json.dumps(restored, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
                       allow_nan=False).encode("ascii") == raw, CODE + "_WORKER")
    return worker


def _check_trace(receipt, trace, rows, source_length, target):
    source_pin = receipt["source_sha256"]
    require(type(trace) is list and type(receipt["trace"]) is list and type(rows) is list
            and len(trace) == len(receipt["trace"]) == target["reference_ordered_events"], CODE + "_TRACE")
    sites = {}
    for row in rows:
        span = row["span"]
        require(type(span) is list and len(span) == 2 and all(type(index) is int for index in span)
                and 0 <= span[0] <= span[1] <= source_length, CODE + "_TRACE_SITE")
        sites.setdefault((row["op"], span[0]), []).append(span)
    completions = []
    for event, projected in zip(receipt["trace"], trace, strict=True):
        start = event.get("source_start")
        kind = event.get("event")
        require(type(start) is int and 0 <= start < source_length and kind in EVENT_ROWS
                and event.get("source_sha256") == source_pin, CODE + "_TRACE_ORIGIN")
        matches = [span for op in EVENT_ROWS[kind] for span in sites.get((op, start), ())]
        fields = {key: value for key, value in event.items() if key not in {"source_start", "source_sha256"}}
        require(len(matches) == 1 and projected == {**fields, "span": matches[0]}, CODE + "_TRACE_PROJECTION")
        if kind == "task_success":
            require(type(event.get("index")) is int, CODE + "_TRACE_SCHEDULE")
            completions.append(event["index"])
    require(completions == target["scheduler_indices"] == [0, 1, 2, 3, 4], CODE + "_TRACE_SCHEDULE")


def _check_execution(marker, files, inputs, target):
    require(decode(files["expected_result"], LIMITS) == target, CODE + "_TARGET")
    _match(target, {"binding": "result", "status": "SUCCESS", "type": "Array<State>",
                    "reference_steps": 1323, "reference_ordered_events": 54}, CODE + "_TARGET")
    data = {role: decode(files[role], LIMITS) for role in (
        "compilation", "module_lock", "typed_ir", "execution_plan", "execution_receipt",
        "positioned_trace", "worker_source_rows", "worker_lowered_rows",
    )}
    source_pin = marker["roles"][SOURCE]["sha256"]
    compilation = data["compilation"]
    lock, typed, plan = data["module_lock"], data["typed_ir"], data["execution_plan"]
    root = {"name": "earth.diffusion_reservoirs", "version": "1", "source_sha256": source_pin}
    _match(lock, {"format": "scicert-v1-local-module-lock/1", "root": root,
                  "modules": [{**root, "source_bytes": len(files[SOURCE]), "imports": []}]}, CODE + "_LOCK")
    _match(compilation, {"format": "scicert-typed-source/1", "module": "earth.diffusion_reservoirs", "version": "1",
                         "source_sha256": source_pin, "lock": lock, "typed_ir": typed,
                         "execution_plan": plan}, CODE + "_COMPILATION")
    for role in ("compilation", "execution_receipt"):
        obj = data[role]
        require(type(obj) is dict and obj.get("identity") == _sha({k: v for k, v in obj.items() if k != "identity"}),
                CODE + "_COMPILER_IDENTITY", role)
    pins = {"compilation": compilation["identity"], "module_lock": _sha(lock),
            "typed_ir": _sha(typed), "execution_plan": _sha(plan)}
    _match(marker, {"binding": target["binding"], "compiler_identities": pins}, CODE + "_COMPILATION")
    limits = marker["limits"]
    receipt, trace = data["execution_receipt"], data["positioned_trace"]
    _match(receipt, {"format": "scicert-source-execution/1", "source_sha256": source_pin,
                     "compiled_identity": pins["compilation"], "inputs": inputs, "limits": limits, "lock": lock,
                     "binding": target["binding"], "outcome": target["status"], "value": target["value"],
                     "diagnostic": None, "steps": target["reference_steps"]}, CODE + "_RECEIPT")
    worker = _worker(files["worker_preparation"], files)
    _match(worker, {"format": "scicert-v1-native-translation-evidence/1", "profile": PROFILE,
                    "compilation": compilation, "source_sha256": source_pin, "compilation_identity": pins["compilation"],
                    "module_lock_sha256": pins["module_lock"], "typed_ir_sha256": pins["typed_ir"],
                    "execution_plan_sha256": pins["execution_plan"], "source_map": SOURCE_MAP, "limits": limits,
                    "native_source": data["worker_source_rows"], "native_typed_ir": data["worker_lowered_rows"],
                    "inputs": inputs, "input_request_sha256": _sha(inputs),
                    "input_request_bytes_sha256": marker["roles"][INPUT]["sha256"],
                    "execution": {"status": target["status"], "value": target["value"], "code": None,
                                  "steps": target["reference_steps"], "failure_span": None, "trace": trace}},
           CODE + "_WORKER")
    _check_trace(receipt, trace, data["worker_lowered_rows"], len(files[SOURCE]), target)
    return receipt["identity"]


def prepare_publication(raw, *, expected_publication, expected_request, original):
    require(type(raw) is bytes and _pin(expected_publication) and raw_digest(raw) == expected_publication
            and _pin(expected_request), CODE + "_PUBLICATION_PIN")
    marker = decode(raw, LIMITS)
    _match(marker, {"format": PUBLICATION, "status": "BOUNDED_WORKER_ORIGINALS_PREPARED",
                    "scope": PROFILE, "source_map": SOURCE_MAP, "proof_request_task": TASKS["task_id"],
                    "publication_task": TASKS["original_publication_task"], "formal_handoff": TASKS["requested_handoff"],
                    "authority": {"host_source_and_compiled_agreement": True, "native_proof_established": False,
                                  "scientific_qualification_established": False}}, CODE + "_PUBLICATION")
    candidate, commit = marker.get("candidate"), marker.get("source_commit")
    require(canonical(marker, LIMITS) == raw and type(candidate) is dict
            and candidate.keys() == {"source_digest", "build_digest", "registry_digest"}
            and all(_pin(value) for value in candidate.values()) and type(commit) is str and COMMIT.fullmatch(commit),
            CODE + "_CANDIDATE")
    try:
        files = _read_originals(marker, expected_request, original)
        inputs, target, proposition, receipt_roles = _request(marker, files)
        execution = _check_execution(marker, files, inputs, target)
    except (KeyError, AttributeError, TypeError, ValueError, RecursionError) as error:
        raise VerificationError(CODE + "_STRUCTURE") from error
    return {
        "format": "geolean-w39-compiler-input-preparation/1", "status": "FORMAL_REPLAY_OPEN",
        "publication_sha256": expected_publication, "proof_request_sha256": expected_request,
        "candidate": candidate, "source_commit": commit, "roles": marker["roles"],
        "execution_receipt_identity": execution, "target": target, "proposition": proposition,
        "receipt_roles": receipt_roles, "native_proof_established": False,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", required=True, type=Path)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--request-sha256", required=True)
    args = parser.parse_args(argv)
    try:
        path = args.publication.absolute()
        store = path.parent / "store" / "attachment"

        def read(path, size):
            require(path.is_file() and path.resolve(strict=True) == path, CODE + "_PATH")
            with path.open("rb") as stream:
                return stream.read(size + 1)

        report = prepare_publication(
            read(path, LIMITS.bytes), expected_publication=args.publication_sha256,
            expected_request=args.request_sha256, original=lambda pin, size: read(store / pin[7:9] / pin[9:], size),
        )
        sys.stdout.buffer.write(canonical(report, LIMITS) + b"\n")
    except (VerificationError, OSError) as error:
        print(error, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
