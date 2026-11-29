#!/usr/bin/env python3
"""Reopen the exact installed W39 bounded-worker inputs for formal binding."""

import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

from geolean.core import w39_worker_source
from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require


PUBLICATION = "scicert-w39-compiler-original-publication/1"
SELECTION = "scicert-w39-compiler-publication-selection/1"
TERMINAL_PUBLICATION = "scicert-w39-terminal-original-publication/1"
TERMINAL_SELECTION = "scicert-w39-terminal-publication-selection/1"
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
EXECUTION_ROLES = {
    "compilation", "module_lock", "typed_ir", "execution_plan", "execution_receipt", "positioned_trace",
    "worker_source_rows", "worker_lowered_rows", "worker_preparation", "expected_result",
}
ROLES = REQUEST_ORIGINALS | EXECUTION_ROLES | {"proof_request", "selection"}
TERMINAL_ORIGINALS = {"division_original", "while_limit_original", "failure_request", "success_request",
                      "acceptance_findings"}
TERMINAL_CASES = {
    "division_failure": ("division_original", "failure_request", "FAILED"),
    "while_exhaustion": ("while_limit_original", "failure_request", "RESOURCE_LIMIT"),
    "success": ("division_original", "success_request", "SUCCESS"),
}
TERMINAL_EXECUTION_ROLES = EXECUTION_ROLES | {"source_trace"}
TASKS = {
    "task_id": "PROOF-REQUEST-W39-LANG03", "original_publication_task": "W39-LANG03-PUBLISH-INPUTS",
    "formal_task": "GL-W39-LANG03", "requested_handoff": "GL-W39-LANG03-HANDOFF",
    "scicert_intake_task": "GEOLEAN-IN-W39-LANG03",
}
TERMINAL_TASKS = {key: task.replace("W39-LANG03", "W39-LANG02") for key, task in TASKS.items()}
EVENT_ROWS = {
    "call": ("call", "emitCall"), "return": ("call", "emitCall"), "binding": ("binding",),
    "iteration": ("forLoop", "whileLoop"), "break": ("stopLoop",), "continue": ("nextLoop",),
    "parallel_start": ("parallelCollect",), "task_start": ("parallelCollect",), "task_success": ("parallelCollect",),
    "call_failed": ("call", "emitCall"), "task_failed": ("parallelCollect",), "parallel_aborted": ("parallelCollect",),
}


def _match(value, expected, code):
    require(type(value) is dict and all(key in value and value[key] == item for key, item in expected.items()), code)


def _pin(value):
    return type(value) is str and DIGEST.fullmatch(value) is not None


def _sha(value):
    # SciCert's compiler hashes canonical JSON with no domain separator.
    return raw_digest(canonical(value, LIMITS))


def _read_originals(marker, expected_request, original, roles):
    index = marker.get("roles")
    require(type(index) is dict and index.keys() == roles, CODE + "_ROLES")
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


def _selected_request(marker, files, selection, tasks):
    index = marker["roles"]
    selected = decode(files["selection"], LIMITS)
    _match(selected, {"format": selection, "source_commit": marker["source_commit"],
                      "candidate": marker["candidate"]}, CODE + "_SELECTION")
    reference = selected.get("proof_request")
    _match(reference, {"sha256": index["proof_request"]["sha256"]}, CODE + "_SELECTION")
    require(set(selected) == {"format", "source_commit", "candidate", "proof_request"}
            and set(reference) == {"path", "sha256"} and type(reference["path"]) is str
            and reference["path"] and canonical(selected, LIMITS) == files["selection"], CODE + "_SELECTION")
    requested = decode(files["proof_request"], LIMITS)
    _match(requested, {"format": "scicert-formal-proof-request/1", **tasks}, CODE + "_REQUEST")
    _match(requested.get("candidate"), {"language_version": "1.0"}, CODE + "_REQUEST")
    return requested


def _original_request_refs(marker, refs, roles):
    index = marker["roles"]
    require(type(refs) is dict and {role for role, ref in refs.items() if type(ref) is dict} == roles,
            CODE + "_REQUEST_ORIGINAL")
    for role in roles:
        _match(refs[role], index[role], CODE + "_REQUEST_ORIGINAL")
        revision, path = refs[role].get("revision"), refs[role].get("path")
        require(type(revision) is str and COMMIT.fullmatch(revision) and type(path) is str and path,
                CODE + "_REQUEST_ORIGINAL", role)


def _request(marker, files):
    requested = _selected_request(marker, files, SELECTION, TASKS)
    scope = requested["candidate"]
    _match(scope, {"id": "W39-LANG03-coupled-diffusion",
                   "translation_receipt_format": "scicert-v1-native-translation-certificate/1"}, CODE + "_REQUEST")
    refs = scope["original_inputs"]
    _original_request_refs(marker, refs, REQUEST_ORIGINALS)
    inputs = decode(files[INPUT], LIMITS)
    pairs = refs.get("ordered_rational_bindings")
    require(type(inputs) is dict and type(pairs) is list and all(
        type(pair) is list and len(pair) == 2 and all(type(item) is str for item in pair) for pair in pairs
    ) and [pair[0] for pair in pairs] == list(inputs)
        and inputs == {name: {"kind": "number", "value": value} for name, value in pairs}, CODE + "_INPUT")
    return requested


def _worker(raw, source, original_input):
    # This compiler wire embeds source and request text including line breaks.
    # Compare those two strings to the exact originals before validating the remaining fields.
    worker = json.loads(raw)
    require(type(worker) is dict, CODE + "_WORKER")
    originals = {"source_bytes": source.decode("ascii"), "input_request_bytes": original_input.decode("ascii")}
    require(all(worker.pop(role, None) == text for role, text in originals.items()), CODE + "_WORKER_BYTES")
    canonical(worker, LIMITS)
    restored = {**worker, **originals}
    require(json.dumps(restored, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
                       allow_nan=False).encode("ascii") == raw, CODE + "_WORKER")
    return worker


def _check_trace(receipt, trace, rows, source_length, event_count):
    source_pin = receipt["source_sha256"]
    require(type(trace) is list and type(receipt["trace"]) is list and type(rows) is list
            and type(event_count) is int and len(trace) == len(receipt["trace"]) == event_count, CODE + "_TRACE")
    sites = {}
    for row in rows:
        span = row["span"]
        require(type(span) is list and len(span) == 2 and all(type(index) is int for index in span)
                and 0 <= span[0] <= span[1] <= source_length, CODE + "_TRACE_SITE")
        sites.setdefault((row["op"], span[0]), []).append(span)
    for event, projected in zip(receipt["trace"], trace, strict=True):
        start = event.get("source_start")
        kind = event.get("event")
        require(type(start) is int and 0 <= start < source_length and kind in EVENT_ROWS
                and event.get("source_sha256") == source_pin, CODE + "_TRACE_ORIGIN")
        matches = [span for op in EVENT_ROWS[kind] for span in sites.get((op, start), ())]
        fields = {key: value for key, value in event.items() if key not in {"source_start", "source_sha256"}}
        require(len(matches) == 1 and projected == {**fields, "span": matches[0]}, CODE + "_TRACE_PROJECTION")
        if kind in ("task_start", "task_success", "task_failed"):
            require(type(event.get("index")) is int, CODE + "_TRACE_SCHEDULE")


def _check_execution(files, *, module, source, input_raw, limits, outcome, value, diagnostic, steps, event_count):
    data = {role: decode(files[role], LIMITS) for role in EXECUTION_ROLES - {"worker_preparation", "expected_result"}}
    source_pin = raw_digest(source)
    inputs = decode(input_raw, LIMITS)
    compilation = data["compilation"]
    lock, typed, plan = data["module_lock"], data["typed_ir"], data["execution_plan"]
    root = {"name": module, "version": "1", "source_sha256": source_pin}
    _match(lock, {"format": "scicert-v1-local-module-lock/1", "root": root,
                  "modules": [{**root, "source_bytes": len(source), "imports": []}]}, CODE + "_LOCK")
    _match(compilation, {"format": "scicert-typed-source/1", "module": module, "version": "1",
                         "source_sha256": source_pin, "lock": lock, "typed_ir": typed,
                         "execution_plan": plan}, CODE + "_COMPILATION")
    for role in ("compilation", "execution_receipt"):
        obj = data[role]
        require(type(obj) is dict and obj.get("identity") == _sha({k: v for k, v in obj.items() if k != "identity"}),
                CODE + "_COMPILER_IDENTITY", role)
    pins = {"compilation": compilation["identity"], "module_lock": _sha(lock),
            "typed_ir": _sha(typed), "execution_plan": _sha(plan)}
    receipt, trace = data["execution_receipt"], data["positioned_trace"]
    _match(receipt, {"format": "scicert-source-execution/1", "source_sha256": source_pin,
                     "compiled_identity": pins["compilation"], "inputs": inputs, "limits": limits, "lock": lock,
                     "binding": "result", "outcome": outcome, "value": value, "diagnostic": diagnostic,
                     "steps": steps}, CODE + "_RECEIPT")
    require(type(steps) is int and type(receipt["steps"]) is int, CODE + "_RECEIPT")
    worker = _worker(files["worker_preparation"], source, input_raw)
    span = diagnostic["span"] if diagnostic else None
    failure_span = [span["start"], span["end"]] if span else None
    reason = diagnostic["code"] if diagnostic else None
    _match(worker, {"format": "scicert-v1-native-translation-evidence/1", "profile": PROFILE,
                    "compilation": compilation, "source_sha256": source_pin, "compilation_identity": pins["compilation"],
                    "module_lock_sha256": pins["module_lock"], "typed_ir_sha256": pins["typed_ir"],
                    "execution_plan_sha256": pins["execution_plan"], "source_map": SOURCE_MAP, "limits": limits,
                    "native_source": data["worker_source_rows"], "native_typed_ir": data["worker_lowered_rows"],
                    "inputs": inputs, "input_request_sha256": _sha(inputs),
                    "input_request_bytes_sha256": raw_digest(input_raw),
                    "execution": {"status": outcome, "value": value, "code": reason,
                                  "steps": steps, "failure_span": failure_span, "trace": trace}},
           CODE + "_WORKER")
    _check_trace(receipt, trace, data["worker_lowered_rows"], len(source), event_count)
    if outcome == "SUCCESS":
        require(all(row["event"] not in {"call_failed", "task_failed", "parallel_aborted"} for row in trace),
                CODE + "_TRACE_SCHEDULE")
    return receipt, pins


def _check_compiler_case(marker, files, target):
    require(decode(files["expected_result"], LIMITS) == target, CODE + "_TARGET")
    _match(target, {"binding": "result", "status": "SUCCESS", "type": "Array<State>",
                    "reference_steps": 1323, "reference_ordered_events": 54}, CODE + "_TARGET")
    receipt, pins = _check_execution(files, module="earth.diffusion_reservoirs", source=files[SOURCE],
                                     input_raw=files[INPUT], limits=marker["limits"], outcome=target["status"],
                                     value=target["value"], diagnostic=None, steps=target["reference_steps"],
                                     event_count=target["reference_ordered_events"])
    _match(marker, {"binding": target["binding"], "compiler_identities": pins}, CODE + "_COMPILATION")
    completions = [event["index"] for event in receipt["trace"] if event["event"] == "task_success"]
    require(completions == target["scheduler_indices"] == [0, 1, 2, 3, 4], CODE + "_TRACE_SCHEDULE")
    return receipt["identity"]


def _check_terminal_case(marker, files, case, target):
    source_role, input_role, outcome = TERMINAL_CASES[case]
    case_files = {role: files[case + "." + role] for role in TERMINAL_EXECUTION_ROLES}
    require(decode(case_files["expected_result"], LIMITS) == target, CODE + "_TARGET")
    source, input_raw = files[source_role], files[input_role]
    declared = marker["cases"][case]
    _match(declared, {"source_role": source_role, "input_role": input_role, "outcome": outcome,
                      "steps": target["steps"], "trace_events": target["trace_events"]}, CODE + "_TERMINAL_CASE")
    diagnostic = None
    if outcome == "SUCCESS":
        values = target["value_fields_in_task_order"]
        require(type(values) is list and len(values) == 4 and all(type(item) is str for item in values), CODE + "_TARGET")
        value = {"kind": "array", "items": [
            {"kind": "record", "type": "State", "fields": {"value": {"kind": "number", "value": item}}}
            for item in values
        ]}
    else:
        value, diagnostic = target["value"], target["diagnostic"]
        require(value is None and type(diagnostic) is dict and target["outcome"] == outcome
                and target["source_sha256"] == raw_digest(source)
                and target["request_sha256"] == raw_digest(input_raw), CODE + "_TARGET")
    receipt, _ = _check_execution(case_files, module="review.failed_workers", source=source, input_raw=input_raw,
                                  limits=declared["limits"], outcome=outcome, value=value, diagnostic=diagnostic,
                                  steps=target["steps"], event_count=target["trace_events"])
    trace = receipt["trace"]
    require(case_files["source_trace"] == canonical(trace, LIMITS)
            and declared["receipt_identity"] == receipt["identity"], CODE + "_TERMINAL_TRACE")
    started = [event["index"] for event in trace if event["event"] == "task_start"]
    completed = [event["index"] for event in trace if event["event"] == "task_success"]
    failed = [event["index"] for event in trace if event["event"] == "task_failed"]
    aborted = [event["never_started"] for event in trace if event["event"] == "parallel_aborted"]
    if outcome == "SUCCESS":
        require(started == completed == [0, 1, 2, 3] and not failed and not aborted, CODE + "_TRACE_SCHEDULE")
    else:
        require(target["trace_canonical_sha256"] == raw_digest(case_files["source_trace"])
                and len(failed) == 1 and completed + failed == started
                and started + target["never_started"] == [0, 1, 2, 3]
                and aborted == [target["never_started"]], CODE + "_TRACE_SCHEDULE")
    return {"receipt_identity": receipt["identity"], "started": started, "completed": completed,
            "failed": failed, "never_started": aborted[0] if aborted else []}


def _validated_marker(raw, expected_publication, expected_request, *, terminal):
    require(type(raw) is bytes and _pin(expected_publication) and raw_digest(raw) == expected_publication
            and _pin(expected_request), CODE + "_PUBLICATION_PIN")
    marker = decode(raw, LIMITS)
    tasks = TERMINAL_TASKS if terminal else TASKS
    wire, status = ((TERMINAL_PUBLICATION, "BOUNDED_WORKER_TERMINAL_ORIGINALS_PREPARED") if terminal else
                    (PUBLICATION, "BOUNDED_WORKER_ORIGINALS_PREPARED"))
    _match(marker, {"format": wire, "status": status, "binding": "result",
                    "scope": PROFILE, "proof_request_task": tasks["task_id"],
                    "publication_task": tasks["original_publication_task"], "formal_handoff": tasks["requested_handoff"],
                    "authority": {"host_source_and_compiled_agreement": True, "native_proof_established": False,
                                  "scientific_qualification_established": False}}, CODE + "_PUBLICATION")
    if not terminal:
        _match(marker, {"source_map": SOURCE_MAP}, CODE + "_PUBLICATION")
    candidate, commit = marker.get("candidate"), marker.get("source_commit")
    require(canonical(marker, LIMITS) == raw and type(candidate) is dict
            and candidate.keys() == {"source_digest", "build_digest", "registry_digest"}
            and all(_pin(value) for value in candidate.values()) and type(commit) is str and COMMIT.fullmatch(commit),
            CODE + "_CANDIDATE")
    return marker


def _prepare_publication(raw, *, expected_publication, expected_request, original, terminal,
                         include_return_context):
    marker = _validated_marker(raw, expected_publication, expected_request, terminal=terminal)
    try:
        if terminal:
            scoped_roles = {case + "." + role for case in TERMINAL_CASES for role in TERMINAL_EXECUTION_ROLES}
            roles = TERMINAL_ORIGINALS | scoped_roles | {"proof_request", "selection"}
            files = _read_originals(marker, expected_request, original, roles)
            request = _selected_request(marker, files, TERMINAL_SELECTION, TERMINAL_TASKS)
            scope = request["candidate"]
            refs, targets = scope["inputs"], scope["target"]
            _original_request_refs(marker, refs, TERMINAL_ORIGINALS)
            require(refs["selected_binding"] == "result" and type(targets) is dict
                    and targets.keys() == TERMINAL_CASES.keys() and type(marker["cases"]) is dict
                    and marker["cases"].keys() == TERMINAL_CASES.keys(), CODE + "_TERMINAL_CASE")
            executions = {"cases": {case: _check_terminal_case(marker, files, case, targets[case])
                                    for case in TERMINAL_CASES}}
        else:
            files = _read_originals(marker, expected_request, original, ROLES)
            request = _request(marker, files)
            executions = {"execution_receipt_identity": _check_compiler_case(marker, files, request["candidate"]["target"])}
    except (KeyError, AttributeError, TypeError, ValueError, RecursionError) as error:
        raise VerificationError(CODE + "_STRUCTURE") from error
    prepared = {
        "format": "geolean-w39-terminal-input-preparation/1" if terminal else "geolean-w39-compiler-input-preparation/1",
        "status": "FORMAL_REPLAY_OPEN",
        "publication_sha256": expected_publication, "proof_request_sha256": expected_request,
        "candidate": marker["candidate"], "source_commit": marker["source_commit"], "roles": marker["roles"],
        **executions, "target": request["candidate"]["target"], "proposition": request["proposition"],
        "receipt_roles": request["receipt_roles"], "native_proof_established": False,
    }
    if include_return_context:
        execution = (marker["cases"] if terminal else {
            key: marker[key] for key in ("compiler_identities", "limits", "source_map")
        })
        prepared["scicert_return_context"] = {
            "check_id": "W39-LANG02" if terminal else "W39-LANG03",
            "candidate": marker["candidate"], "source_commit": marker["source_commit"], "profile": marker["scope"],
            "publication_sha256": expected_publication, "proof_request_sha256": expected_request,
            "original_inventory_sha256": raw_digest(canonical(marker["roles"], LIMITS)),
            "execution_sha256": raw_digest(canonical(execution, LIMITS)),
        }
    return prepared, files


def prepare_publication(raw, *, expected_publication, expected_request, original, terminal=False,
                        include_return_context=False):
    report, _ = _prepare_publication(raw, expected_publication=expected_publication,
                                     expected_request=expected_request, original=original, terminal=terminal,
                                     include_return_context=include_return_context)
    return report


def prepare_proof_publication(raw, *, expected_publication, expected_request, original, terminal=False):
    """Render one owned Lean proof input on top of the exact original admission."""
    report, files = _prepare_publication(raw, expected_publication=expected_publication,
                                         expected_request=expected_request, original=original, terminal=terminal,
                                         include_return_context=True)
    if terminal:
        captures = {}
        for case, (source_role, input_role, _) in TERMINAL_CASES.items():
            source, request = files[source_role], files[input_role]
            captures[case] = source, request, _worker(files[case + ".worker_preparation"], source, request)
        proof = w39_worker_source.render_terminal(captures)
        namespace, declarations = w39_worker_source.TERMINAL_NAMESPACE, w39_worker_source.TERMINAL_DECLARATIONS
        path = "WorkerTerminalInput.lean"
    else:
        source, request = files[SOURCE], files[INPUT]
        proof = w39_worker_source.render_compiler(source, request, _worker(files["worker_preparation"], source, request))
        namespace, declarations = w39_worker_source.COMPILER_NAMESPACE, w39_worker_source.COMPILER_DECLARATIONS
        path = "WorkerCompilationInput.lean"
    report["owned_proof_source"] = {
        "path": path, "bytes": len(proof), "sha256": raw_digest(proof),
        "imports": [w39_worker_source.MODULE],
        "declarations": [namespace + "." + declaration for declaration in declarations],
    }
    return report, proof


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", required=True, type=Path)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--terminal-traces", action="store_true", help="admit the three-case W39-LANG02 publication")
    parser.add_argument("--scicert-return-context", action="store_true",
                        help="print the publication and execution digests for the SciCert handoff")
    parser.add_argument("--proof-output", type=Path, help="write owned Lean input and its marker to a new directory")
    args = parser.parse_args(argv)
    try:
        path = args.publication.absolute()
        store = path.parent / "store" / "attachment"

        def read(path, size):
            require(path.is_file() and path.resolve(strict=True) == path, CODE + "_PATH")
            with path.open("rb") as stream:
                return stream.read(size + 1)

        raw = read(path, LIMITS.bytes)
        options = {
            "expected_publication": args.publication_sha256, "expected_request": args.request_sha256,
            "original": lambda pin, size: read(store / pin[7:9] / pin[9:], size), "terminal": args.terminal_traces,
        }
        if args.proof_output is None:
            report = prepare_publication(raw, **options, include_return_context=args.scicert_return_context)
        else:
            output = args.proof_output.absolute()
            require(not output.exists() and not output.is_symlink(), CODE + "_OUTPUT_EXISTS")
            report, proof = prepare_proof_publication(raw, **options)
            with TemporaryDirectory(dir=output.parent, prefix=".worker-proof-") as temp:
                staged = Path(temp) / "preparation"
                staged.mkdir()
                (staged / report["owned_proof_source"]["path"]).write_bytes(proof)
                (staged / "worker-proof-preparation.json").write_bytes(canonical(report, LIMITS))
                require(not output.exists() and not output.is_symlink(), CODE + "_OUTPUT_EXISTS")
                staged.rename(output)
        sys.stdout.buffer.write(canonical(report, LIMITS) + b"\n")
    except (VerificationError, OSError) as error:
        print(error, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
