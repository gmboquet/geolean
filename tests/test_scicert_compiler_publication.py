"""Exercise host admission of a synthetic producer bundle without running SciCert."""

import json

import pytest

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_compiler_publication as prep


def _encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def _index(raw):
    return {"bytes": len(raw), "sha256": raw_digest(raw)}


def _bundle(*, change_span=False, change_request=False, replace_archive=False):
    source = b"module earth.diffusion_reservoirs version 1\n"
    source_pin = raw_digest(source)
    input_value = {"diffusivity": {"kind": "number", "value": "1/2"}}
    input_bytes = _encode(input_value) + b"\n"
    originals = {prep.SOURCE: source, prep.INPUT: input_bytes, prep.ARCHIVE: b"archived claim\n"}
    origin = "a" * 40
    inputs = {role: {**_index(raw), "revision": origin, "path": role} for role, raw in originals.items()}
    inputs["ordered_rational_bindings"] = [["diffusivity", "1/2"]]
    value = {"kind": "array", "items": []}
    target = {"binding": "result", "status": "SUCCESS", "type": "Array<State>", "value": value,
              "reference_steps": 1323, "reference_ordered_events": 54, "scheduler_indices": list(range(5))}
    request = {"format": "scicert-formal-proof-request/1", **prep.TASKS, "candidate": {
        "id": "W39-LANG03-coupled-diffusion", "language_version": "1.0", "original_inputs": inputs,
        "translation_receipt_format": "scicert-v1-native-translation-certificate/1", "target": target,
    }, "proposition": {"equality": "exact source and lowering"}, "receipt_roles": {}}
    request_pin = raw_digest(_encode(request))
    if change_request:
        request["proposition"]["equality"] = "changed source claim"
    if replace_archive:
        originals[prep.ARCHIVE] += b"changed\n"
    proof_request = _encode(request)
    candidate = {role + "_digest": raw_digest(role.encode()) for role in ("source", "build", "registry")}
    selection = {"format": prep.SELECTION, "candidate": candidate, "source_commit": origin,
                 "proof_request": {"path": "request.json", "sha256": raw_digest(proof_request)}}
    root = {"name": "earth.diffusion_reservoirs", "version": "1", "source_sha256": source_pin}
    lock = {"format": "scicert-v1-local-module-lock/1", "root": root,
            "modules": [{**root, "source_bytes": len(source), "imports": []}]}
    plan, limits = {"binding": "result"}, {"max_steps": 10000}
    rows = [{"op": "binding", "span": [0, 3]}, {"op": "parallelCollect", "span": [3, 9]}]
    ir = [{"kind": "let"}]
    artifact = {"format": "scicert-typed-source/1", "source_sha256": source_pin, "module": root["name"],
                "version": "1", "lock": lock, "typed_ir": ir, "execution_plan": plan}
    artifact["identity"] = raw_digest(_encode(artifact))
    pins = {"compilation": artifact["identity"], "module_lock": raw_digest(_encode(lock)),
            "typed_ir": raw_digest(_encode(ir)), "execution_plan": raw_digest(_encode(plan))}
    events = [{"event": "binding", "name": "result"}] * 49
    events += [{"event": "task_success", "index": index} for index in range(5)]
    receipt = {"format": "scicert-source-execution/1", "source_sha256": source_pin, "binding": "result",
               "inputs": input_value, "limits": limits, "lock": lock, "compiled_identity": artifact["identity"],
               "outcome": "SUCCESS", "value": value, "diagnostic": None, "steps": 1323,
               "trace": [{**row, "source_start": 0 if index < 49 else 3, "source_sha256": source_pin}
                         for index, row in enumerate(events)]}
    receipt["identity"] = raw_digest(_encode(receipt))
    trace = [{**row, "span": [0, 3] if index < 49 else [3, 9]} for index, row in enumerate(events)]
    if change_span:
        trace[0]["span"] = [0, 4]
    worker = {"format": "scicert-v1-native-translation-evidence/1", "profile": prep.PROFILE, "source_map": prep.SOURCE_MAP,
              "source_bytes": source.decode(), "input_request_bytes": input_bytes.decode(), "source_sha256": source_pin,
              "inputs": input_value, "input_request_sha256": raw_digest(_encode(input_value)),
              "input_request_bytes_sha256": raw_digest(input_bytes), "compilation": artifact,
              "compilation_identity": pins["compilation"], "module_lock_sha256": pins["module_lock"],
              "typed_ir_sha256": pins["typed_ir"], "execution_plan_sha256": pins["execution_plan"], "limits": limits,
              "native_source": [], "native_typed_ir": rows, "execution": {
                  "status": "SUCCESS", "value": value, "steps": 1323, "code": None, "failure_span": None, "trace": trace,
              }}
    stored = {**originals, "proof_request": proof_request, **{k: _encode(v) for k, v in {
        "selection": selection, "compilation": artifact, "module_lock": lock, "typed_ir": ir,
        "execution_plan": plan, "execution_receipt": receipt, "positioned_trace": trace,
        "worker_source_rows": [], "worker_lowered_rows": rows, "worker_preparation": worker, "expected_result": target,
    }.items()}}
    marker = canonical({"format": prep.PUBLICATION, "status": "BOUNDED_WORKER_ORIGINALS_PREPARED",
                        "scope": prep.PROFILE, "source_map": prep.SOURCE_MAP, "proof_request_task": prep.TASKS["task_id"],
                        "publication_task": prep.TASKS["original_publication_task"],
                        "formal_handoff": prep.TASKS["requested_handoff"], "candidate": candidate, "source_commit": origin,
                        "compiler_identities": pins, "binding": "result", "limits": limits,
                        "authority": {"host_source_and_compiled_agreement": True, "native_proof_established": False,
                                      "scientific_qualification_established": False},
                        "roles": {role: _index(raw) for role, raw in stored.items()}})
    return marker, request_pin, {raw_digest(raw): raw for raw in stored.values()}


def _prepare(**alter):
    marker, request_pin, stored = _bundle(**alter)
    return prep.prepare_publication(marker, expected_publication=raw_digest(marker), expected_request=request_pin,
                                    original=lambda pin, size: stored[pin])


def test_selected_compiler_bundle_retains_exact_inputs_and_open_proof():
    result = _prepare()
    assert result["status"] == "FORMAL_REPLAY_OPEN"
    assert result["native_proof_established"] is False
    assert result["target"]["reference_ordered_events"] == 54
    assert set(result["roles"]) == prep.ROLES


@pytest.mark.parametrize(("alter", "diagnostic"), [
    ("change_span", "_TRACE_PROJECTION"),
    ("change_request", "_REQUEST_PIN"),
    ("replace_archive", "_REQUEST_ORIGINAL"),
])
def test_repinned_manifest_cannot_change_selected_request_or_span(alter, diagnostic):
    with pytest.raises(VerificationError) as exc:
        _prepare(**{alter: True})
    assert exc.value.code == prep.CODE + diagnostic
