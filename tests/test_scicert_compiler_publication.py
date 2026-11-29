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


def test_compiler_return_context_binds_exact_publication_and_execution():
    marker, request_pin, stored = _bundle()
    publication_pin = raw_digest(marker)
    report = prep.prepare_publication(marker, expected_publication=publication_pin, expected_request=request_pin,
                                      original=lambda pin, size: stored[pin], include_return_context=True)
    original = json.loads(marker)
    assert report["scicert_return_context"] == {
        "check_id": "W39-LANG03", "publication_sha256": publication_pin, "proof_request_sha256": request_pin,
        "profile": prep.PROFILE, "candidate": original["candidate"], "source_commit": original["source_commit"],
        "original_inventory_sha256": raw_digest(canonical(original["roles"])),
        "execution_sha256": raw_digest(canonical({
            "compiler_identities": original["compiler_identities"], "limits": original["limits"],
            "source_map": original["source_map"],
        })),
    }
    assert report["native_proof_established"] is False


@pytest.mark.parametrize(("alter", "diagnostic"), [
    ("change_span", "_TRACE_PROJECTION"),
    ("change_request", "_REQUEST_PIN"),
    ("replace_archive", "_REQUEST_ORIGINAL"),
])
def test_repinned_manifest_cannot_change_selected_request_or_span(alter, diagnostic):
    with pytest.raises(VerificationError) as exc:
        _prepare(**{alter: True})
    assert exc.value.code == prep.CODE + diagnostic


def _terminal_bundle(*, reorder_failure=False, include_return_context=False, render_proof=False,
                     out_of_scope_constructor=False):
    sources = {'division_original': b'division\n', 'while_limit_original': b'while limit\n'}
    requests = {'failure_request': b'{"threshold":{"kind":"number","value":"1/1"}}\n',
                'success_request': b'{"threshold":{"kind":"number","value":"4/1"}}\n'}
    originals = {**sources, **requests, 'acceptance_findings': b'{}\n'}
    root_revision = 'b' * 40
    inputs = {**{key: {**_index(raw), 'revision': root_revision, 'path': key} for key, raw in originals.items()},
              'selected_binding': 'result'}
    targets, declarations = {}, {}
    unsigned = {role + '_digest': raw_digest(role.encode()) for role in ('source', 'build', 'registry')}
    for case, (source_role, input_role, outcome) in prep.TERMINAL_CASES.items():
        source, input_raw = sources[source_role], requests[input_role]
        pin, input_pin = raw_digest(source), raw_digest(input_raw)
        rationals = json.loads(input_raw)
        root = {'name': 'review.failed_workers', 'version': '1', 'source_sha256': pin}
        lock = {'format': 'scicert-v1-local-module-lock/1', 'root': root,
                'modules': [{**root, 'source_bytes': len(source), 'imports': []}]}
        plan, ir, limits = {'binding': 'result'}, [], {'max_steps': 4096}
        if render_proof:
            limits.update(max_depth=64, max_bits=16384, max_trace_events=4096, max_calls=4096, max_elements=4096)
        compiled = {'format': 'scicert-typed-source/1', 'source_sha256': pin, 'module': root['name'], 'version': '1',
                    'lock': lock, 'typed_ir': ir, 'execution_plan': plan}
        compiled['identity'] = raw_digest(_encode(compiled))
        completed = 4 if outcome == 'SUCCESS' else (1 if case == 'division_failure' else 2)
        events = []
        for index in range(completed):
            events.extend([{'event': 'task_start', 'index': index}, {'event': 'task_success', 'index': index}])
        reason = span = diagnostic = value = None
        if outcome == 'SUCCESS':
            values = ['2/1', '8/3', '4/1', '8/1']
            value = {'kind': 'array', 'items': [
                {'kind': 'record', 'type': 'State', 'fields': {'value': {'kind': 'number', 'value': rational}}}
                for rational in values
            ]}
            target = {'value_fields_in_task_order': values}
        else:
            reason = 'DIVISION_BY_ZERO' if outcome == 'FAILED' else 'RESOURCE_LIMIT'
            span = [0, 1]
            missing = list(range(completed + 1, 4))
            diagnostic = {'code': reason, 'span': {'start': 0, 'end': 1, 'line': 1, 'column': 1}, 'source_sha256': pin}
            events.extend([{'event': 'task_start', 'index': completed},
                           {'event': 'task_failed', 'index': completed, 'reason': reason},
                           {'event': 'parallel_aborted', 'never_started': missing}])
            target = {'outcome': outcome, 'value': None, 'never_started': missing, 'diagnostic': diagnostic,
                      'source_sha256': pin, 'request_sha256': input_pin}
        target.update(steps=30, trace_events=len(events))
        trace = [{**event, 'source_start': 0, 'source_sha256': pin} for event in events]
        if diagnostic:
            target['trace_canonical_sha256'] = raw_digest(_encode(trace))
        if reorder_failure and case == 'while_exhaustion':
            trace[-2], trace[-1] = trace[-1], trace[-2]
        positioned = [{key: item for key, item in row.items() if not key.startswith('source_')} | {'span': [0, 1]}
                      for row in trace]
        receipt = {'format': 'scicert-source-execution/1', 'source_sha256': pin, 'binding': 'result',
                   'inputs': rationals, 'limits': limits, 'lock': lock, 'compiled_identity': compiled['identity'],
                   'outcome': outcome, 'value': value, 'diagnostic': diagnostic, 'steps': target['steps'], 'trace': trace}
        receipt['identity'] = raw_digest(_encode(receipt))
        typed_rows = [{'op': 'parallelCollect', 'span': [0, 1]}]
        syntax_rows = []
        if render_proof:
            typed_rows = [
                {'op': 'inputRational', 'args': ['threshold'], 'children': [], 'span': [1, 2], 'type': 'stmt'},
                {'op': 'recordDecl', 'args': ['State', ['value']], 'children': [], 'span': [2, 3], 'type': 'stmt'},
                {'op': 'parallelCollect', 'args': ['i', 'samples', '4'], 'children': [],
                 'span': [0, 1], 'type': 'stmt'},
                {'op': 'call', 'args': ['collect'], 'children': [], 'span': [3, 4],
                 'type': ['recordArray', 'State']},
                {'op': 'binding', 'args': [], 'children': [3], 'span': [4, 5], 'type': 'stmt'},
                {'op': 'program', 'args': ['review.failed_workers', '1'], 'children': [0, 1, 2, 4],
                 'span': [0, len(source)], 'type': 'stmt'},
            ]
            if out_of_scope_constructor:
                typed_rows[1]['args'][0] = 'State"; untrusted'
            syntax_rows = [{key: row[key] for key in ('op', 'args', 'children')} for row in typed_rows]
        worker = {'format': 'scicert-v1-native-translation-evidence/1', 'profile': prep.PROFILE,
                  'source_bytes': source.decode(), 'input_request_bytes': input_raw.decode(), 'source_sha256': pin,
                  'source_map': prep.SOURCE_MAP, 'input_request_bytes_sha256': input_pin,
                  'inputs': rationals, 'input_request_sha256': raw_digest(_encode(rationals)), 'limits': limits,
                  'compilation': compiled, 'compilation_identity': compiled['identity'],
                  'module_lock_sha256': raw_digest(_encode(lock)), 'typed_ir_sha256': raw_digest(_encode(ir)),
                  'execution_plan_sha256': raw_digest(_encode(plan)), 'native_source': syntax_rows, 'native_typed_ir': typed_rows,
                  'execution': {'status': outcome, 'code': reason, 'value': value, 'steps': target['steps'],
                                'failure_span': span, 'trace': positioned}}
        originals.update({case + '.' + role: _encode(item) for role, item in {
            'compilation': compiled, 'module_lock': lock, 'typed_ir': ir, 'execution_plan': plan,
            'execution_receipt': receipt, 'source_trace': trace, 'positioned_trace': positioned,
            'worker_source_rows': syntax_rows, 'worker_lowered_rows': typed_rows, 'worker_preparation': worker,
            'expected_result': target,
        }.items()})
        targets[case] = target
        declarations[case] = {'source_role': source_role, 'input_role': input_role, 'outcome': outcome,
                              'limits': limits, 'steps': target['steps'], 'trace_events': len(events),
                              'receipt_identity': receipt['identity']}
    request = _encode({'format': 'scicert-formal-proof-request/1', **prep.TERMINAL_TASKS,
                       'candidate': {'language_version': '1.0', 'inputs': inputs, 'target': targets},
                       'proposition': {'source': 'original bounded workers'}, 'receipt_roles': {}})
    request_pin = raw_digest(request)
    originals.update(proof_request=request, selection=_encode({
        'format': prep.TERMINAL_SELECTION, 'candidate': unsigned, 'source_commit': root_revision,
        'proof_request': {'path': 'request.json', 'sha256': request_pin},
    }))
    marker = _encode({'format': prep.TERMINAL_PUBLICATION, 'status': 'BOUNDED_WORKER_TERMINAL_ORIGINALS_PREPARED',
                      'scope': prep.PROFILE, 'binding': 'result', 'proof_request_task': prep.TERMINAL_TASKS['task_id'],
                      'publication_task': prep.TERMINAL_TASKS['original_publication_task'],
                      'formal_handoff': prep.TERMINAL_TASKS['requested_handoff'], 'candidate': unsigned,
                      'source_commit': root_revision, 'cases': declarations,
                      'roles': {role: _index(raw) for role, raw in originals.items()},
                      'authority': {'host_source_and_compiled_agreement': True, 'native_proof_established': False,
                                    'scientific_qualification_established': False}})
    stored = {raw_digest(raw): raw for raw in originals.values()}
    if render_proof:
        return prep.prepare_proof_publication(marker, expected_publication=raw_digest(marker), expected_request=request_pin,
                                              original=lambda pin, size: stored[pin], terminal=True)
    return prep.prepare_publication(marker, expected_publication=raw_digest(marker), expected_request=request_pin,
                                    original=lambda pin, size: stored[pin], terminal=True,
                                    include_return_context=include_return_context)


def test_terminal_bundle_reports_attempted_failed_and_never_started_workers():
    report = _terminal_bundle(include_return_context=True)
    assert report['status'] == 'FORMAL_REPLAY_OPEN'
    division = report['cases']['division_failure']
    assert (division['started'], division['completed'], division['failed'], division['never_started']) == (
        [0, 1], [0], [1], [2, 3],
    )
    assert report['cases']['while_exhaustion']['never_started'] == [3]
    assert report['cases']['success']['completed'] == [0, 1, 2, 3]
    context = report['scicert_return_context']
    assert context['check_id'] == 'W39-LANG02'
    assert all(context[key] == report[key] for key in ('candidate', 'publication_sha256', 'proof_request_sha256'))
    assert context['original_inventory_sha256'] == raw_digest(canonical(report['roles']))


def test_terminal_proof_input_retains_all_case_rows_and_exact_named_scope():
    report, proof = _terminal_bundle(render_proof=True)
    scope = report['owned_proof_source']
    assert scope['sha256'] == raw_digest(proof) and scope['bytes'] == len(proof)
    assert scope['path'] == 'WorkerTerminalInput.lean'
    assert scope['declarations'] == [
        'GeoLean.LoopFailureEvidence.division_failure_trace',
        'GeoLean.LoopFailureEvidence.while_limit_failure_trace',
        'GeoLean.LoopFailureEvidence.changed_request_succeeds',
        'GeoLean.LoopFailureEvidence.parallel_failures_do_not_project_to_legacy_results',
        'GeoLean.LoopFailureEvidence.profile_rejection_has_no_runtime_diagnostic',
    ]
    assert b'namespace while_exhaustion' in proof and b'.parallelAborted' in proof
    assert b'.recordArray "State" [[("value", ((2 : Rat) / 1))]' in proof
    assert report['native_proof_established'] is False


def test_repinned_worker_packet_cannot_emit_an_out_of_profile_source_token():
    with pytest.raises(VerificationError) as exc:
        _terminal_bundle(render_proof=True, out_of_scope_constructor=True)
    assert exc.value.code == 'W39_WORKER_PROOF_SOURCE_STRING'


def test_terminal_bundle_refuses_a_reordered_failure_trace_with_new_receipt_identity():
    with pytest.raises(VerificationError) as exc:
        _terminal_bundle(reorder_failure=True)
    assert exc.value.code == prep.CODE + '_TRACE_SCHEDULE'
