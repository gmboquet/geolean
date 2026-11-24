"""Select closed feedback replay files from an admitted Water–Carbon publication."""

from dataclasses import dataclass

from .codec import canonical, decode, raw_digest
from .errors import require
from .water_carbon_feedback_native import (
    CONTROLLED_FEEDBACK_DECLARATION, CONTROLLED_FEEDBACK_FORMAT, CONTROLLED_FEEDBACK_ROLE,
    MAX_FEEDBACK_STATEMENT_BYTES, MAX_ORIGINAL_BYTES, ROLES, ControlledFeedbackBinding, _approved,
)
from .water_carbon_signed_inputs import LIMITS, _CANDIDATE, _fields, _object, _pin, _pins


_CONTROL_NAMES = {"water": "receiving-water-volume", "carbon": "dissolved-carbon-stock"}
_RUN_NAMES = {"baseline": "baseline", **_CONTROL_NAMES}
_RUNS = tuple(_RUN_NAMES.values())
_CONTROLS = tuple(_CONTROL_NAMES.values())
_INPUT_HEADER = b"scicert-water-carbon-feedback-input/1\n"
_MAX_RUN_BYTES = 300_000
_MAX_PACKET_BYTES = len(_INPUT_HEADER) + 4 + 2 * _MAX_RUN_BYTES
_ROOT = "WATER_CARBON_SIGNED_FEEDBACK"


@dataclass(frozen=True)
class FeedbackReplayFiles:
    approval: bytes
    originals: tuple[bytes, ...]


def _matches(document, expected, code):
    require(all(document.get(name) == value for name, value in expected.items()), code)


def _document(read, pin, maximum=MAX_ORIGINAL_BYTES):
    return _object(decode(read(pin, maximum), LIMITS), _ROOT)


def _receiver_roles(receipt, scope, read):
    code = _ROOT + "_RECEIVER"
    observed = _object(receipt.get("receiver"), code)
    roots = _fields(scope.get("receiver"), (
        "receiver_protocol_sha256", "receiver_run_sha256", "receiver_input_sha256", "configuration_sha256",
        "output_sha256", "read_witness_sha256", "observer_attestation_sha256", "workload_protocol_sha256",
        "workload_report_sha256",
    ), code)
    protocol_pin, run_pin = (roots[key] for key in ("receiver_protocol_sha256", "receiver_run_sha256"))
    _matches(receipt, {"receiver_protocol_sha256": protocol_pin, "receiver_run_sha256": run_pin}, code)
    _matches(observed, {key: pin for key, pin in roots.items()
                        if key not in ("receiver_protocol_sha256", "receiver_run_sha256")}, code)
    protocol, run = _document(read, protocol_pin), _document(read, run_pin)
    transfer = _pin(receipt.get("transfer_request_sha256"), code)
    registration = roots["receiver_input_sha256"]
    configuration, output = roots["configuration_sha256"], roots["output_sha256"]
    _matches(protocol, {"format": "scicert-water-carbon-receiver-run-protocol/5", "transfer_request": transfer,
                        "receiver_input": registration, "workload_protocol": roots["workload_protocol_sha256"]}, code)
    _matches(_object(protocol.get("receiver"), code), {"configuration": configuration}, code)
    _matches(run, {"format": "scicert-water-carbon-receiver-run/1", "protocol_sha256": protocol_pin,
                   "output": output, "read_witness": roots["read_witness_sha256"],
                   "observer_attestation": roots["observer_attestation_sha256"],
                   "workload_report": roots["workload_report_sha256"]}, code)

    witness = _document(read, roots["read_witness_sha256"])
    _matches(witness, {"format": "scicert-water-carbon-receiver-read-witness/1", "protocol_sha256": protocol_pin,
                       "transfer_request_sha256": transfer, "receiver_input_sha256": registration,
                       "configuration_sha256": configuration, "output_sha256": output,
                       "workload_protocol_sha256": roots["workload_protocol_sha256"],
                       "workload_report_sha256": roots["workload_report_sha256"]}, code)
    declared = _document(read, registration)
    witnessed_read = _object(witness.get("input_read"), code)
    candidate = _pin(witnessed_read.get("candidate_sha256"), code)
    require(declared.get("candidate") == candidate and type(witnessed_read.get("bytes")) is int
            and witnessed_read["bytes"] == len(read(candidate, MAX_ORIGINAL_BYTES)), code)
    _matches(_document(read, transfer), {"receiver_input": registration}, code)
    _matches(_document(read, configuration), {"receiver_input_sha256": registration}, code)
    _matches(_document(read, output), {"receiver_input_sha256": registration, "configuration_sha256": configuration,
                                      "candidate_sha256": candidate}, code)
    pins = {"configuration": configuration, "stock_registration": registration, "stock_candidate": candidate,
            "stock_output": output}
    return protocol, run, witness, pins


def _execution_roles(scope, receipt, protocol, run, witness, read):
    code = _ROOT + "_WORKLOAD"
    feedback = _fields(scope.get("feedback"), (
        "execution_protocol", "producer_source", "producer_environment", "workload_protocol", "workload_report",
        "execution_attestation", "attestation_payload", "attestation_signature", "workload_inputs",
    ), code)
    _matches(_object(receipt.get("feedback"), code), {"execution_originals": feedback}, code)
    _matches(protocol, {"feedback_execution_protocol": feedback["execution_protocol"]}, code)
    _matches(run, {"feedback_execution_attestation": feedback["execution_attestation"]}, code)
    plan = _document(read, feedback["execution_protocol"])
    protocol_pin = _pin(protocol.get("feedback_protocol"), code)
    workload_pin, report_pin = feedback["workload_protocol"], feedback["workload_report"]
    _matches(plan, {"format": "scicert-water-carbon-feedback-execution-protocol/1", "feedback_protocol": protocol_pin,
                    "workload_protocol": workload_pin}, code)
    _matches(_object(plan.get("producer"), code), {"source": feedback["producer_source"],
                                                 "environment": feedback["producer_environment"]}, code)
    design = _document(read, protocol_pin)
    _matches(design, {"format": "scicert-water-carbon-feedback-protocol/1", **{name: witness[name] for name in (
        "transfer_request_sha256", "receiver_input_sha256", "configuration_sha256",
    )}}, code)
    requests = _fields(design.get("requests"), _RUNS, code)
    trajectories = _fields(witness.get("feedback_trajectories"), _RUNS, code)
    packets = _fields(feedback["workload_inputs"], _RUNS, code)
    model_pin = _pin(design.get("model_sha256"), code)
    model = read(model_pin, _MAX_RUN_BYTES)

    envelope = _document(read, feedback["execution_attestation"])
    _matches(envelope, {"subject": feedback["execution_protocol"], "purpose": "review",
                        "signer_id": plan.get("observer")}, code)
    for envelope_role, feedback_role in (("payload", "attestation_payload"), ("signature", "attestation_signature")):
        _matches(_object(envelope.get(envelope_role), code), {"sha256": feedback[feedback_role]}, code)
    statement = _document(read, feedback["attestation_payload"])
    _matches(statement, {"format": "scicert-water-carbon-feedback-execution-attestation/1",
                         "execution_protocol_sha256": feedback["execution_protocol"],
                         "receiver_protocol_sha256": witness["protocol_sha256"], "feedback_protocol_sha256": protocol_pin,
                         "workload_protocol_sha256": workload_pin, "workload_report_sha256": report_pin,
                         "host_id": plan.get("host_id")}, code)
    measured = _fields(statement.get("runs"), _RUNS, code)
    workload, report = _document(read, workload_pin), _document(read, report_pin)
    _matches(workload, {"format": "scicert-host-job-performance-protocol/1", "task": "L-WATER-CARBON-FEEDBACK"}, code)
    _matches(report, {"format": "scicert-host-job-performance-report/1", "protocol_digest": workload_pin}, code)
    cases, attempts = workload.get("cases"), report.get("attempts")
    require(type(cases) is list and type(attempts) is list and len(cases) == len(attempts) == len(_RUNS), code)

    pins = {"protocol": protocol_pin, "model": model_pin}
    for (role, name), case, attempt in zip(_RUN_NAMES.items(), cases, attempts, strict=True):
        request_pin, trajectory_pin, packet_pin = requests[name], trajectories[name], packets[name]
        _matches(_object(case, code), {"id": name, "role": "producer", "sessions": 1, "warm_repetitions": 0,
                                      "implementation": _pin(statement.get("implementation_sha256"), code),
                                      "input": packet_pin}, code)
        _matches(_object(attempt, code), {"case": name, "role": "producer", "session": 0, "iteration": 0,
                                         "phase": "cold", "status": "COMPLETED", "result_digest": trajectory_pin}, code)
        request = read(request_pin, _MAX_RUN_BYTES)
        packet = read(packet_pin, _MAX_PACKET_BYTES)
        require(packet == _INPUT_HEADER + len(model).to_bytes(4, "big") + model + request, code, name)
        _matches(_object(measured[name], code), {"input_sha256": packet_pin, "input_bytes": len(packet),
                                                 "trajectory_sha256": trajectory_pin}, code)
        _matches(_object(decode(request, LIMITS), code), {"model_digest": model_pin}, code)
        _matches(_document(read, trajectory_pin, _MAX_RUN_BYTES), {"model_digest": model_pin,
                                                                 "request_digest": request_pin}, code)
        pins[f"{role}_request"], pins[f"{role}_trajectory"] = request_pin, trajectory_pin
    return pins


def _paired_fields(scope, receipt, approval, protocol, run, protocol_pin, read, field_read):
    code = _ROOT + "_FIELD"
    fields = _object(scope.get("field_observations"), code)
    scoped = _fields(fields.get("paired_controls"), _CONTROLS, code)
    observed_fields = _object(receipt.get("field_observations"), code)
    paired = _object(observed_fields.get("paired_controls"), code)
    observed = _fields(paired.get("by_control"), _CONTROLS, code)
    selections = _fields(protocol.get("feedback_observations"), _CONTROLS, code)
    envelopes = _fields(run.get("feedback_observation_attestations"), _CONTROLS, code)
    adoptions = _object(approval.get("field_worksheet_adoptions"), code)
    role_pins, field_approvals = {}, {}
    for role, name in _CONTROL_NAMES.items():
        row, observed_row = _object(scoped[name], code), _object(observed[name], code)
        selection_pin, attestation_pin = _pin(selections[name], code), _pin(envelopes[name], code)
        measurement_pin = _pin(row.get("measurement_sha256"), code)
        series, procedure, worksheet = (_pin(row.get(key), code) for key in
                                         ("measurement_series_sha256", "measurement_procedure_sha256",
                                          "source_original_sha256"))
        field_roots = {"selection_sha256": selection_pin, "measurement_sha256": measurement_pin,
                       "source_original_sha256": worksheet, "field_attestation_sha256": attestation_pin,
                       **{key: _pin(row.get(key), code) for key in
                          ("field_origin_payload_sha256", "field_origin_signature_sha256")}}
        _matches(row, field_roots, code)
        _matches(observed_row, field_roots, code)
        reconstructed = _object(observed_row.get("worksheet_reconstruction"), code)
        basis = _object(row.get("shared_calibration_basis"), code)
        _pins(basis.values(), code)
        original_method = {"measurement_series_sha256": series, "measurement_procedure_sha256": procedure}
        _matches(reconstructed, {**original_method, "selection_sha256": selection_pin,
                                 "measurement_sha256": measurement_pin, "worksheet_sha256": worksheet,
                                 "shared_calibration_basis": basis, "calibrated_measurement_reconstructed": True,
                                 "adoption_attestation_sha256": _pin(adoptions.get(selection_pin), code)}, code)
        _matches(row, {"worksheet_sha256": worksheet,
                       "adoption_attestation_sha256": reconstructed["adoption_attestation_sha256"]}, code)

        selection, envelope = _document(read, selection_pin), _document(read, attestation_pin)
        peer, = set(_CONTROLS) - {name}
        common = {**original_method, "feedback_protocol_sha256": protocol_pin,
                  "perturbed_state": name, "response_state": peer}
        observer = selection.get("field_observer")
        require(type(observer) is str and bool(observer.strip()), code)
        _matches(selection, {**common, "format": "scicert-water-carbon-feedback-observation-selection/1",
                             "shared_calibration_basis": basis}, code)
        _matches(envelope, {"subject": measurement_pin, "purpose": "origin", "signer_id": observer}, code)
        for key in ("payload", "signature"):
            _matches(_object(envelope.get(key), code), {"sha256": field_roots[f"field_origin_{key}_sha256"]}, code)
        origin = _document(read, field_roots["field_origin_payload_sha256"])
        _matches(origin, {"format": "scicert-water-carbon-feedback-measurement-origin/1",
                          "selection_sha256": selection_pin, "measurement_sha256": measurement_pin}, code)
        _matches(_document(field_read, measurement_pin), {**common, "source_original_sha256": worksheet,
                 "format": "scicert-water-carbon-feedback-paired-measurement/1"}, code)
        field_read(worksheet, LIMITS.bytes)
        role_pins[f"{role}_selection"], role_pins[f"{role}_measurement"] = selection_pin, measurement_pin
        field_approvals[role] = {**original_method, "source_original_sha256": worksheet,
                                 "field_observer": observer, "shared_calibration_basis": basis}
    return role_pins, field_approvals


def select_feedback_replay_files(inputs, *, budget):
    """Recover the approved role bytes in the closed Lean replay's fixed order."""
    manifest = inputs.publication
    approval = _document(inputs.read_original, manifest["approval_sha256"], LIMITS.bytes)
    receipt = _document(inputs.read_original, manifest["published_receipt_sha256"], LIMITS.bytes)
    scope = manifest["scope"]["input_roots"]
    approved = _object(approval.get("originals"), _ROOT)
    released = _pins(approval["released_field_sha256s"], _ROOT)

    def read(pin, maximum):
        require(_pin(pin, _ROOT) in approved and pin not in released, _ROOT + "_ORIGINAL", pin)
        return inputs.read_original(pin, min(maximum, budget.limits.bytes))

    def field_read(pin, maximum):
        require(_pin(pin, _ROOT) in released, _ROOT + "_FIELD_RELEASE", pin)
        return inputs.read_original(pin, min(maximum, budget.limits.bytes))

    protocol, run, witness, pins = _receiver_roles(receipt, scope, read)
    pins.update(_execution_roles(scope, receipt, protocol, run, witness, read))
    fields, field_approvals = _paired_fields(scope, receipt, approval, protocol, run, pins["protocol"], read, field_read)
    pins.update(fields)
    replay_approval = canonical({"transfer_request_sha256": witness["transfer_request_sha256"], "originals": pins,
                                 "field_approvals": field_approvals}, budget.limits)
    _approved(replay_approval, budget.limits)
    originals = []
    remaining = budget.limits.bytes - len(replay_approval)
    for role in ROLES:
        reader = field_read if role in ("water_measurement", "carbon_measurement") else read
        require(remaining > 0, _ROOT + "_REPLAY_BYTES")
        raw = reader(pins[role], min(remaining, MAX_ORIGINAL_BYTES))
        remaining -= len(raw)
        originals.append(raw)
    return FeedbackReplayFiles(replay_approval, tuple(originals))


def select_feedback_statement(inputs, selected, *, budget):
    """Bind the signed statement to the measured publication and replay context."""
    code = _ROOT + "_STATEMENT"
    request = inputs.request
    require(request["claims"][CONTROLLED_FEEDBACK_ROLE]["declaration"] == CONTROLLED_FEEDBACK_DECLARATION, code)
    raw = inputs.read_statement(CONTROLLED_FEEDBACK_ROLE)
    require(0 < len(raw) <= min(budget.limits.bytes, MAX_FEEDBACK_STATEMENT_BYTES), code)
    budget.tick(len(raw))
    roots = request["inputs"]
    expected = {
        "format": CONTROLLED_FEEDBACK_FORMAT, "role": CONTROLLED_FEEDBACK_ROLE,
        "declaration": CONTROLLED_FEEDBACK_DECLARATION,
        "publication_sha256": roots["publication"], "proof_request_sha256": roots["proof_request"],
        "link_graph_sha256": roots["link_graph"], "published_approval_sha256": inputs.publication["approval_sha256"],
        "replay_approval_sha256": raw_digest(selected.approval),
        "model_sha256": raw_digest(selected.originals[ROLES.index("model")]), "candidate": request["candidate"],
    }
    statement = _fields(decode(raw, budget.limits), (*expected, "claim"), code)
    _matches(statement, expected, code)
    require(raw == canonical(statement, budget.limits), code)
    claim = canonical(_object(statement["claim"], code), budget.limits)
    require(len(claim) <= MAX_ORIGINAL_BYTES, code)
    return ControlledFeedbackBinding(
        publication=roots["publication"], proof_request=roots["proof_request"], link_graph=roots["link_graph"],
        published_approval=inputs.publication["approval_sha256"],
        candidate=tuple(request["candidate"][key] for key in _CANDIDATE), original=raw, claim=claim,
    )
