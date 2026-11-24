"""Exercise the signed publication reader with the closed feedback proof's file roles."""

from pathlib import Path
from tarfile import open as open_archive
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.water_carbon_feedback_native import (
    CONTROLLED_FEEDBACK_DECLARATION, CONTROLLED_FEEDBACK_FILENAME, ROLES, SelectedFiles, _render,
)
from geolean.core.water_carbon_signed_feedback import select_feedback_replay_files
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from test_water_carbon_signed_inputs import Packet, tagged
from tools.replay_water_carbon_feedback import replay_candidate


_FIXTURE = (Path(__file__).resolve().parents[1] / "release/formal-handoffs/GL-L-WATER-CARBON" /
            "feedback-closed-file-claim-native-evidence.tar.gz")
_CONTROLS = {"water": "receiving-water-volume", "carbon": "dissolved-carbon-stock"}
_CASES = {"baseline": "baseline", **_CONTROLS}


def _proof_fixture():
    with open_archive(_FIXTURE) as archive:
        def read(member):
            with archive.extractfile("positive/" + member) as stream:
                return stream.read()

        return {role: read(f"originals/{role}.json") for role in ROLES}, read("claim.json")


def _add_workload(packet, originals, pins, variant):
    model = originals["model"]
    implementation = tagged("measured implementation")
    request_packet = {}
    for role, name in _CASES.items():
        raw = (b"scicert-water-carbon-feedback-input/1\n" + len(model).to_bytes(4, "big") + model +
               originals[f"{role}_request"])
        request_packet[name] = (packet.add(raw), len(raw))
    trajectories = {name: pins[f"{role}_trajectory"] for role, name in _CASES.items()}
    actual_packets = request_packet.copy()
    if variant == "wrong-packet":
        actual_packets["baseline"], actual_packets[_CONTROLS["water"]] = (
            actual_packets[_CONTROLS["water"]], actual_packets["baseline"],
        )
    if variant == "wrong-trajectory":
        trajectories[_CONTROLS["water"]] = trajectories["baseline"]
    cases, attempts, observed = [], [], {}
    for name, (pin, size) in actual_packets.items():
        cases.append({"id": name, "role": "producer", "input": pin, "implementation": implementation,
                      "sessions": 1, "warm_repetitions": 0})
        attempts.append({"case": name, "role": "producer", "session": 0, "iteration": 0, "phase": "cold",
                         "status": "COMPLETED", "result_digest": trajectories[name]})
        observed[name] = {"input_sha256": pin, "input_bytes": size, "trajectory_sha256": trajectories[name]}
    workload = packet.add({"format": "scicert-host-job-performance-protocol/1",
                           "task": "L-WATER-CARBON-FEEDBACK", "cases": cases})
    report = packet.add({"format": "scicert-host-job-performance-report/1", "protocol_digest": workload,
                         "attempts": attempts})
    producer = {"source": packet.add(b"synthetic feedback implementation"),
                "environment": packet.add(b"synthetic installed environment")}
    plan = packet.add({"format": "scicert-water-carbon-feedback-execution-protocol/1", "observer": "run-observer",
                       "host_id": "host-1", "producer": producer, "feedback_protocol": pins["protocol"],
                       "workload_protocol": workload})
    root = {"execution_protocol": plan, "workload_protocol": workload, "workload_report": report,
            "workload_inputs": {name: pin for name, (pin, _) in actual_packets.items()},
            "producer_source": producer["source"], "producer_environment": producer["environment"]}
    statement = {"format": "scicert-water-carbon-feedback-execution-attestation/1",
                 "execution_protocol_sha256": plan, "feedback_protocol_sha256": pins["protocol"],
                 "workload_protocol_sha256": workload, "workload_report_sha256": report, "host_id": "host-1",
                 "implementation_sha256": implementation, "runs": observed}
    return root, statement, trajectories


def _add_field_pairs(packet, originals, pins):
    methods = {"measurement_series_sha256": packet.add(b"synthetic measure series"),
               "measurement_procedure_sha256": packet.add(b"synthetic instrument procedure")}
    basis = {name: packet.add(f"synthetic {name} calibration".encode()) for name in ("drift", "sensor")}
    scoped, observed, approved, released, adoptions = {}, {}, {}, set(), {}
    for role, name in _CONTROLS.items():
        selector_role, measure_role = f"{role}_selection", f"{role}_measurement"
        selection, measurement = decode(originals[selector_role]), decode(originals[measure_role])
        worksheet = packet.add(f"synthetic {role} worksheet".encode())
        common = {**methods, "feedback_protocol_sha256": pins["protocol"]}
        selection.update(common, shared_calibration_basis=basis)
        measurement.update(common, source_original_sha256=worksheet)
        originals[selector_role], originals[measure_role] = canonical(selection), canonical(measurement)
        selection_pin = pins[selector_role] = packet.add(originals[selector_role])
        measurement_pin = pins[measure_role] = packet.add(originals[measure_role])
        original_ids = {"selection_sha256": selection_pin, "measurement_sha256": measurement_pin}
        origin = packet.add({"format": "scicert-water-carbon-feedback-measurement-origin/1", **original_ids})
        signature = packet.add(f"synthetic {role} origin signature".encode())
        envelope = packet.add({"subject": measurement_pin, "purpose": "origin", "signer_id": selection["field_observer"],
                               "payload": {"sha256": origin}, "signature": {"sha256": signature}})
        adoption = packet.add(f"synthetic {role} method adoption".encode())
        adoptions[selection_pin] = adoption
        field_roots = {**original_ids, "source_original_sha256": worksheet, "field_attestation_sha256": envelope,
                       "field_origin_payload_sha256": origin, "field_origin_signature_sha256": signature}
        reconstruction = {**original_ids, **methods, "worksheet_sha256": worksheet, "shared_calibration_basis": basis,
                          "adoption_attestation_sha256": adoption}
        scoped[name] = {**field_roots, **reconstruction}
        observed[name] = {**field_roots, "worksheet_reconstruction": {**reconstruction,
                                                                     "calibrated_measurement_reconstructed": True}}
        approved[role] = {**methods, "source_original_sha256": worksheet, "shared_calibration_basis": basis,
                          "field_observer": selection["field_observer"]}
        released.update((worksheet, measurement_pin))
    return scoped, observed, approved, released, adoptions


def _publication_fixture(root, variant):
    packet = Packet(root)
    manifest = packet.publication
    selection = decode(packet.originals[manifest["selection_sha256"]])
    approval = decode(packet.originals[manifest["approval_sha256"]])
    receipt = decode(packet.originals[manifest["published_receipt_sha256"]])
    proof_request = decode(packet.originals[manifest["scope"]["proof_request_sha256"]])
    kept_outer = set(selection["originals"]) - {manifest["approval_sha256"], selection["proof_request_sha256"],
                                                 approval["transfer_request_sha256"]}
    for pin in packet.originals.keys() - (kept_outer | {packet.donor}):
        del packet.originals[pin]
        (packet.objects / pin[7:]).unlink()

    originals, claim = _proof_fixture()
    pins = {role: packet.add(raw) for role, raw in originals.items()
            if role not in ("protocol", "water_selection", "water_measurement", "carbon_selection", "carbon_measurement")}
    configuration, registration, output = (pins[key] for key in ("configuration", "stock_registration", "stock_output"))
    transfer = packet.add({"format": "synthetic transfer", "receiver_input": registration})
    design = decode(originals["protocol"])
    design["transfer_request_sha256"] = transfer
    originals["protocol"] = canonical(design)
    pins["protocol"] = packet.add(originals["protocol"])
    proof_request["registered_model"]["adopted_model_sha256"] = pins["model"]
    proof_pin = packet.add(proof_request)
    feedback, execution, trajectories = _add_workload(packet, originals, pins, variant)
    fields, observed, field_approvals, released, adoptions = _add_field_pairs(packet, originals, pins)
    if variant == "wrong-field":
        water, carbon = _CONTROLS.values()
        fields[water], fields[carbon] = fields[carbon], fields[water]
        observed[water], observed[carbon] = observed[carbon], observed[water]
    if variant == "unreleased":
        released.remove(pins["water_measurement"])
    stock_workload, stock_report = (packet.add(f"synthetic stock {label}".encode())
                                    for label in ("protocol", "report"))
    receiver_protocol = packet.add({
        "format": "scicert-water-carbon-receiver-run-protocol/5", "transfer_request": transfer,
        "receiver_input": registration, "receiver": {"configuration": configuration},
        "workload_protocol": stock_workload, "feedback_protocol": pins["protocol"],
        "feedback_execution_protocol": feedback["execution_protocol"],
        "feedback_observations": {name: row["selection_sha256"] for name, row in fields.items()},
    })
    execution["receiver_protocol_sha256"] = receiver_protocol
    feedback["attestation_payload"] = packet.add(execution)
    feedback["attestation_signature"] = packet.add(b"synthetic execution signature")
    feedback["execution_attestation"] = packet.add({
        "subject": feedback["execution_protocol"], "purpose": "review", "signer_id": "run-observer",
        "payload": {"sha256": feedback["attestation_payload"]}, "signature": {"sha256": feedback["attestation_signature"]},
    })
    witness_roles = {"receiver_input_sha256": registration, "configuration_sha256": configuration, "output_sha256": output,
                     "workload_protocol_sha256": stock_workload, "workload_report_sha256": stock_report}
    candidate = pins["stock_candidate"] if variant != "wrong-stock" else pins["model"]
    witness = packet.add({
        "format": "scicert-water-carbon-receiver-read-witness/1", "protocol_sha256": receiver_protocol,
        "transfer_request_sha256": transfer, **witness_roles,
        "input_read": {"candidate_sha256": candidate, "bytes": len(packet.originals[candidate])},
        "feedback_trajectories": trajectories,
    })
    observer = packet.add(b"synthetic receiver read attestation")
    receiver = {**witness_roles, "read_witness_sha256": witness, "observer_attestation_sha256": observer}
    receiver_run = packet.add({
        "format": "scicert-water-carbon-receiver-run/1", "protocol_sha256": receiver_protocol,
        "output": output, "read_witness": witness, "observer_attestation": observer, "workload_report": stock_report,
        "feedback_execution_attestation": feedback["execution_attestation"],
        "feedback_observation_attestations": {name: row["field_attestation_sha256"] for name, row in fields.items()},
    })
    lineage = {"transfer_request_sha256": transfer, "receiver_protocol_sha256": receiver_protocol,
               "receiver_run_sha256": receiver_run}
    approved_originals = (packet.originals.keys() - kept_outer - {proof_pin})
    approval.update(lineage, originals=packet.references(approved_originals), released_field_sha256s=sorted(released),
                    field_worksheet_adoptions=adoptions)
    approval_pin = packet.add(approval)
    receipt.update(lineage, approval_sha256=approval_pin, released_field_sha256s=sorted(released), receiver=receiver,
                   feedback={"execution_originals": feedback},
                   field_observations={"paired_controls": {"by_control": observed}})
    receipt.pop("result_sha256")
    receipt_digest = raw_digest(canonical(receipt))
    receipt_pin = packet.add({**receipt, "result_sha256": receipt_digest})
    old_transfer = packet.publication["scope"]["input_roots"]["w52"]["transfer_request_sha256"]
    selection["w52"]["original_sha256s"].remove(old_transfer)
    selection["w52"]["original_sha256s"].append(transfer)
    selection.update(approval_sha256=approval_pin, proof_request_sha256=proof_pin, receipt_sha256=receipt_digest,
                     originals=packet.references(kept_outer | {proof_pin, transfer, approval_pin}))
    selection_pin = packet.add(selection)
    roots = manifest["scope"]["input_roots"]
    roots["w52"]["transfer_request_sha256"] = transfer
    roots.update(receiver={**receiver, **{key: lineage[key] for key in ("receiver_protocol_sha256", "receiver_run_sha256")}},
                 feedback=feedback, field_observations={"paired_controls": fields})
    manifest["scope"].update(approval_sha256=approval_pin, proof_request_sha256=proof_pin)
    manifest.update(approval_sha256=approval_pin, receipt_sha256=receipt_digest, published_receipt_sha256=receipt_pin,
                    selection_sha256=selection_pin, files={pin: packet.inventory(pin) for pin in packet.originals})
    packet.request["inputs"]["proof_request"] = proof_pin
    packet.write_publication()
    expected = canonical({"transfer_request_sha256": transfer, "originals": pins, "field_approvals": field_approvals})
    return packet, SelectedFiles(expected, tuple(originals[role] for role in ROLES), claim)


def _stage_feedback_statement(packet, expected, **changes):
    role = "controlled_feedback"
    roots = packet.request["inputs"]
    statement = canonical({
        "format": "geolean-water-carbon-controlled-feedback-statement/1", "role": role,
        "declaration": CONTROLLED_FEEDBACK_DECLARATION, "publication_sha256": roots["publication"],
        "proof_request_sha256": roots["proof_request"], "link_graph_sha256": roots["link_graph"],
        "published_approval_sha256": packet.publication["approval_sha256"],
        "replay_approval_sha256": raw_digest(expected.approval),
        "model_sha256": raw_digest(expected.originals[ROLES.index("model")]),
        "candidate": packet.request["candidate"], "claim": decode(expected.claim), **changes,
    })
    pin = raw_digest(statement)
    (packet.root / CONTROLLED_FEEDBACK_FILENAME).write_bytes(statement)
    packet.request["claims"][role] = {"declaration": CONTROLLED_FEEDBACK_DECLARATION, "statement_sha256": pin}
    packet.request["statements"][role] = {"file": CONTROLLED_FEEDBACK_FILENAME, "sha256": pin}
    packet.write_request()
    return statement


class WaterCarbonSignedFeedbackTest(unittest.TestCase):
    def fixture(self, variant=None):
        return _publication_fixture(Path(self.enterContext(TemporaryDirectory())), variant)

    def refused(self, variant, code):
        packet, _ = self.fixture(variant)
        budget = Budget()
        with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
            with self.assertRaisesRegex(VerificationError, code):
                select_feedback_replay_files(inputs, budget=budget)

    def test_measured_publication_projects_the_closed_proof_files(self):
        packet, expected = self.fixture()
        budget = Budget()
        with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
            selected = select_feedback_replay_files(inputs, budget=budget)
        self.assertEqual(selected.approval, expected.approval)
        self.assertEqual(selected.originals, expected.originals)
        generated = _render(SelectedFiles(selected.approval, selected.originals, expected.claim), budget)
        self.assertIn("def acceptedClaims", generated)

    def test_another_rostered_packet_cannot_supply_the_baseline(self):
        self.refused("wrong-packet", "WATER_CARBON_SIGNED_FEEDBACK_WORKLOAD")

    def test_another_rostered_trajectory_cannot_supply_the_water_run(self):
        self.refused("wrong-trajectory", "WATER_CARBON_SIGNED_FEEDBACK_WORKLOAD")

    def test_field_control_roles_cannot_be_swapped(self):
        self.refused("wrong-field", "WATER_CARBON_SIGNED_FEEDBACK_FIELD")

    def test_stock_candidate_must_match_the_registration(self):
        self.refused("wrong-stock", "WATER_CARBON_SIGNED_FEEDBACK_RECEIVER")

    def test_an_inventoried_measurement_still_requires_release(self):
        self.refused("unreleased", "WATER_CARBON_SIGNED_FEEDBACK_FIELD_RELEASE")

    def projected_args(self, packet):
        return SimpleNamespace(
            signed_request=packet.request_path, destination=packet.root / "output",
            bundle=packet.root / "bundle", environment_sha256=packet.request["proof_environment_sha256"], seconds=60,
        )

    def test_installed_projection_stages_no_claim_and_publishes_the_exact_output(self):
        packet, expected = self.fixture()
        selected_statement = _stage_feedback_statement(packet, expected)
        args = self.projected_args(packet)

        def compile_projection(installation, modules, methods, declarations, source, proof_source, budget, **options):
            self.assertFalse((proof_source.parent / "claim.json").exists())
            self.assertNotIn('include_str "claim.json"', source)
            self.assertIn("ProjectedClaim.accepted", source)
            self.assertIn("WaterCarbonFeedbackInput.checkedProjectedClaim", declarations)
            self.assertIn(CONTROLLED_FEEDBACK_DECLARATION, declarations)
            self.assertIn("ControlledFeedbackStatement.ofProjection", source)
            self.assertFalse((proof_source.parent / CONTROLLED_FEEDBACK_FILENAME).exists())
            return {"input_diagnostics": "GEOLEAN_WATER_CARBON_PROJECTED_CLAIM=" + expected.claim.decode("ascii") +
                                         "\nGEOLEAN_WATER_CARBON_CONTROLLED_FEEDBACK_STATEMENT=" +
                                         selected_statement.decode("ascii") +
                                         "\nGEOLEAN_WATER_CARBON_STATUS=REJECTED\n"}

        with patch("tools.replay_water_carbon_feedback.LeanInstallation") as installation, patch(
            "geolean.core.water_carbon_feedback_native.check_owned_source", side_effect=compile_projection,
        ):
            installation.return_value.compiler_digest = packet.request["compiler_sha256"]
            installation.return_value.compiler_measurements = []
            receipt = replay_candidate(args)
        self.assertEqual((args.destination / "claim.json").read_bytes(), expected.claim)
        self.assertEqual((args.destination / CONTROLLED_FEEDBACK_FILENAME).read_bytes(), selected_statement)
        self.assertEqual(receipt["claim_sha256"], raw_digest(expected.claim))
        self.assertEqual(receipt["conditional_status"], "REJECTED")
        self.assertEqual(receipt["controlled_feedback_statement"]["statement_sha256"], raw_digest(selected_statement))
        self.assertEqual(receipt["signed_feedback_input"]["request_sha256"], raw_digest(packet.request_path.read_bytes()))

    def test_ambiguous_or_inconsistent_projected_output_is_unpublished(self):
        packet, expected = self.fixture()
        _stage_feedback_statement(packet, expected)
        args = self.projected_args(packet)
        claim = "GEOLEAN_WATER_CARBON_PROJECTED_CLAIM=" + expected.claim.decode("ascii") + "\n"
        controls = (claim + claim + "GEOLEAN_WATER_CARBON_STATUS=REJECTED\n",
                    claim + "GEOLEAN_WATER_CARBON_STATUS=OPEN\n")
        for diagnostics in controls:
            with self.subTest(diagnostics=diagnostics), patch(
                "tools.replay_water_carbon_feedback.LeanInstallation",
            ) as installation, patch("geolean.core.water_carbon_feedback_native.check_owned_source",
                                     return_value={"input_diagnostics": diagnostics}):
                installation.return_value.compiler_digest = packet.request["compiler_sha256"]
                with self.assertRaisesRegex(VerificationError, "WATER_CARBON_PROJECTED_REPORT"):
                    replay_candidate(args)
                self.assertFalse(args.destination.exists())

    def test_signed_environment_mismatch_refuses_before_compiler_setup(self):
        packet, _ = self.fixture()
        args = self.projected_args(packet)
        args.environment_sha256 = tagged("different local environment")
        with patch("tools.replay_water_carbon_feedback.LeanInstallation") as installation:
            with self.assertRaisesRegex(VerificationError, "WATER_CARBON_SIGNED_ENVIRONMENT"):
                replay_candidate(args)
        installation.assert_not_called()
        self.assertFalse(args.destination.exists())

    def test_signed_compiler_mismatch_refuses_before_kernel_replay(self):
        packet, expected = self.fixture()
        _stage_feedback_statement(packet, expected)
        args = self.projected_args(packet)
        with patch("tools.replay_water_carbon_feedback.LeanInstallation") as installation, patch(
            "geolean.core.water_carbon_feedback_native.check_owned_source",
        ) as compile_projection:
            installation.return_value.compiler_digest = tagged("different local compiler")
            with self.assertRaisesRegex(VerificationError, "WATER_CARBON_SIGNED_COMPILER"):
                replay_candidate(args)
        compile_projection.assert_not_called()
        self.assertFalse(args.destination.exists())

    def test_foreign_re_pinned_statement_context_refuses_before_compiler_setup(self):
        packet, expected = self.fixture()
        args = self.projected_args(packet)
        for field in ("publication_sha256", "published_approval_sha256", "replay_approval_sha256", "model_sha256"):
            with self.subTest(field=field), patch("tools.replay_water_carbon_feedback.LeanInstallation") as installation:
                _stage_feedback_statement(packet, expected, **{field: tagged("foreign " + field)})
                with self.assertRaisesRegex(VerificationError, "WATER_CARBON_SIGNED_FEEDBACK_STATEMENT"):
                    replay_candidate(args)
                installation.assert_not_called()
                self.assertFalse(args.destination.exists())

    def test_foreign_requested_declaration_refuses_before_compiler_setup(self):
        packet, expected = self.fixture()
        _stage_feedback_statement(packet, expected)
        packet.request["claims"]["controlled_feedback"]["declaration"] = "Fixture.substituted"
        packet.write_request()
        args = self.projected_args(packet)
        with patch("tools.replay_water_carbon_feedback.LeanInstallation") as installation:
            with self.assertRaisesRegex(VerificationError, "WATER_CARBON_SIGNED_FEEDBACK_STATEMENT"):
                replay_candidate(args)
        installation.assert_not_called()
        self.assertFalse(args.destination.exists())

    def test_different_compiled_statement_is_unpublished(self):
        packet, expected = self.fixture()
        staged = _stage_feedback_statement(packet, expected)
        args = self.projected_args(packet)
        changed = {**decode(staged), "publication_sha256": tagged("different emitted publication")}
        diagnostics = ("GEOLEAN_WATER_CARBON_PROJECTED_CLAIM=" + expected.claim.decode("ascii") +
                       "\nGEOLEAN_WATER_CARBON_CONTROLLED_FEEDBACK_STATEMENT=" + canonical(changed).decode("ascii") +
                       "\nGEOLEAN_WATER_CARBON_STATUS=REJECTED\n")
        with patch("tools.replay_water_carbon_feedback.LeanInstallation") as installation, patch(
            "geolean.core.water_carbon_feedback_native.check_owned_source", return_value={"input_diagnostics": diagnostics},
        ):
            installation.return_value.compiler_digest = packet.request["compiler_sha256"]
            with self.assertRaisesRegex(VerificationError, "WATER_CARBON_SIGNED_FEEDBACK_STATEMENT"):
                replay_candidate(args)
        self.assertFalse(args.destination.exists())
