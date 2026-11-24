"""Synthetic version-2 Water–Carbon request and publication controls."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.water_carbon_signed_inputs import (
    CLAIM_ROLES, MANIFEST, PUBLICATION_FORMAT, REQUEST_FORMAT, TASK, open_signed_replay_inputs,
)


def tagged(label):
    return raw_digest(label.encode("ascii"))


class Packet:
    def __init__(self, root, *, wrong_model=False, wrong_endpoint=False, wrong_receipt_graph=False):
        self.root, self.originals = root, {}
        self.archive = root / "publication"
        self.objects = self.archive / "objects"
        self.objects.mkdir(parents=True)
        self.request_path = root / "request.json"
        candidate = {f"{role}_digest": tagged(role) for role in ("source", "build", "registry")}
        graph = tagged("carbon-graph")
        endpoint_graphs = {"FLOODING": tagged("flooding-graph"), "CARBON": graph}
        regimes = {
            "FLOODING": "wet_dry_shocks_structures_and_sediment",
            "CARBON": "river_wetland_and_lateral_fluxes",
        }
        endpoints, selectors, companion_selectors = {}, {}, {}
        outer = set()
        for case, regime in regimes.items():
            selectors[case] = {f"{role}_sha256": self.add(f"{case} {role}".encode())
                               for role in ("charter", "native_result")}
            outer.update(selectors[case].values())
            companion = case.lower() + "_r03"
            fields = ("selection", "regime_root", "native_lineage", "publication", "handoff",
                      "binding", "published_native_result", "intake_result", "binding_context")
            if case == "CARBON":
                fields += ("approval_lineage",)
            pins = {f"{role}_sha256": tagged(f"{case}-{role}") for role in fields}
            endpoints[case] = {**selectors[case], "native_graph_sha256": endpoint_graphs[case],
                               "regime_cell": regime, companion: pins}
            companion_selectors[companion + "_selection"] = {
                "path": case.lower() + ".json", "sha256": pins["selection_sha256"],
            }
        contract = self.add(b"synthetic formal contract bytes")
        model = self.add(b"synthetic selected model bytes")
        protocol = self.add({"model_sha256": model})
        execution = self.add({"feedback_protocol": protocol})
        donor = self.add(b"synthetic donor role")
        receiver = self.add(b"synthetic receiver role")
        field = self.add(b"synthetic released field role")
        finite_roles = ("inventory_sha256", "w52_source_sha256", "w52_request_sha256",
                        "w52_candidate_sha256", "w52_suite_sha256", "transfer_request_sha256")
        finite = {role: self.add(f"synthetic {role}".encode()) for role in finite_roles}
        receiver_protocol = self.add(b"synthetic receiver protocol")
        receiver_run = self.add(b"synthetic receiver run")
        lineage = {
            **finite,
            "receiver_protocol_sha256": receiver_protocol, "receiver_run_sha256": receiver_run,
            "graph_sha256": graph, "trust_snapshot_sha256": tagged("trust"),
            **{role: tagged(role) for role in ("w52_link_result_sha256", "checker_build",
                                             "proof_environment_sha256", "decision_projection_sha256")},
        }
        self.donor = donor
        adopted = self.add(b"other selected model bytes") if wrong_model else model
        adopted_endpoints = endpoint_graphs.copy()
        if wrong_endpoint:
            adopted_endpoints["FLOODING"] = tagged("other adopted flooding root")
        self.proof_request = self.add({
            "format": "scicert-formal-proof-request/1", "task_id": "PROOF-REQUEST-L-WATER-CARBON",
            "phase": "prepare", "status": "PREPARED_SOURCE_SCOPE", "interface": "L-WATER-CARBON",
            "contract": {"path": "contracts/formal-task-handoffs.json", "sha256": contract,
                         "bytes": len(self.originals[contract])},
            "registered_model": {"mode": "synthetic polynomial model", "adopted_model_sha256": adopted,
                                 "endpoint_root_digests": {f"PILOT-{case}-R03-NATIVE": pin
                                                           for case, pin in adopted_endpoints.items()}},
        })
        approved = self.add({
            "format": "scicert-w52-water-carbon-host-approval/1", "candidate": candidate,
            "originals": self.references({model, protocol, execution, donor, receiver, field, adopted,
                                          receiver_protocol, receiver_run}),
            "released_field_sha256s": [field], **lineage,
        })
        outer.update((self.proof_request, contract, approved, *finite.values()))
        common = {"candidate": candidate, "approval_sha256": approved,
                  "trust_snapshot_sha256": tagged("trust"), "conditional_link_status": "REJECTED"}
        receipt = {
            **common, **lineage, "format": "scicert-w52-water-carbon-host-replay/1",
            "status": "SCOPED_NATIVE_RECEIVER_REPLAY",
            "link_id": "L-WATER-CARBON", "graph_sha256": tagged("other graph") if wrong_receipt_graph else graph,
            "released_field_sha256s": [field],
        }
        receipt_digest = raw_digest(canonical(receipt))
        published_receipt = self.add({**receipt, "result_sha256": receipt_digest})
        revision = "b" * 40
        selection = self.add({
            "format": "scicert-water-carbon-input-publication-selection/3", "source_revision": revision,
            "candidate": candidate, "receipt_sha256": receipt_digest, "approval_sha256": approved,
            "proof_request_sha256": self.proof_request, "formal_contract_sha256": contract,
            "pilot_contract_sha256": finite["inventory_sha256"],
            "originals": self.references(outer),
            "w52": {"source_sha256": finite["w52_source_sha256"], "request_sha256": finite["w52_request_sha256"],
                    "inventory_sha256": finite["inventory_sha256"], "original_sha256s": sorted(finite.values())},
            "endpoints": selectors, **companion_selectors,
        })
        self.publication = {
            **common, "format": PUBLICATION_FORMAT, "task_id": "L-WATER-CARBON-INPUTS",
            "status": "ORIGINALS_PUBLISHED_AWAITING_GEOLEAN", "source_revision": revision,
            "selection_sha256": selection, "receipt_sha256": receipt_digest,
            "published_receipt_sha256": published_receipt, "endpoints": endpoints,
            "scope": {
                "format": "scicert-water-carbon-publication-scope/1", "link_id": "L-WATER-CARBON",
                "regimes": regimes, "candidate": candidate, "approval_sha256": approved,
                "conditional_link_status": "REJECTED", "proof_request_sha256": self.proof_request,
                "contract_sha256": contract, "derived_roots": {"graph_sha256": graph},
                "input_roots": {"w52": finite, "donor_export": {"source": donor},
                                "receiver": {"configuration": receiver, "receiver_protocol_sha256": receiver_protocol,
                                             "receiver_run_sha256": receiver_run},
                                "feedback": {"execution_protocol": execution},
                                "field_observations": {"closing_stock": {"measurement_sha256": field}}},
            },
            "files": {pin: self.inventory(pin) for pin in self.originals},
            "geolean_handoff_bound": False, "independent_cross_pilot_requirement_met": False,
            "field_qualification_established": False,
        }
        self.request = {
            "format": REQUEST_FORMAT, "task_id": TASK, "geolean_revision": "a" * 40, "candidate": candidate.copy(),
            "inputs": {"proof_request": self.proof_request, "link_graph": graph,
                       "endpoints": endpoints, "conditional_link_status": "REJECTED"},
            "proof_environment_sha256": tagged("environment"), "compiler_sha256": tagged("compiler"),
            "import_inventory_sha256": tagged("imports"), "publication": f"publication/{MANIFEST}",
            "remaining_premises": {role: ["synthetic exercise"] for role in CLAIM_ROLES},
            "claims": {}, "statements": {},
        }
        for number, role in enumerate(CLAIM_ROLES):
            name = f"claim-{role}"
            raw = f"{number} = {number}\n".encode()
            (root / name).write_bytes(raw)
            pin = raw_digest(raw)
            self.request["claims"][role] = {"declaration": f"Fixture.{role}", "statement_sha256": pin}
            self.request["statements"][role] = {"file": name, "sha256": pin}
        self.write_publication()

    def add(self, value):
        raw = value if isinstance(value, bytes) else canonical(value)
        pin = raw_digest(raw)
        self.originals[pin] = raw
        (self.objects / pin[7:]).write_bytes(raw)
        return pin

    def inventory(self, pin):
        return {"path": f"objects/{pin[7:]}", "sha256": pin, "bytes": len(self.originals[pin])}

    @staticmethod
    def references(pins):
        return {pin: {"path": f"host/{pin[7:]}", "sha256": pin} for pin in pins}

    def write_request(self):
        self.request_path.write_bytes(canonical(self.request))

    def write_publication(self):
        raw = canonical(self.publication)
        (self.archive / MANIFEST).write_bytes(raw)
        self.request["inputs"]["publication"] = raw_digest(raw)
        self.write_request()


class WaterCarbonSignedInputsTest(unittest.TestCase):
    def packet(self, **options):
        directory = self.enterContext(TemporaryDirectory())
        return Packet(Path(directory), **options)

    def refused(self, packet, code):
        with self.assertRaisesRegex(VerificationError, code):
            with open_signed_replay_inputs(packet.request_path, budget=Budget()):
                self.fail("invalid input reached the replay stage")

    def test_binds_exact_candidate_and_reopens_all_selected_bytes(self):
        packet = self.packet()
        with open_signed_replay_inputs(packet.request_path, budget=Budget()) as inputs:
            self.assertEqual(inputs.request_sha256, raw_digest(packet.request_path.read_bytes()))
            self.assertEqual(inputs.publication, packet.publication)
            self.assertEqual(inputs.proof_request["task_id"], "PROOF-REQUEST-L-WATER-CARBON")
            self.assertEqual({pin: inputs.read_original(pin) for pin in packet.originals}, packet.originals)
            for role in CLAIM_ROLES:
                self.assertEqual(inputs.read_statement(role), (packet.root / f"claim-{role}").read_bytes())

    def test_candidate_substitution(self):
        packet = self.packet()
        packet.request["candidate"]["build_digest"] = tagged("other build")
        packet.write_request()
        self.refused(packet, "WATER_CARBON_SIGNED_PUBLICATION")

    def test_changed_endpoint_does_not_match_signed_context(self):
        packet = self.packet()
        packet.request["inputs"]["endpoints"]["FLOODING"]["native_graph_sha256"] = tagged("other graph")
        packet.write_request()
        self.refused(packet, "WATER_CARBON_SIGNED_PUBLICATION")

    def test_retained_receipt_graph_must_match(self):
        self.refused(self.packet(wrong_receipt_graph=True), "WATER_CARBON_SIGNED_SCOPE")

    def test_registered_w52_role_cannot_select_another_inventoried_original(self):
        packet = self.packet()
        finite = packet.publication["scope"]["input_roots"]["w52"]
        finite["w52_source_sha256"], finite["w52_request_sha256"] = (
            finite["w52_request_sha256"], finite["w52_source_sha256"],
        )
        packet.write_publication()
        self.refused(packet, "WATER_CARBON_SIGNED_SCOPE")

    def test_reconstructed_w52_suite_must_match_approval(self):
        packet = self.packet()
        finite = packet.publication["scope"]["input_roots"]["w52"]
        finite["w52_candidate_sha256"], finite["w52_suite_sha256"] = (
            finite["w52_suite_sha256"], finite["w52_candidate_sha256"],
        )
        packet.write_publication()
        self.refused(packet, "WATER_CARBON_SIGNED_SCOPE")

    def test_receiver_protocol_cannot_be_another_approved_original(self):
        packet = self.packet()
        receiver = packet.publication["scope"]["input_roots"]["receiver"]
        receiver["receiver_protocol_sha256"] = packet.donor
        packet.write_publication()
        self.refused(packet, "WATER_CARBON_SIGNED_SCOPE")

    def test_adopted_model_must_match_original_protocol(self):
        self.refused(self.packet(wrong_model=True), "WATER_CARBON_SIGNED_SCOPE")

    def test_adopted_endpoint_must_match_native_graph(self):
        self.refused(self.packet(wrong_endpoint=True), "WATER_CARBON_SIGNED_SCOPE")

    def test_uninventoried_file(self):
        packet = self.packet()
        packet.add(b"unlisted")
        self.refused(packet, "WATER_CARBON_SIGNED_CONTENTS")

    def test_manifest_cannot_add_original_outside_selected_roles(self):
        packet = self.packet()
        pin = packet.add(b"declared without a selected role")
        packet.publication["files"][pin] = packet.inventory(pin)
        packet.write_publication()
        self.refused(packet, "WATER_CARBON_SIGNED_SCOPE")

    def test_content_addressed_files_refuse_substitution(self):
        packet = self.packet()
        raw = packet.originals[packet.donor]
        (packet.objects / packet.donor[7:]).write_bytes(b"!" + raw[1:])
        self.refused(packet, "WATER_CARBON_SIGNED_DIGEST")

    def test_content_addressed_files_refuse_symlinks(self):
        packet = self.packet()
        original = packet.objects / packet.donor[7:]
        copy = packet.root / "copy"
        original.rename(copy)
        original.symlink_to(copy)
        self.refused(packet, "WATER_CARBON_SIGNED_FILE")

    def test_statement_path_and_original_pin_are_both_bound(self):
        packet = self.packet()
        role = CLAIM_ROLES[0]
        packet.request["statements"][role]["file"] = "../other"
        packet.write_request()
        self.refused(packet, "WATER_CARBON_SIGNED_REQUEST")
        packet.request["statements"][role]["file"] = f"claim-{role}"
        packet.write_request()
        (packet.root / f"claim-{role}").write_bytes(b"not the selected statement")
        self.refused(packet, "WATER_CARBON_SIGNED_DIGEST")

    def test_reread_uses_measured_roster_when_returned_metadata_changes(self):
        packet = self.packet()
        with open_signed_replay_inputs(packet.request_path, budget=Budget()) as inputs:
            pin = packet.add(b"later unselected bytes")
            inputs.publication["files"][pin] = packet.inventory(pin)
            with self.assertRaisesRegex(VerificationError, "WATER_CARBON_SIGNED_UNSELECTED_ORIGINAL"):
                inputs.read_original(pin)
            (packet.objects / packet.donor[7:]).write_bytes(b"!" + packet.originals[packet.donor][1:])
            with self.assertRaisesRegex(VerificationError, "WATER_CARBON_SIGNED_DIGEST"):
                inputs.read_original(packet.donor)
