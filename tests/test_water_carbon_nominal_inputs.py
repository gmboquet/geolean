"""Signed nominal checkpoint controls using independently computed prism volumes."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.water_carbon_nominal_inputs import select_nominal_replay_inputs
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from test_water_carbon_shared_support import _publication
from test_water_carbon_signed_inputs import tagged


def _fixture(folder, variant="exact", **support_options):
    weights = {"down": "1/3", "up": "2/3"}
    prefix = {"down": "1/2" if variant == "wrong-functional" else "1/3", "up": "0/1"}
    functions = {}
    for name, coefficients in (("first", prefix), ("last", weights)):
        functions[f"water-{name}"] = {"coefficients": coefficients, "coefficient_unit": [0, 0, 1, 0, 0, 0, 0],
                                      "maximum_absolute_error": "0/1"}
        functions[f"carbon-{name}"] = {"coefficients": coefficients, "coefficient_unit": [-3, 1, 1, 0, 0, 0, 0],
                                       "maximum_absolute_error": "0/1"}
    functions["lateral-carbon-mass"] = functions["carbon-last"].copy()
    rates = {"down": "-9/1" if variant in ("adverse", "changed-rate") else "-6/1", "up": "-6/1"}
    packet, _, roles = _publication(folder, shape="changing-roster", candidate_values=rates,
                                    linear_coefficients=weights, weighted_functionals=functions, **support_options)
    manifest = packet.publication
    publication_scope = manifest["scope"]
    roots = publication_scope["input_roots"]
    registration = roles["receiverDeclaration"]
    receiver_input = decode(packet.originals[registration])
    candidate, transfer = receiver_input["candidate"], roles["transferRequest"]
    end_times = ("1/2" if variant == "split-checkpoint" else "1/3", "1/1")
    stage_names = ("first", "last")
    gross = {"exchange": {"magnitude_kg_c": "0/1", "shared_error_amplitudes_kg_c": {}}}
    configuration = packet.add({
        "format": "scicert-water-carbon-stock-configuration/3", "compartment": "receiving basin",
        "receiver_input_sha256": registration, "time_datum": receiver_input["time_datum"],
        "window": receiver_input["window"], "receiving_cells": ["down", "up"],
        "initial_stock_kg_c": "10/1",
        "dissolved_carbon_concentrations_kg_c_m3": {"down": "1/1", "up": "1/1"},
        "gross_nonlateral_fluxes": {"exchange": {**gross["exchange"], "counterparty": "bed", "direction": "in"}},
        "balance_schedule": [{"end_time_seconds": time, "water_functional": f"water-{stage}",
                              "carbon_functional": f"carbon-{stage}", "gross_nonlateral_fluxes": gross}
                             for time, stage in zip(end_times, stage_names, strict=True)],
    })

    # The donor discharge is -6 m³/s over 1 s with swept measure 1/2 m² s,
    # giving -12 m/s. The first receiving prism owns 1/6 m² s, the second
    # 1/3 m² s. Their nominal amounts are -2 and -4 m³, respectively.
    first, terminal = (-3, -7) if variant == "adverse" else (-2, -6)
    output = packet.add({
        "format": "scicert-water-carbon-stock-output/3", "configuration_sha256": configuration,
        "receiver_input_sha256": registration, "candidate_sha256": candidate,
        "lateral_water_volume_m3": f"{terminal}/1", "lateral_carbon_mass_kg_c": f"{terminal}/1",
        "stock_change_kg_c": f"{terminal}/1", "ending_stock_kg_c": f"{10 + terminal}/1",
        "gross_nonlateral_fluxes_kg_c": {"exchange": "0/1"},
        "balance_schedule": [{"end_time_seconds": time, "cumulative_water_volume_m3": f"{amount}/1",
                              "cumulative_lateral_carbon_kg_c": f"{amount}/1", "cumulative_nonlateral_net_kg_c": "0/1",
                              "ending_stock_kg_c": f"{10 + amount}/1"}
                             for time, amount in zip(end_times, (first, terminal), strict=True)],
    })
    workload, report, attestation = (packet.add(f"receiver-{role}".encode())
                                     for role in ("workload", "report", "attestation"))
    protocol = packet.add({
        "format": "scicert-water-carbon-receiver-run-protocol/5", "transfer_request": transfer,
        "receiver_input": registration, "workload_protocol": workload, "receiver": {"configuration": configuration},
    })
    receiver = {"receiver_input_sha256": registration, "configuration_sha256": configuration, "output_sha256": output,
                "workload_protocol_sha256": workload, "workload_report_sha256": report}
    read_witness = packet.add({"format": "scicert-water-carbon-receiver-read-witness/1",
                              "protocol_sha256": protocol, "transfer_request_sha256": transfer, **receiver,
                              "input_read": {"candidate_sha256": candidate, "bytes": len(packet.originals[candidate])}})
    run = packet.add({
        "format": "scicert-water-carbon-receiver-run/1", "protocol_sha256": protocol, "output": output,
        "read_witness": read_witness, "observer_attestation": attestation, "workload_report": report,
    })
    receiver.update(read_witness_sha256=read_witness, observer_attestation_sha256=attestation)
    lineage = {"receiver_protocol_sha256": protocol, "receiver_run_sha256": run}
    roots["receiver"] = {**receiver, **lineage}

    def amounts(actual, nominal):
        return {"candidate_volume_m3": f"{actual}/1", "mapped_nominal_volume_m3": f"{nominal}/1",
                "candidate_minus_mapped_m3": f"{actual - nominal}/1"}

    first_mapped = -1 if variant == "wrong-native" else -2
    native = {"format": "scicert-native-water-carbon-lateral-volume/1", "horizon": amounts(terminal, -6),
              "checkpoints": [{"end_time_seconds": time, "water_functional": f"water-{stage}", **amounts(actual, mapped)}
                              for time, stage, actual, mapped in zip(end_times, stage_names, (first, terminal),
                                                                     (first_mapped, -6), strict=True)]}
    native_pin = raw_digest(canonical(native))
    stock_node = "water-carbon-stock-balance"
    node = {"source_sha256": configuration, "claim_sha256": tagged("stock claim"),
            "proof_source_sha256": tagged("stock proof"), "proof_object_sha256": tagged("stock object")}
    publication_scope["derived_roots"]["proof_nodes"][stock_node] = node
    publication_scope["derived_roots"]["nominal_lateral_water_volume_projection_sha256"] = native_pin

    old_approval, old_selection, old_receipt = (
        manifest[name] for name in ("approval_sha256", "selection_sha256", "published_receipt_sha256")
    )
    approval, selection, receipt = (decode(packet.originals[pin])
                                    for pin in (old_approval, old_selection, old_receipt))
    approval.update(lineage)
    approval["originals"].update(packet.references(set(receiver.values()) | {protocol, run}))
    approval_pin = packet.add(approval)
    receipt.pop("result_sha256")
    receipt.update(lineage, approval_sha256=approval_pin, receiver=receiver, nominal_lateral_water_volumes={
        "projection": native, "projection_sha256": native_pin,
        "all_nominal_amounts_conserved": variant not in ("adverse", "wrong-native"), "checkpoint_decisions": [],
    })
    receipt["proof_nodes"][stock_node] = {"profile": "water-carbon-stock-balance-originals/v1", **node}
    result = raw_digest(canonical(receipt))
    receipt_pin = packet.add({**receipt, "result_sha256": result})
    original_selection = (set(selection["originals"]) - {old_approval}) | {approval_pin}
    selection.update(approval_sha256=approval_pin, receipt_sha256=result,
                     originals=packet.references(original_selection))
    selection_pin = packet.add(selection)
    manifest.update(approval_sha256=approval_pin, receipt_sha256=result, published_receipt_sha256=receipt_pin,
                    selection_sha256=selection_pin)
    publication_scope["approval_sha256"] = approval_pin
    for old in (old_approval, old_selection, old_receipt):
        (packet.objects / old[7:]).unlink()
        del packet.originals[old]
    manifest["files"] = {pin: packet.inventory(pin) for pin in packet.originals}
    packet.write_publication()
    return packet


class WaterCarbonNominalInputsTest(unittest.TestCase):
    def select(self, variant="exact"):
        folder = Path(self.enterContext(TemporaryDirectory()))
        packet = _fixture(folder, variant)
        budget = Budget()
        with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
            return select_nominal_replay_inputs(inputs, budget=budget)

    def test_exact_signed_prism_uses_extensive_means_and_distinct_checkpoint_support(self):
        selected = self.select()
        result = decode(selected.projection)
        self.assertEqual(result["donor_cell_mean_discharge_m3_s"], {"west": "-6/1"})
        self.assertEqual([row["donor_density_m_s"] for row in result["slabs"]], [{"west": "-12/1"}] * 3)
        self.assertEqual([row["mapped_volume_by_receiver_m3"] for row in result["slabs"]],
                         [{"down": "-2/1"}, {"up": "-1/1"}, {"up": "-3/1"}])
        self.assertEqual([row["donor_nominal_volume_m3"] for row in result["slabs"]],
                         [{"west": "-2/1"}, {"west": "-1/1"}, {"west": "-3/1"}])
        self.assertEqual(result["candidate_volume_by_receiver_m3"], {"down": "-2/1", "up": "-4/1"})
        self.assertEqual(result["candidate_volume_by_receiver_m3"], result["mapped_nominal_volume_by_receiver_m3"])
        self.assertEqual([row["closed_receivers"] for row in result["checkpoints"]], [["down"], ["down", "up"]])
        self.assertEqual([row["slab_prefix_count"] for row in result["checkpoints"]], [1, 3])
        self.assertEqual(result["horizon"]["mapped_nominal_volume_m3"], "-6/1")
        self.assertEqual(result["fixed_weight_status"], "UNAVAILABLE")
        self.assertTrue(result["all_nominal_amounts_conserved"])
        self.assertEqual(result["native_nominal_projection_sha256"], raw_digest(selected.native_projection))
        self.assertEqual({key: value["sha256"] for key, value in result["originals"].items()},
                         {key: raw_digest(value) for key, value in selected.originals.items()})

    def test_preserves_negative_candidate_minus_mapped_residuals(self):
        result = decode(self.select("adverse").projection)
        self.assertEqual(result["horizon"]["candidate_volume_m3"], "-7/1")
        self.assertEqual(result["horizon"]["mapped_nominal_volume_m3"], "-6/1")
        self.assertEqual(result["horizon"]["candidate_minus_mapped_m3"], "-1/1")
        self.assertEqual([row["candidate_minus_mapped_m3"] for row in result["checkpoints"]], ["-1/1", "-1/1"])
        self.assertFalse(result["all_nominal_amounts_conserved"])

    def test_refuses_repinned_checkpoint_that_splits_receiving_cell(self):
        with self.assertRaisesRegex(VerificationError, "WATER_CARBON_NOMINAL_INPUTS_CHECKPOINT_SPLIT_CELL"):
            self.select("split-checkpoint")

    def test_refuses_changed_original_rate_against_old_stock_totals(self):
        with self.assertRaisesRegex(VerificationError, "WATER_CARBON_NOMINAL_INPUTS_HORIZON_AMOUNT"):
            self.select("changed-rate")

    def test_refuses_changed_functional_weight_at_registered_checkpoint(self):
        with self.assertRaisesRegex(VerificationError, "WATER_CARBON_NOMINAL_INPUTS_CHECKPOINT_FUNCTIONAL"):
            self.select("wrong-functional")

    def test_refuses_false_native_projection_even_with_updated_pins(self):
        with self.assertRaisesRegex(VerificationError, "WATER_CARBON_NOMINAL_INPUTS_NATIVE_PROJECTION"):
            self.select("wrong-native")
