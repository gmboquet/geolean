"""Original stock scheduled checkpoint and cumulative amount fixtures."""

from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from geolean.core.water_carbon_stock_checkpoint_native import render, select_stock_checkpoint_inputs
from test_water_carbon_nominal_inputs import _fixture as _nominal_fixture


def _fixture(path, budget, variant="scheduled"):
    packet = _nominal_fixture(path, "adverse" if variant == "adverse" else "exact")
    with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
        selected = select_stock_checkpoint_inputs(inputs, budget=budget)
    if variant == "split-cut":
        config = decode(selected.configuration, budget.limits)
        output = decode(selected.output, budget.limits)
        config["balance_schedule"][0]["end_time_seconds"] = "1/2"
        output["balance_schedule"][0]["end_time_seconds"] = "1/2"
        changed_config, changed_output = canonical(config, budget.limits), canonical(output, budget.limits)
        assert len(changed_config) == len(selected.configuration) and len(changed_output) == len(selected.output)
        return replace(selected, configuration=changed_config, output=changed_output)
    if variant == "wrong-functional":
        registration = decode(selected.receiver.registration, budget.limits)
        registration["weighted_functionals"]["water-first"]["coefficients"]["down"] = "1/2"
        changed = canonical(registration, budget.limits)
        assert len(changed) == len(selected.receiver.registration)
        return replace(selected, receiver=replace(selected.receiver, registration=changed))
    if variant == "changed-amount":
        output = decode(selected.output, budget.limits)
        output["balance_schedule"][0]["cumulative_water_volume_m3"] = "-1/1"
        changed = canonical(output, budget.limits)
        assert len(changed) == len(selected.output)
        return replace(selected, output=changed)
    return selected


class WaterCarbonStockCheckpointNativeTest(unittest.TestCase):
    def test_selects_original_configuration_and_scheduled_signed_candidate_amounts(self):
        budget = Budget()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            exact = _fixture(root / "exact", budget)
            adverse = _fixture(root / "adverse", budget, "adverse")
        self.assertEqual(exact.configuration_index, (raw_digest(exact.configuration), len(exact.configuration)))
        self.assertEqual(exact.output_index, (raw_digest(exact.output), len(exact.output)))
        config = decode(exact.configuration)
        self.assertEqual([row["water_functional"] for row in config["balance_schedule"]], ["water-first", "water-last"])
        for selected, expected in ((exact, ["-2/1", "-6/1"]), (adverse, ["-3/1", "-7/1"])):
            output = decode(selected.output)
            self.assertEqual([row["cumulative_water_volume_m3"] for row in output["balance_schedule"]], expected)
            self.assertEqual(output["lateral_water_volume_m3"], expected[-1])

    def test_controls_keep_selected_identity_and_exact_receiver_reference(self):
        budget = Budget()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            exact = _fixture(root / "exact", budget)
            for variant in ("split-cut", "wrong-functional", "changed-amount"):
                with self.subTest(variant=variant):
                    changed = _fixture(root / variant, budget, variant)
                    self.assertNotEqual((exact.configuration, exact.output, exact.receiver.registration),
                                        (changed.configuration, changed.output, changed.receiver.registration))
                    self.assertEqual(exact.receiver.reference, changed.receiver.reference)
                    self.assertEqual(render(exact, budget), render(changed, budget))
