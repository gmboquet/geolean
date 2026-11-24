"""Retained nominal water comparison and re-pinned semantic controls."""

from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.water_carbon_mapped_checkpoint_native import select_mapped_checkpoint_inputs
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from test_water_carbon_nominal_inputs import _fixture as _nominal_fixture


def _fixture(path, budget, variant="scheduled"):
    packet = _nominal_fixture(path, "adverse" if variant == "adverse" else "exact")
    with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
        selected = select_mapped_checkpoint_inputs(inputs, budget=budget)
    if variant in ("scheduled", "adverse"):
        return selected
    projection = decode(selected.projection, budget.limits)
    row = projection["checkpoints"][0]
    if variant == "wrong-mapped":
        row["mapped_nominal_volume_m3"] = "-3/1"
        row["candidate_minus_mapped_m3"] = "1/1"
    elif variant == "wrong-functional":
        row["water_functional"] = "water-other"
    elif variant == "wrong-residual":
        row["candidate_minus_mapped_m3"] = "-1/1"
    else:
        raise ValueError(variant)
    raw = canonical(projection, budget.limits)
    # Supply a fresh measured identity to reach the Lean comparison rather
    # than the raw projection digest guard.
    return replace(selected, projection=raw, projection_index=(raw_digest(raw), len(raw)))


class WaterCarbonMappedCheckpointNativeTest(unittest.TestCase):
    def test_selects_exact_retained_projection_and_preserves_signed_discrepancy(self):
        budget = Budget()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            exact, adverse = (_fixture(root / name, budget, name) for name in ("scheduled", "adverse"))
        for variant, residuals in ((exact, ["0/1", "0/1"]), (adverse, ["-1/1", "-1/1"])):
            self.assertEqual(variant.projection_index, (raw_digest(variant.projection), len(variant.projection)))
            projection = decode(variant.projection)
            self.assertEqual([row["mapped_nominal_volume_m3"] for row in projection["checkpoints"]], ["-2/1", "-6/1"])
            self.assertEqual([row["candidate_minus_mapped_m3"] for row in projection["checkpoints"]], residuals)
            self.assertEqual(projection["horizon"]["candidate_minus_mapped_m3"], residuals[-1])

    def test_semantic_controls_repin_only_the_retained_projection(self):
        budget = Budget()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            exact = _fixture(root / "exact", budget)
            for variant in ("wrong-mapped", "wrong-functional", "wrong-residual"):
                with self.subTest(variant=variant):
                    changed = _fixture(root / variant, budget, variant)
                    self.assertEqual(changed.stock, exact.stock)
                    self.assertNotEqual(changed.projection_index, exact.projection_index)
                    self.assertEqual(changed.projection_index, (raw_digest(changed.projection), len(changed.projection)))
