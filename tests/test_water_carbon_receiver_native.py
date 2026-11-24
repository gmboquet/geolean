"""Fixtures for the original receiver-rate and horizon decoder."""

from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.water_carbon_receiver_native import render, select_receiver_rate_inputs
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from test_water_carbon_nominal_inputs import _fixture as _nominal_fixture


def _fixture(path, budget, variant="scheduled"):
    packet = _nominal_fixture(path, "adverse" if variant == "adverse" else "exact")
    with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
        selected = select_receiver_rate_inputs(inputs, budget=budget)
    if variant in ("changed-rate", "foreign-grid"):
        candidate = decode(selected.candidate, budget.limits)
        if variant == "changed-rate":
            candidate["rows"][0]["value"] = "-7/1"
        else:
            candidate["destination_grid"] = selected.donor.slabs.support.indices["donorMesh"]["digest"]
        changed = canonical(candidate, budget.limits)
        assert len(changed) == selected.candidate_bytes
        return replace(selected, candidate=changed)
    if variant == "swapped-weights":
        registration = decode(selected.registration, budget.limits)
        # Equal candidate rates make the total insensitive to this swap.
        # The per-cell original duration coefficients must still match.
        registration["linear_functional"]["coefficients"] = {"down": "2/3", "up": "1/3"}
        changed = canonical(registration, budget.limits)
        assert len(changed) == len(selected.registration)
        return replace(selected, registration=changed)
    return selected


class WaterCarbonReceiverNativeTest(unittest.TestCase):
    def test_binds_originals_to_the_signed_whole_cell_horizon_amounts(self):
        budget = Budget()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            exact = _fixture(root / "exact", budget)
            adverse = _fixture(root / "adverse", budget, "adverse")
        reference = decode(exact.reference)
        self.assertEqual(reference["candidate_sha256"], raw_digest(exact.candidate))
        self.assertEqual(reference["registration_sha256"], raw_digest(exact.registration))
        self.assertEqual(reference["receiver_support"]["down"]["time_interval"], ["0/1", "1/3"])
        self.assertEqual(reference["receiver_support"]["up"]["time_interval"], ["1/3", "1/1"])
        self.assertEqual(reference["candidate_volume_by_receiver_m3"], {"down": "-2/1", "up": "-4/1"})
        self.assertEqual(reference["horizon_candidate_volume_m3"], "-6/1")
        self.assertEqual(decode(adverse.reference)["horizon_candidate_volume_m3"], "-7/1")

    def test_controls_keep_the_selected_identity_context_and_reference(self):
        budget = Budget()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            exact = _fixture(root / "exact", budget)
            for variant in ("changed-rate", "foreign-grid", "swapped-weights"):
                with self.subTest(variant=variant):
                    changed = _fixture(root / variant, budget, variant)
                    self.assertNotEqual((exact.candidate, exact.registration), (changed.candidate, changed.registration))
                    self.assertEqual(exact.reference, changed.reference)
                    self.assertEqual(render(exact, budget), render(changed, budget))
