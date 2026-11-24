"""Original donor bytes and independent nominal rate fixtures."""

from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.water_carbon_donor_native import render, select_donor_rate_inputs
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from test_water_carbon_nominal_inputs import _fixture as _nominal_fixture


def _fixture(path, budget, variant="scheduled"):
    packet = _nominal_fixture(path)
    with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
        selected = select_donor_rate_inputs(inputs, budget=budget)
    if variant in ("changed-mean", "foreign-grid"):
        field = decode(selected.field, budget.limits)
        if variant == "changed-mean":
            field["rows"][0]["value"] = "-7/1"
        else:
            field["source_grid"] = selected.slabs.support.indices["receiverMesh"]["digest"]
        changed = canonical(field, budget.limits)
        assert len(changed) == len(selected.field)
        return replace(selected, field=changed)
    if variant == "wrong-reference":
        reference = decode(selected.reference, budget.limits)
        reference["source_support"]["west"]["area_time"] = "1/3"
        return replace(selected, reference=canonical(reference, budget.limits))
    return selected


class WaterCarbonDonorNativeTest(unittest.TestCase):
    def test_selects_exact_field_bytes_and_measured_donor_support(self):
        budget = Budget()
        with TemporaryDirectory() as directory:
            selected = _fixture(Path(directory), budget)
        field, reference = decode(selected.field), decode(selected.reference)
        self.assertEqual(raw_digest(selected.field), reference["field_sha256"])
        self.assertEqual(reference["field_sha256"], selected.slabs.support.indices["donorField"]["digest"])
        self.assertEqual(field["rows"][0]["value"], "-6/1")
        self.assertEqual(reference["source_support"], {"west": {"area_time": "1/2", "time_interval": ["0/1", "1/1"]}})
        self.assertEqual([row["donor_density_m_s"] for row in reference["slabs"]], [{"west": "-12/1"}] * 3)

    def test_staged_field_control_does_not_change_expected_context_or_rates(self):
        budget = Budget()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            selected = _fixture(root / "approved", budget)
            for variant in ("changed-mean", "foreign-grid"):
                with self.subTest(variant=variant):
                    changed = _fixture(root / variant, budget, variant)
                    self.assertNotEqual(selected.field, changed.field)
                    self.assertEqual(selected.reference, changed.reference)
                    self.assertEqual(render(selected, budget), render(changed, budget))
