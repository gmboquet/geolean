"""Fixtures for the original-byte fixed slab weight checker."""

from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from geolean.core.water_carbon_slab_native import render, select_slab_geometry
from test_water_carbon_shared_support import _publication


def _fixture(path, budget, variant="prism"):
    packet, _, _ = _publication(path, shape="tapered" if variant == "unavailable" else "prism")
    with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
        selected = select_slab_geometry(inputs, budget=budget)
    value = decode(selected.original, budget.limits)
    if variant == "changed-edge":
        # Keep the row's selected identity to exercise the kernel's arithmetic
        # check independently of the host's geometry reconstruction.
        value["slabs"][1]["overlap_area_time"][0]["area_time"] = "1/13"
    if variant == "changed-identity":
        value["slabs"][1]["sha256"] = value["slabs"][0]["sha256"]
    return replace(selected, original=canonical(value, budget.limits))


class WaterCarbonSlabNativeTest(unittest.TestCase):
    def test_archive_selection_pins_the_clock_and_ordered_slab_identity(self):
        budget = Budget()
        with TemporaryDirectory() as directory:
            selected = _fixture(Path(directory), budget)
        witness = decode(selected.original)
        self.assertEqual(selected.context_sha256, raw_digest(canonical(witness["context"])))
        self.assertEqual(selected.slab_sha256s, tuple(row["sha256"] for row in witness["slabs"]))
        self.assertEqual(witness["context"]["support"], selected.support.indices)
        self.assertEqual(witness["context"]["clock"]["vertex_times"], ["0/1", "1/3", "1/2", "1/1"])

    def test_the_renderer_keeps_the_expected_inputs_separate_from_changed_bytes(self):
        budget = Budget()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            positive = _fixture(root / "positive", budget)
            changed = _fixture(root / "changed", budget, "changed-edge")
        self.assertNotEqual(positive.original, changed.original)
        self.assertEqual(render(positive, budget), render(changed, budget))
        self.assertNotIn("1/13", render(changed, budget))
