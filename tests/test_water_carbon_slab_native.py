"""Fixtures for the original-byte Water–Carbon slab geometry checkers."""

from dataclasses import replace
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from geolean.core.water_carbon_slab_native import render, select_slab_geometry
from test_water_carbon_nominal_inputs import _fixture as _nominal_fixture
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


def _time_indexed_fixture(path, budget, variant="scheduled"):
    packet = _nominal_fixture(path)
    with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
        selected = select_slab_geometry(inputs, budget=budget)
    witness = decode(selected.original, budget.limits)
    row = witness["slabs"][1]
    if variant == "changed-edge":
        row["overlap_area_time"][0]["area_time"] = "1/13"
    if variant == "changed-width":
        row["width"] = "1/7"
    if variant == "changed-domain":
        # Keep both margins mutually consistent while replacing the measured
        # domain area-time. This tests the separate measurement check.
        def doubled(value):
            amount = 2 * Fraction(value)
            return f"{amount.numerator}/{amount.denominator}"
        row["domain_area_time"] = doubled(row["domain_area_time"])
        for field in ("donor_area_time", "receiver_area_time"):
            row[field] = {name: doubled(value) for name, value in row[field].items()}
        for edge in row["overlap_area_time"]:
            edge["area_time"] = doubled(edge["area_time"])
    return replace(selected, original=canonical(witness, budget.limits))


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

    def test_time_indexed_renderer_uses_measured_domain_after_changed_staged_bytes(self):
        budget = Budget()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            positive = _time_indexed_fixture(root / "positive", budget)
            changed = _time_indexed_fixture(root / "changed", budget, "changed-domain")
        self.assertNotEqual(positive.original, changed.original)
        witness = decode(positive.original)
        self.assertEqual(witness["fixed_weight_factorization"]["status"], "UNAVAILABLE")
        self.assertEqual([list(row["receiver_area_time"]) for row in witness["slabs"]], [["down"], ["up"], ["up"]])
        source = render(positive, budget, time_indexed=True)
        self.assertEqual(source, render(changed, budget, time_indexed=True))
        self.assertIn("def measured : TimeIndexedSelection", source)
        self.assertIn("((1 : ℚ) / 12)", source)

    def test_time_indexed_renderer_retains_large_exact_derived_area(self):
        budget = Budget()
        with TemporaryDirectory() as directory:
            selected = _time_indexed_fixture(Path(directory), budget)
        witness = decode(selected.original)
        numerator = "1" + "0" * 4400
        witness["slabs"][1]["domain_area_time"] = numerator + "/1"
        support = replace(selected.support, time_slabs=canonical(witness))
        source = render(replace(selected, support=support), budget, time_indexed=True)
        self.assertIn(f"(({numerator} : ℚ) / 1)", source)
