"""Original selection and independently re-pinned roster controls."""

from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.water_carbon_mean_error_native import REFERENCE_FILE, replay_files, select_roster_inputs
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from test_water_carbon_uncertainty_inputs import _fixture as _archive


def _fixture(folder, budget, case="exact"):
    packet = _archive(folder, "sparse-mode" if case == "sparse-mode" else "exact")
    with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
        selected = select_roster_inputs(inputs, budget=budget)
    if case in ("exact", "sparse-mode"):
        return selected
    reference = decode(selected.reference, budget.limits)
    if case == "foreign-mode":
        reference["modes"]["foreign-cancel"] = reference["modes"].pop("cancel")
    elif case == "changed-amount":
        reference["modes"]["cancel"]["donor_mean_amplitudes_m3_s"]["west-up"] = "-2/1"
    elif case == "swapped-basis":
        reference["modes"]["cancel"]["basis_original"] = reference["modes"]["reinforce"]["basis_original"]
    else:
        raise ValueError(case)
    changed = canonical(reference, budget.limits)
    return replace(selected, reference=changed, reference_index=(raw_digest(changed), len(changed)))


class WaterCarbonMeanErrorNativeTest(unittest.TestCase):
    def test_original_roster_and_basis_bytes_are_selected_together(self):
        with TemporaryDirectory() as directory:
            selected = _fixture(Path(directory), Budget(), "sparse-mode")
        projection = decode(selected.reference)
        self.assertEqual(selected.reference_index, (raw_digest(selected.reference), len(selected.reference)))
        self.assertEqual(selected.remap_index, (raw_digest(selected.remap), len(selected.remap)))
        for mode in projection["modes"].values():
            index = mode["basis_original"]
            raw = selected.basis[index["sha256"]]
            self.assertEqual((raw_digest(raw), len(raw)), (index["sha256"], index["bytes"]))
        self.assertEqual(projection["native_nominal_projection_sha256"], selected.mapped.projection_index[0])

    def test_controls_change_only_the_reference_and_its_measured_pin(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            exact = _fixture(root / "exact", Budget())
            expected = replay_files(exact)
            for case in ("foreign-mode", "changed-amount", "swapped-basis"):
                with self.subTest(case=case):
                    selected = _fixture(root / case, Budget(), case)
                    self.assertEqual(selected.basis, exact.basis)
                    self.assertEqual(selected.reference_index, (raw_digest(selected.reference), len(selected.reference)))
                    self.assertNotEqual(selected.reference_index, exact.reference_index)
                    self.assertEqual(replay_files(selected), {**expected, REFERENCE_FILE: selected.reference})
