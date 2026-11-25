"""Check shared signed modes in the same original-backed support as nominal volumes."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from geolean.core.water_carbon_uncertainty_inputs import select_mean_error_inputs
from test_water_carbon_nominal_inputs import _fixture as _nominal_fixture


def _fixture(folder, case="exact"):
    closing_donor = "different-donor" if case == "unknown-donor" else "west-up"
    modes = {
        "cancel": {"kind": "coupling", "amplitudes": {"west-down": "6/1", closing_donor: "-3/1"}},
        "reinforce": {"kind": "numerical", "amplitudes": {"west-down": "3/1", "west-up": "3/1"}},
    }
    cancel_basis = "renamed-cancel" if case == "wrong-mode" else "cancel"
    bases = {cancel_basis: canonical({"fixture": "cancel basis"}),
             "reinforce": canonical({"fixture": "reinforce basis"})}
    if case == "sparse-mode":
        modes["sparse"] = {"kind": "numerical", "amplitudes": {"west-up": "-3/1"}}
        bases["sparse"] = bases["reinforce"]
    packet = _nominal_fixture(folder, split_donors=True, source_mean_errors=modes, error_bases=bases,
                              approve_error_bases=case != "unapproved-basis")
    if case == "substituted-donor":
        pin = packet.publication["scope"]["input_roots"]["donor_export"]["source_field_sha256"]
        changed = decode(packet.originals[pin])
        changed["rows"][0]["value"] = "-7/1"
        (packet.objects / pin.removeprefix("sha256:")).write_bytes(canonical(changed))
    return packet


def _select(packet):
    budget = Budget()
    with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
        return select_mean_error_inputs(inputs, budget=budget)


class WaterCarbonUncertaintyInputsTest(unittest.TestCase):
    def fixture(self, case="exact"):
        return _fixture(Path(self.enterContext(TemporaryDirectory())), case)

    def test_sums_signed_modes_once_per_checkpoint_and_horizon(self):
        packet = self.fixture()
        selected = _select(packet)
        projection = decode(selected.projection)
        cancel = projection["modes"]["cancel"]
        reinforce = projection["modes"]["reinforce"]
        self.assertEqual(cancel["donor_mean_amplitudes_m3_s"], {"west-down": "6/1", "west-up": "-3/1"})
        self.assertEqual(cancel["mapped_receiver_mean_coefficients_m3_s"], {"down": "6/1", "up": "-3/1"})
        self.assertEqual([row["donor_density_amplitudes_m_s"] for row in cancel["slabs"]],
                         [{"west-down": "12/1"}, {"west-up": "-6/1"}, {"west-up": "-6/1"}])
        self.assertEqual([row["donor_volume_coefficients_m3"] for row in cancel["slabs"]],
                         [{"west-down": "2/1"}, {"west-up": "-1/2"}, {"west-up": "-3/2"}])
        self.assertEqual([row["mapped_volume_coefficients_m3"] for row in cancel["slabs"]],
                         [{"down": "2/1"}, {"up": "-1/2"}, {"up": "-3/2"}])
        self.assertEqual([row["mapped_volume_coefficients_m3"] for row in reinforce["slabs"]],
                         [{"down": "1/1"}, {"up": "1/2"}, {"up": "3/2"}])
        self.assertEqual(tuple(row["slab_sha256"] for row in cancel["slabs"]), selected.nominal.slabs.slab_sha256s)
        first, last = projection["checkpoints"]
        self.assertEqual(first["slab_prefix_count"], 1)
        self.assertEqual(first["water_functional"], "water-first")
        self.assertEqual(first["closed_receivers"], ["down"])
        self.assertEqual(first["by_mode"]["cancel"]["candidate_minus_mapped_coefficient_m3"], "-2/1")
        self.assertEqual(last["by_mode"]["cancel"]["mapped_prefix_coefficient_m3"], "0/1")
        self.assertEqual(last["by_mode"]["reinforce"]["mapped_prefix_coefficient_m3"], "3/1")
        self.assertEqual([row["source_mean_error_radius_m3"] for row in (first, last)], ["3/1", "3/1"])
        self.assertEqual(projection["horizon"], last)
        self.assertEqual(projection["native_nominal_projection_sha256"], raw_digest(selected.nominal.native_projection))
        for mode in projection["modes"].values():
            index = mode["basis_original"]
            self.assertEqual(selected.basis_originals[index["sha256"]], packet.originals[index["sha256"]])

    def test_zero_extends_sparse_modes_and_reuses_one_shared_basis_original(self):
        selected = _select(self.fixture("sparse-mode"))
        projection = decode(selected.projection)
        sparse = projection["modes"]["sparse"]
        self.assertEqual(sparse["donor_mean_amplitudes_m3_s"], {"west-down": "0/1", "west-up": "-3/1"})
        self.assertEqual(sparse["basis_original"], projection["modes"]["reinforce"]["basis_original"])
        self.assertEqual(projection["horizon"]["source_mean_error_radius_m3"], "5/1")
        self.assertEqual(len(selected.basis_originals), 2)

    def test_remaps_one_donor_mode_into_both_receiving_cells(self):
        folder = Path(self.enterContext(TemporaryDirectory()))
        packet = _nominal_fixture(folder, source_mean_errors={
            "one-shift": {"kind": "coupling", "amplitudes": {"west": "3/1"}},
        }, error_bases={"one-shift": canonical({"fixture": "one shared source shift"})})
        projection = decode(_select(packet).projection)
        self.assertEqual(projection["horizon"]["by_mode"]["one-shift"]["mapped_volume_coefficients_by_receiver_m3"],
                         {"down": "1/1", "up": "2/1"})
        self.assertEqual(projection["horizon"]["by_mode"]["one-shift"]["mapped_prefix_coefficient_m3"], "3/1")

    def test_nominal_archive_with_no_registered_modes(self):
        packet = _nominal_fixture(Path(self.enterContext(TemporaryDirectory())))
        selected = _select(packet)
        projection = decode(selected.projection)
        self.assertEqual(projection["modes"], {})
        self.assertEqual(selected.basis_originals, {})
        self.assertEqual(projection["horizon"]["source_mean_error_radius_m3"], "0/1")

    def test_refuses_changed_basis_roster_unapproved_basis_foreign_donor_and_substituted_source(self):
        for case, diagnostic in (
            ("wrong-mode", "WATER_CARBON_MEAN_ERROR_INPUTS_BASIS_ROSTER"),
            ("unapproved-basis", "WATER_CARBON_MEAN_ERROR_INPUTS_BASIS_ORIGINAL"),
            ("unknown-donor", "WATER_CARBON_MEAN_ERROR_INPUTS_MODE"),
            ("substituted-donor", "WATER_CARBON_SIGNED_DIGEST"),
        ):
            with self.subTest(case=case), self.assertRaisesRegex(VerificationError, diagnostic):
                _select(self.fixture(case))
