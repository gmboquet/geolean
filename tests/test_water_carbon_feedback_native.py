"""Regression checks for the approved file roster before Water–Carbon replay."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.water_carbon_feedback_native import ROLES, read_selected


class SelectedWaterCarbonFilesTest(unittest.TestCase):
    def setUp(self):
        directory = self.enterContext(TemporaryDirectory())
        root = Path(directory)
        self.originals = root / "originals"
        self.originals.mkdir()
        self.documents = {role: canonical({"role": role}) for role in ROLES}
        for role, raw in self.documents.items():
            (self.originals / f"{role}.json").write_bytes(raw)
        field = {
            "measurement_series_sha256": raw_digest(b"series"),
            "measurement_procedure_sha256": raw_digest(b"procedure"),
            "source_original_sha256": raw_digest(b"worksheet"),
            "field_observer": "receiver reviewer",
            "shared_calibration_basis": {"sensor": raw_digest(b"sensor")},
        }
        approval_bytes = canonical({
            "transfer_request_sha256": raw_digest(b"transfer"),
            "originals": {role: raw_digest(raw) for role, raw in self.documents.items()},
            "field_approvals": {"water": field, "carbon": field},
        })
        self.approval = root / "approval.json"
        self.approval.write_bytes(approval_bytes)
        self.approval_pin = raw_digest(approval_bytes)
        self.claim = root / "claim.json"
        self.claim.write_bytes(canonical({"conditional_status": "REJECTED"}))
        self.claim_pin = raw_digest(self.claim.read_bytes())
        self.water_trajectory = self.originals / "water_trajectory.json"

    def read_selected(self):
        return read_selected(
            self.approval, self.approval_pin, self.originals, self.claim, self.claim_pin, budget=Budget(),
        )

    def test_retains_exact_original_bytes(self):
        selected = self.read_selected()
        self.assertEqual(selected.originals, tuple(self.documents[role] for role in ROLES))
        self.assertEqual(selected.claim, self.claim.read_bytes())

    def test_refuses_swapped_role(self):
        self.water_trajectory.write_bytes(self.documents["carbon_trajectory"])
        with self.assertRaisesRegex(VerificationError, "WATER_CARBON_ORIGINAL_IDENTITY"):
            self.read_selected()

    def test_refuses_missing_file(self):
        self.water_trajectory.unlink()
        with self.assertRaisesRegex(VerificationError, "WATER_CARBON_INPUT_FILE"):
            self.read_selected()

    def test_refuses_role_symlink_even_with_matching_bytes(self):
        self.water_trajectory.unlink()
        copy = self.water_trajectory.with_name("copy.json")
        copy.write_bytes(self.documents["water_trajectory"])
        self.water_trajectory.symlink_to(copy)
        with self.assertRaisesRegex(VerificationError, "WATER_CARBON_INPUT_FILE"):
            self.read_selected()

    def test_refuses_wrong_claim_digest(self):
        self.claim.write_bytes(canonical({"conditional_status": "WITHIN_TOLERANCE"}))
        with self.assertRaisesRegex(VerificationError, "WATER_CARBON_ORIGINAL_IDENTITY"):
            self.read_selected()
