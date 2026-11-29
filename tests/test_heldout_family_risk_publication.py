"""Controlled original publications for the verifier-owned family-risk source."""

from fractions import Fraction
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_heldout_family_risk as staging


def controlled_publication(flags=(True, True), *, amend=None):
    request = {
        "format": "geolean-w52-heldout-family-risk-request/1",
        "case": "GC008",
        "comparison_sha256": raw_digest(b"controlled comparison plan"),
        "candidate_model_sha256": raw_digest(b"controlled model"),
        "law_sha256": raw_digest(b"controlled law"),
        "fixed_family_count": len(flags),
        "maximum_failure_probability": "1/2",
        "type_i_error": "1/4",
        "failure_event": "any-registered-candidate-observation-not-enclosed",
        "families": [{"family_sha256": f"sha256:{family:064x}", "candidate_enclosed": enclosed}
                     for family, enclosed in enumerate(flags, start=1)],
    }
    if amend:
        amend(request)
    raw = canonical(request)
    pin = raw_digest(raw)
    manifest = {
        "format": "scicert-w52-heldout-family-risk-proof-inputs/1", "status": "CONDITIONAL_PROJECTION_PREPARED",
        "case": "GC008", "candidate": {key: raw_digest(key.encode()) for key in (
            "source_digest", "build_digest", "registry_digest",
        )},
        **{key: raw_digest(key.encode()) for key in (
            "study_sha256", "adoption_sha256", "confirmation_sha256", "comparison_result_sha256",
        )},
        "proof_request_sha256": pin, "files": {pin: {"bytes": len(raw), "path": "objects/" + pin[7:], "sha256": pin}},
        "kernel_checked": False, "population_risk_established": False,
    }
    return canonical(manifest), raw, manifest["candidate"]


def stage_command(package, output, manifest, raw, candidate):
    return [
        "--publication", str(package / staging.MANIFEST), "--publication-sha256", raw_digest(manifest),
        "--request-sha256", raw_digest(raw), "--case", "GC008",
        "--candidate-source-sha256", candidate["source_digest"], "--checker-sha256", candidate["build_digest"],
        "--registry-sha256", candidate["registry_digest"], "--output", str(output),
    ]


class HeldoutFamilyRiskPreparation(unittest.TestCase):
    def prepare(self, flags=(True, True), amend=None):
        manifest, raw, candidate = controlled_publication(flags, amend=amend)
        return staging.prepare(
            manifest, expected_publication=raw_digest(manifest), expected_request=raw_digest(raw),
            expected_case="GC008", expected_candidate=candidate, original=lambda pin, size: raw,
        )

    def test_separates_preparation_from_conditional_kernel_claim(self):
        report, source, raw = self.prepare()
        self.assertEqual(report["proof_request_sha256"], raw_digest(raw))
        self.assertEqual(report["owned_proof_source_sha256"], raw_digest(source))
        self.assertEqual(report["projection"]["candidate_success_count"], 2)
        self.assertEqual(report["projection"]["boundary_upper_tail"], "1/4")
        self.assertTrue(report["projection"]["threshold_supported"])
        self.assertFalse(report["kernel_checked"])
        self.assertFalse(report["population_risk_established"])
        for declaration in staging.DECLARATIONS:
            self.assertIn(f"#print axioms {declaration}".encode(), source)
        self.assertIn(b"replay_eq_some checked", source)

    def test_mixed_and_full_rosters_preserve_conservative_failures(self):
        report, _, _ = self.prepare((True, False))
        self.assertEqual(report["projection"]["boundary_upper_tail"], "3/4")
        self.assertFalse(report["projection"]["threshold_supported"])
        self.assertEqual(len(report["projection"]["conservative_failure_families"]), 1)
        flags = (True,) * 255 + (False,)
        report, _, _ = self.prepare(flags)
        self.assertEqual(report["projection"]["fixed_family_count"], 256)
        self.assertEqual(Fraction(report["projection"]["boundary_upper_tail"]), Fraction(257, 2**256))

    def test_rejects_repinned_invalid_roster_and_law(self):
        controls = (
            ("ROSTER", lambda request: request["families"].reverse()),
            ("ROSTER", lambda request: request["families"].__setitem__(1, request["families"][0])),
            ("ROSTER", lambda request: request["families"][0].__setitem__("candidate_enclosed", 1)),
            ("ROSTER", lambda request: request.__setitem__("fixed_family_count", 3)),
            ("PROBABILITY", lambda request: request.__setitem__("type_i_error", "2/4")),
            ("PROBABILITY", lambda request: request.__setitem__("maximum_failure_probability", "1/4294967296")),
        )
        for diagnostic, amend in controls:
            with self.subTest(diagnostic=diagnostic, amend=amend), self.assertRaisesRegex(VerificationError, diagnostic):
                self.prepare(amend=amend)

    def test_preserves_originals_and_refuses_object_aliases(self):
        manifest, raw, candidate = controlled_publication()
        with TemporaryDirectory() as folder:
            base = Path(folder)
            package = base / "publication"
            objects = package / "objects"
            objects.mkdir(parents=True)
            (package / staging.MANIFEST).write_bytes(manifest)
            path = objects / raw_digest(raw)[7:]
            path.write_bytes(raw)
            output = base / "owned"
            args = stage_command(package, output, manifest, raw, candidate)
            self.assertEqual(staging.main(args), 0)
            self.assertEqual((output / staging.MANIFEST).read_bytes(), manifest)
            self.assertEqual((output / "objects" / path.name).read_bytes(), raw)
            prepared = decode((output / "preparation.json").read_bytes())
            self.assertEqual(prepared["owned_proof_source_sha256"], raw_digest((output / staging.PROOF_SOURCE).read_bytes()))
            os.link(path, base / "alias")
            with patch("sys.stderr"), self.assertRaises(SystemExit) as refusal:
                staging.main(stage_command(package, base / "rejected", manifest, raw, candidate))
            self.assertEqual(refusal.exception.code, 2)
            self.assertFalse((base / "rejected").exists())

    def test_refuses_wrong_candidate_before_opening_request(self):
        manifest, raw, candidate = controlled_publication()
        with self.assertRaisesRegex(VerificationError, "_MANIFEST"):
            staging.prepare(
                manifest, expected_publication=raw_digest(manifest), expected_request=raw_digest(raw),
                expected_case="GC008", expected_candidate={**candidate, "build_digest": raw_digest(b"other")},
                original=lambda pin, size: self.fail("request read before its selected candidate was checked"),
            )
