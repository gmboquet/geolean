"""Controlled source and custody cases for the native W49 publication adapter."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_checkpoint_charge as staging


_FIXTURES = Path(__file__).parent / "fixtures" / "checkpoint_campaign"


def publication_fixture(defect=None, *, compact=False):
    """Reuse original mathematical reports with synthetic capture and approval keys."""
    request = (_FIXTURES / "request.json").read_bytes()
    report_issued = (_FIXTURES / "issued-report.json").read_bytes() + b"\n"
    report_declined = (_FIXTURES / "declined-report.json").read_bytes()
    if compact:
        # Select a controlled single completed reservation for scoped kernel replay.
        journal = decode(request)["journal"]
        campaign = journal["campaigns"][0]
        completed = next(row for row in campaign["reservations"] if row["disposition"] == "completed")
        row = {**completed, "ordinal": 0, "reserved_risk": "1/8"}
        journal["maximum_risk"] = "1/4"
        journal["campaigns"] = [{**campaign, "weight": "1/1", "reservations": [row]}]
        journal["roster"]["protected_blocks"] = [
            block for block in journal["roster"]["protected_blocks"] if block["original"] in row["blocks"]
        ]
        request = canonical({"format": "geolean-checkpoint-campaign-request/1", "journal": journal})
        receipt = next(entry for entry in decode(report_issued)["receipts"] if entry["reservation"] == row["original"])
        selected_report = {"format": "geolean-checkpoint-campaign-report/1", "journal": journal,
                           "receipts": [receipt], "charged_risk": "1/8", "conditional_family_limit": "1/4"}
        report_issued = canonical({**selected_report, "issued": row["original"]}) + b"\n"
        report_declined = canonical({**selected_report, "issued": None})
    if defect == "retained-charges-omitted":
        report_declined = (_FIXTURES / "omitted-withheld-report.json").read_bytes()
    if defect == "issued-as-declined":
        report_declined = report_issued + b" "
    reported = decode(report_issued)
    journal = decode(request)["journal"]
    rows = [row for campaign in journal["campaigns"] for row in campaign["reservations"]]
    attempts = []
    for index, row in enumerate(rows):
        exposure = row["first_exposure"]
        if index == 0 and defect == "changed-sequence":
            exposure = 0
        attempts.append({"reservation": row["original"], "lineage_head": raw_digest(f"control worker {index}".encode()),
                         "first_exposure_sequence": exposure})
    head = raw_digest(b"selected control risk head")
    registry = raw_digest(b"selected control risk registry")
    request_pin = raw_digest(request)
    selection = {"format": "scicert-w49-checkpoint-charge-selection/1", "request": request_pin}
    documents = {"proof_source": b"Uninterpreted publisher proof template", "request": request}
    reports = []
    for role, raw in (("issued", report_issued), ("declined", report_declined)):
        report_pin = raw_digest(raw)
        risk_head = raw_digest(b"foreign registry head") if role == "declined" and defect == "foreign-head" else head
        capture = canonical({
            "format": "scicert-w49-checkpoint-capture/1", "request_sha256": request_pin, "report_sha256": report_pin,
            "registry": registry, "risk_head": risk_head, "attempts": attempts,
        })
        capture_pin = raw_digest(capture)
        selection[role] = {"report": report_pin, "capture": capture_pin}
        documents[role + "_report"] = raw
        documents[role + "_capture"] = capture
        reports.append({"report_sha256": report_pin, "capture_sha256": capture_pin,
                        "issued_reservation": reported["issued"] if role == "issued" else None})
    documents["selection"] = canonical(selection)
    selection_pin = raw_digest(documents["selection"])
    documents["host_preparation"] = canonical({
        "format": "scicert-w49-selected-checkpoint-charge-preparation/1", "status": "OPEN",
        "scope": "DECLARED_SCOPE_ONLY", "request_sha256": request_pin, "selection_sha256": selection_pin,
        "reports": reports, "risk_journal_head": head, "trust_snapshot_sha256": raw_digest(b"controlled trust snapshot"),
        "producer": staging.PRODUCER, "formal_intake": staging.INTAKE, "required_theorem": staging.THEOREM,
        "kernel_checked": False, "global_hidden_study_completeness": False, "promotion_authorized": False,
        "remaining_premises": ["Independently authenticated external chronology and completeness remain open."],
        "charged_risk": reported["charged_risk"], "conditional_family_limit": reported["conditional_family_limit"],
        "ordered_reservations": [
            {"reservation": row["original"], "disposition": row["disposition"]} for row in rows
        ],
        "w49_attempts": [
            {"reservation": attempt["reservation"], "lineage_head": attempt["lineage_head"],
             "protocol": raw_digest(f"control producer {index}".encode()), "exposures": [],
             "disposition": row["disposition"], "decision_report": None}
            for index, (row, attempt) in enumerate(zip(rows, attempts, strict=True))
        ],
    })
    roles = {role: raw_digest(raw) for role, raw in documents.items()}
    files = {roles[role]: {"sha256": roles[role], "path": "objects/" + roles[role][7:], "bytes": len(raw)}
             for role, raw in documents.items()}
    candidate = {key: raw_digest(f"control {key}".encode())
                 for key in ("source_digest", "build_digest", "registry_digest")}
    manifest = canonical({
        "format": staging.FORMAT, "status": "OPEN", "scope": "DECLARED_SCOPE_ONLY", "candidate": candidate,
        "producer": staging.PRODUCER, "formal_intake": staging.INTAKE, "required_theorem": staging.THEOREM,
        "proof_declaration": staging.DECLARATIONS[-1], "roles": roles, "files": files, "kernel_checked": False,
        "wire_limits": {"bytes": 16384, "depth": 128, "nodes": 2000000, "stringChars": 8192},
    })
    originals = {roles[role]: raw for role, raw in documents.items()}
    if defect == "changed-bytes":
        originals[roles["issued_report"]] = report_issued[:-1] + b" "
    return manifest, originals, selection_pin, candidate


class CheckpointChargePreparation(unittest.TestCase):
    def prepare(self, defect=None, *, compact=False):
        manifest, originals, selection, candidate = publication_fixture(defect, compact=compact)
        return staging.prepare(
            manifest, expected_publication=raw_digest(manifest), expected_selection=selection,
            expected_candidate=candidate, original=lambda pin, size: originals[pin],
        )

    def test_stage_preserves_noncanonical_originals_and_owns_the_source(self):
        report, source, originals = self.prepare()
        self.assertEqual(report["scope"], "DECLARED_SCOPE_ONLY")
        self.assertEqual(report["charged_risk"], "1/15")
        self.assertEqual(report["conditional_family_limit"], "1/10")
        self.assertEqual([row["disposition"] for row in report["ordered_reservations"]],
                         ["failed", "completed", "withheld", "completed"])
        self.assertIsNone(report["reports"][1]["issued_reservation"])
        self.assertFalse(report["kernel_checked"] or report["global_hidden_study_completeness"]
                         or report["promotion_authorized"])
        self.assertNotEqual(report["owned_proof_source_sha256"], report["published_proof_source_sha256"])
        self.assertEqual(originals[report["published_proof_source_sha256"]], b"Uninterpreted publisher proof template")
        issued = report["publication_roles"]["issued_report"]
        self.assertTrue(originals[issued].endswith(b"\n"))
        self.assertIn(f'include_str "objects/{issued[7:]}"'.encode(), source)
        self.assertNotIn(b"Uninterpreted publisher proof template", source)

    def test_refuses_changed_originals_role_order_and_scope(self):
        for defect, suffix in (("changed-bytes", "DIGEST"), ("foreign-head", "CAPTURE"),
                               ("changed-sequence", "ATTEMPTS"), ("issued-as-declined", "ISSUANCE"),
                               ("retained-charges-omitted", "RESERVATIONS")):
            with self.subTest(defect=defect), self.assertRaisesRegex(VerificationError, "_ORIGINAL_" + suffix):
                self.prepare(defect)

    def test_stages_the_compact_exact_kernel_fixture(self):
        report, source, _ = self.prepare(compact=True)
        self.assertEqual(report["charged_risk"], "1/8")
        self.assertEqual(report["conditional_family_limit"], "1/4")
        self.assertEqual([row["disposition"] for row in report["ordered_reservations"]], ["completed"])
        self.assertIn(b"some (ordered, (1 / 8),\n        (1 / 4),", source)
        for claim, packet in (("request", "request"), ("issuing", "issuedReport"), ("declining", "declinedReport")):
            self.assertIn(f"private theorem {claim}_decoded".encode(), source)
            self.assertIn(f" {packet} limits = some ".encode(), source)
        self.assertEqual(source.count(b"valid := journal_valid"), 2)
        self.assertIn(b"admitted = some witnessed := check_eq_some witnessed", source)

    def test_retains_the_outer_manifest_and_the_signed_role_inventory(self):
        manifest, originals, selection, candidate = publication_fixture()
        with TemporaryDirectory() as folder:
            home = Path(folder).resolve()
            source = home / staging.MANIFEST
            source.write_bytes(manifest)
            objects = home / "objects"
            objects.mkdir()
            for pin, raw in originals.items():
                (objects / pin[7:]).write_bytes(raw)
            output = home / "owned"
            self.assertEqual(staging.main([
                "--publication", str(source), "--publication-sha256", raw_digest(manifest),
                "--selection-sha256", selection, "--candidate-source-sha256", candidate["source_digest"],
                "--checker-sha256", candidate["build_digest"], "--registry-sha256", candidate["registry_digest"],
                "--output", str(output),
            ]), 0)
            self.assertEqual((output / staging.MANIFEST).read_bytes(), manifest)
            self.assertEqual({path.name: path.read_bytes() for path in (output / "objects").iterdir()},
                             {pin[7:]: raw for pin, raw in originals.items()})
            report = decode((output / "preparation.json").read_bytes())
            self.assertEqual(report["owned_proof_source_sha256"], raw_digest((output / "CheckpointCharge.lean").read_bytes()))
