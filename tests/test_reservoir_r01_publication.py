"""Exercise the exact deposited archive without executing any SciCert code."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core import reservoir_r01_publication as publication
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.reservoir_r01_dose_proof import PROOF as DOSE_PROOF
from test_reservoir_r01_request import Study
from tools.prepare_scicert_reservoir_r01_publication import main


class Package:
    def __init__(self, *, corrupt_transfer=False, escaped_source=False):
        study = Study()
        trust_core = {"as_of": 110, "expires_at": 130, "issuers": {}, "withdrawn": [], "advisories": []}
        trust_raw = canonical({key: trust_core[key] for key in ("as_of", "expires_at", "issuers")})
        study.trust = raw_digest(b"scicert-core/0.2\0" + canonical(trust_core))
        self.study = study
        selection, review = study.prepare()
        if escaped_source:
            selection["originals"][selection["roles"]["assay"]]["path"] = "../other-assay"
        selected = canonical(selection)

        def complete_report(input_pin, body):
            report = {**body, "selection_sha256": input_pin}
            result_pin = raw_digest(canonical(report))
            return result_pin, canonical({**report, "result_sha256": result_pin})

        old_result, source_review = complete_report(raw_digest(selected), review)
        portable = canonical({**selection, "originals": {pin: {"path": pin[7:], "sha256": pin}
                                                          for pin in selection["originals"]}})
        if corrupt_transfer:
            review["comparison"]["maximum_absolute_error"] = "1/100"
        new_result, portable_review = complete_report(raw_digest(portable), review)
        documents = {"candidate": canonical(study.candidate), "trust": trust_raw, "checker_source": study.checker,
                     "source_selection": selected, "source_review": source_review, "selection": portable,
                     "review": portable_review}
        roles = {name: raw_digest(raw) for name, raw in documents.items()}
        opened = set(selection["originals"]) - {study.withheld}
        self.objects = {**{pin: study.originals[pin] for pin in opened}, **{roles[name]: raw for name, raw in documents.items()}}
        self.manifest = {"format": publication.FORMAT, "witness_task": publication.r01.WITNESS,
            "proof_binding_task": publication.r01.BIND, "scope": publication.r01.REGIME,
            "candidate": study.candidate, "trust_snapshot_sha256": study.trust,
            "proof_request_sha256": selection["roles"]["proof_request"], "roles": roles,
            "files": {pin: {"path": "objects/" + pin[7:], "sha256": pin, "bytes": len(raw)} for pin, raw in self.objects.items()},
            "original_roles": selection["roles"], "opened_original_sha256s": sorted(opened),
            "withheld_unpublished_sha256s": [study.withheld], "source_result_sha256": old_result,
            "result_sha256": new_result, "decision": study.decision,
            "formal_handoff_authenticated": False, "field_qualification_established": False}
        self.reads = []

    def read(self, pin, size):
        self.reads.append(pin)
        return self.objects[pin]

    def bind(self, **options):
        raw = canonical(self.manifest)
        arguments = {"publication_sha256": raw_digest(raw), "proof_request_sha256": self.manifest["proof_request_sha256"],
                     "candidate": self.study.candidate, "trust_sha256": self.study.trust, "original": self.read}
        return publication.bind(raw, **{**arguments, **options})

    def cli_arguments(self, archive, staged):
        (archive / "objects").mkdir(parents=True)
        for pin, original in self.objects.items():
            (archive / "objects" / pin[7:]).write_bytes(original)
        raw = canonical(self.manifest)
        manifest = archive / publication.MANIFEST
        manifest.write_bytes(raw)
        args = ["--publication", str(manifest), "--publication-sha256", raw_digest(raw), "--proof-request-sha256",
                self.manifest["proof_request_sha256"], "--trust-sha256", self.study.trust, "--proof-output", str(staged)]
        for key, pin in self.study.candidate.items():
            args += ["--" + key.replace("_", "-"), pin]
        return args


class ReservoirPublicationTests(unittest.TestCase):
    def test_closed_archive_reopens_and_keeps_unselected_original_sealed(self):
        package = Package()
        result, objects, review = package.bind()
        self.assertEqual(set(package.reads), set(objects))
        self.assertNotIn(package.study.withheld, package.reads)
        self.assertTrue(result["publication_originals_bound"])
        self.assertFalse(result["upstream_handoff_authenticated"])
        self.assertEqual(result["result_sha256"], decode(review)["result_sha256"])

    def test_changed_projection_refuses_even_when_the_portable_result_is_resealed(self):
        with self.assertRaisesRegex(VerificationError, "RESERVOIR_R01_PUBLICATION_TRANSLATION"):
            Package(corrupt_transfer=True).bind()

    def test_restricted_original_never_opens(self):
        package = Package()
        denied = package.manifest["original_roles"]["assay"]
        with self.assertRaisesRegex(VerificationError, "RESERVOIR_R01_PUBLICATION_BINDING"):
            package.bind(unavailable=frozenset({denied}))
        self.assertEqual(package.reads, [])

    def test_content_addressed_copy_cannot_hide_an_escaped_source_path(self):
        with self.assertRaisesRegex(VerificationError, "RESERVOIR_R01_REQUEST_SELECTION"):
            Package(escaped_source=True).bind()

    def test_archived_cli_stages_the_native_inputs_and_refuses_extra_files(self):
        fixture = Package()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            archive = root / "archive"
            staged = root / "prepared"
            args = fixture.cli_arguments(archive, staged)
            with redirect_stdout(StringIO()):
                self.assertEqual(main(args), 0)
            self.assertEqual((staged / "assay.json").read_bytes(), fixture.objects[fixture.manifest["original_roles"]["assay"]])
            (archive / "objects" / fixture.study.withheld[7:]).write_bytes(b"forbidden unselected addition")
            with redirect_stderr(StringIO()) as failure, self.assertRaises(SystemExit):
                main(args)
            self.assertIn("RESERVOIR_R01_PUBLICATION_DIRECTORY", failure.getvalue())

    def test_archived_cli_stages_the_dose_against_the_same_forecast(self):
        fixture = Package()
        roles = fixture.manifest["original_roles"]
        with TemporaryDirectory() as directory:
            root = Path(directory)
            staged = root / "prepared"
            args = fixture.cli_arguments(root / "archive", staged)
            with redirect_stderr(StringIO()) as failure, self.assertRaises(SystemExit):
                main(args + ["--thermal-report", str(root / "never-opened"), "--thermal-report-sha256", fixture.study.withheld])
            self.assertIn("RESERVOIR_R01_PUBLICATION_THERMAL_REPORT", failure.getvalue())
            self.assertFalse(staged.exists())
            raw = canonical({"format": "scicert-basin-thermal-history-result/1", "request_sha256": roles["thermal_request"]})
            report = root / "report.json"
            report.write_bytes(raw)
            with redirect_stdout(StringIO()):
                self.assertEqual(main(args + ["--thermal-report", str(report), "--thermal-report-sha256", raw_digest(raw)]), 0)
            self.assertEqual((staged / "thermal-report.json").read_bytes(), raw)
            self.assertEqual((staged / "forecast.json").read_bytes(), fixture.objects[roles["forecast"]])
            self.assertTrue((staged / DOSE_PROOF).is_file())
