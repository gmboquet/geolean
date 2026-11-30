"""Controlled GeoLean-only checks of the installed R01 input and report wires."""

from contextlib import redirect_stdout
from io import StringIO
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from geolean.core import reservoir_r01_request as r01
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.reservoir_r01_comparison_proof import PROOF, stage
from tools.prepare_scicert_reservoir_r01_request import main


class Study:
    def __init__(self):
        self.originals, self.reads = {}, []
        self.checker = b"Reservoir R01 controlled source\n"
        self.candidate = {role + "_digest": raw_digest(role.encode()) for role in ("source", "build", "registry")}
        self.trust = raw_digest(b"controlled trust")
        target = {"sample_id": "s2", "well_id": "w2", "lab_id": "l2", "source_family": "blind",
                  "depth_datum": "top", "depth_m": ["80/1", "81/1"], "method": "assay",
                  "observable": "transformed-fraction", "unit": "1"}
        self.support = {"target": target, "formation": "unit-A", "checkpoint": "end"}
        module = r01.SOURCE.removesuffix(".py").replace("/", ".")
        self.request = {
            "format": "scicert-formal-proof-request/1", "task_id": r01.REQUEST, "interface": r01.INTERFACE,
            "case": r01.CASE, "regime_cell": r01.REGIME, "requested_handoff": r01.HANDOFF,
            "scicert_intake_task": r01.INTAKE, "wire_formats": dict(r01.WIRE),
            "scope": {"installed_candidate": None, "signed_charter_sha256": None, "adopted_model_sha256": None},
            "publication": {"task": r01.WITNESS, "required_roles": {key: list(roles) for key, roles in r01.WITNESS_ROLES.items()}},
            "upstream_receipts": [
                {"producer": identifier, "role": role} for identifier, role in zip(
                    r01.UPSTREAM, ("common support", "original comparison", "producer custody"), strict=True)],
            "source_builder": {"source": {"revision": "1" * 40, "path": r01.SOURCE,
                                          "sha256": raw_digest(self.checker), "bytes": len(self.checker)},
                               "declarations": [module + ".prepare_maturity_forecast", module + ".compare_maturity_reference"]},
        }
        self.control = self.put({"format": "scicert-joint-dated-control/1", "location": {"id": "control", "family": "dated"}})
        self.sample = self.put({"format": "scicert-source-rock-maturity-acquisition/1", "sample": "s1", "family": "sample",
                                "formation": "unit-A", "observable": "transformed-fraction", "method": "assay", "after_event": "end"})
        dated_model = self.put({"format": "scicert-joint-age-depth-histories/1", "histories": [{"id": "chrono"}]})
        calibration = self.put({"format": "scicert-shared-calibration-curve/1"})
        dated = self.put({"format": "scicert-joint-chronology-request/1", "request_id": "dated", "model": dated_model,
                          "calibration": calibration, "events": [{"id": "start"}, {"id": "end"}], "contrasts": [],
                          "controls": [{"id": "control", "source": self.control, "role": "fit"}]})
        self.thermal_model = self.put({"format": "scicert-source-rock-thermal-histories/1", "formation": "unit-A",
            "law": "first-order-Arrhenius/equilibrium-geothermal-gradient/1", "initial_unconverted_fraction": "1/1",
            "observable": "transformed-fraction", "observation_method": "assay", "histories": [{"id": "cold"}, {"id": "warm"}],
            "initial_organic_potential_kg_per_tonne": ["1/1", "1/1"]})
        self.fit = sorted(self.originals)
        self.thermal = self.put({"format": "scicert-basin-thermal-history-request/1", "request_id": "thermal", "formation": "unit-A",
            "chronology": dated, "model": self.thermal_model, "checkpoints_oldest_first": ["start", "end"],
            "observations": [{"sample": "s1", "source": self.sample, "family": "sample", "partition": "fit"}]})
        self.registration = {"format": r01.WIRE["registration"], **self.support, "issued_at_s": 100,
            "maximum_absolute_error": "1/10", "thermal_request_sha256": self.thermal, "fit_originals": self.fit,
            "fit_exposure": {self.control: {"well_id": None, "lab_id": None, "source_family": "dated"},
                             self.sample: {"well_id": "w1", "lab_id": "l1", "source_family": "sample"}}}
        self.withheld = self.put(b"unselected original held with the custodian\n")
        self.prediction = [["1/2", "3/5"]]
        self.error = ["0/1", "1/10"]
        self.decision = "WITHIN_TOLERANCE"
        self.forecast_changes = {}

    def put(self, value):
        raw = value if type(value) is bytes else canonical(value)
        pin = raw_digest(raw)
        self.originals[pin] = raw
        return pin

    def prepare(self):
        request = self.put(self.request)
        registration = self.put(self.registration)
        warm = {"fit_decision": "WITNESSED_COMPATIBLE", "prediction": self.prediction}
        cold = {"fit_decision": "DISCONFIRMED", "prediction": []}
        forecast = self.put({"format": r01.WIRE["forecast"], **self.support, "issued_at_s": 100,
            "registration_sha256": registration, "thermal_request_sha256": self.thermal,
            "scenarios": {"chrono": {"cold": cold, "warm": warm}}, **self.forecast_changes})
        assay = self.put({"format": r01.WIRE["measurement"], **self.support, "registration_sha256": registration,
                          "acquired_at_s": 110, "available_at_s": 115, "interval": ["1/2", "1/2"]})
        roles = {"proof_request": request, "registration": registration, "thermal_request": self.thermal,
                 "forecast": forecast, "assay": assay}
        protected = sorted((self.withheld, assay))
        selection = {"format": r01.SELECTION, "candidate": self.candidate, "regime_cell": r01.REGIME,
                     "checker_source_sha256": raw_digest(self.checker), "roles": roles,
                     "fit_originals": self.fit, "withheld": protected, "originals": {
                         pin: {"sha256": pin, "path": "originals/" + pin[7:]} for pin in {*roles.values(), *self.fit, *protected}}}
        review = {"format": r01.REVIEW, "status": "REJECTED" if self.decision == "OUTSIDE_TOLERANCE" else "OPEN",
                  "case_id": r01.CASE, "regime_cell": r01.REGIME, "endpoint": "source_maturity",
                  "candidate": self.candidate, "trust_snapshot_sha256": self.trust,
                  "original_roles": roles, "fit_original_sha256s": self.fit, "protected_original_sha256s": protected,
                  "checker_source_sha256": raw_digest(self.checker), "registered_proof_source_sha256": raw_digest(self.checker),
                  "registered_proof_source_matches": True, "formal_handoff_authenticated": False,
                  "field_qualification_established": False, "comparison": {
                      "format": r01.WIRE["result"], "status": "CONDITIONAL_MATURITY_COMPARISON", "decision": self.decision,
                      **self.support, "registration_sha256": registration, "forecast_sha256": forecast,
                      "measurement_sha256": assay, "measurement_interval": ["1/2", "1/2"], "maximum_absolute_error": "1/10",
                      "scenarios": {"chrono": {"cold": {"fit_decision": "DISCONFIRMED", "decision": "EXCLUDED_BY_FIT"},
                                                "warm": {**warm, "decision": self.decision, "absolute_error": self.error}}},
                      "fit_forecast_replayed": True, "forecast_custody_authenticated": False,
                      "observation_origin_authenticated": False, "field_qualification_established": False}}
        return selection, review

    def bind(self, selection, review, *, proof_pin=None):
        selected = canonical(selection)
        body = {**review, "selection_sha256": raw_digest(selected)}
        retained = canonical({**body, "result_sha256": raw_digest(canonical(body))})

        def read(ref, limit):
            self.reads.append(ref["sha256"])
            return self.originals[ref["sha256"]]

        return r01.bind(selected, retained, selection_sha256=raw_digest(selected), review_sha256=raw_digest(retained),
                        proof_request_sha256=proof_pin or selection["roles"]["proof_request"],
                        candidate=self.candidate, trust_sha256=self.trust, checker_source=self.checker, read_original=read)


class ReservoirRequestTests(unittest.TestCase):
    def test_cli_reopens_exact_files_without_requiring_unselected_protected_bytes(self):
        study = Study()
        selection, review = study.prepare()
        selected = canonical(selection)
        body = {**review, "selection_sha256": raw_digest(selected)}
        result = canonical({**body, "result_sha256": raw_digest(canonical(body))})
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "originals").mkdir()
            for pin, ref in selection["originals"].items():
                if pin != study.withheld:
                    (root / ref["path"]).write_bytes(study.originals[pin])
            (root / "selection.json").write_bytes(selected)
            (root / "review.json").write_bytes(result)
            (root / "source.py").write_bytes(study.checker)
            output = StringIO()
            with redirect_stdout(output):
                self.assertEqual(main([
                    "--selection", str(root / "selection.json"), "--selection-sha256", raw_digest(selected),
                    "--review", str(root / "review.json"), "--review-sha256", raw_digest(result),
                    "--checker-source", str(root / "source.py"), "--trust-sha256", study.trust,
                    "--proof-request-sha256", selection["roles"]["proof_request"],
                    "--proof-output", str(root / "proof"),
                    *[arg for key, pin in study.candidate.items() for arg in ("--" + key.replace("_", "-"), pin)],
                ]), 0)
            self.assertEqual(decode(output.getvalue().encode())["unopened_protected_sha256s"], [study.withheld])
            self.assertEqual((root / "proof" / "review.json").read_bytes(), result)
            self.assertEqual((root / "proof" / "assay.json").read_bytes(), study.originals[selection["roles"]["assay"]])
            self.assertIn(b"some Verdict.within", (root / "proof" / PROOF).read_bytes())

    def test_exact_binding_stays_open_and_protects_other_withheld_inputs(self):
        study = Study()
        choice, review = study.prepare()
        result = study.bind(choice, review)
        self.assertEqual(result["thermal_model_sha256"], study.thermal_model)
        self.assertEqual(result["projection_decision"], "WITHIN_TOLERANCE")
        self.assertIn(r01.WITNESS, result["required_external_tasks"])
        self.assertEqual(result["status"], "OPEN_ACTUAL_WITNESS_AND_PROOF_REQUIRED")
        self.assertNotIn(study.withheld, study.reads)
        self.assertEqual(study.reads[-1], choice["roles"]["assay"])

    def test_adverse_projection_is_retained_and_resealed_error_is_rejected(self):
        study = Study()
        study.prediction = [["7/10", "4/5"]]
        study.error = ["1/5", "3/10"]
        study.decision = "OUTSIDE_TOLERANCE"
        choice, review = study.prepare()
        self.assertEqual(study.bind(choice, review)["projection_decision"], study.decision)
        review["comparison"]["scenarios"]["chrono"]["warm"]["absolute_error"] = ["0/1", "0/1"]
        with self.assertRaisesRegex(VerificationError, "RESERVOIR_R01_REQUEST_REVIEW"):
            study.bind(choice, review)

    def test_stale_wire_and_foreign_proof_pin_precede_assay_access(self):
        study = Study()
        study.request["wire_formats"]["registration"] = "scicert-reservoir-r01-maturity-registration/1"
        choice, review = study.prepare()
        with self.assertRaisesRegex(VerificationError, "RESERVOIR_R01_REQUEST_PROOF"):
            study.bind(choice, review)
        self.assertNotIn(choice["roles"]["assay"], study.reads)
        with self.assertRaisesRegex(VerificationError, "RESERVOIR_R01_REQUEST_ANCHORS"):
            study.bind(choice, review, proof_pin=raw_digest(b"different proof request"))

    def test_heldout_or_mismatched_forecast_precedes_assay_access(self):
        study = Study()
        study.registration["fit_exposure"][study.sample]["lab_id"] = "l2"
        choice, review = study.prepare()
        with self.assertRaisesRegex(VerificationError, "RESERVOIR_R01_REQUEST_FIT_EXPOSURE"):
            study.bind(choice, review)
        self.assertNotIn(choice["roles"]["assay"], study.reads)

        study = Study()
        study.forecast_changes["checkpoint"] = "different-event"
        choice, review = study.prepare()
        with self.assertRaisesRegex(VerificationError, "RESERVOIR_R01_REQUEST_FORECAST_SUPPORT"):
            study.bind(choice, review)
        self.assertNotIn(choice["roles"]["assay"], study.reads)

    @unittest.skipUnless(os.environ.get("GEOLEAN_R01_LEAN"), "Needs the selected GeoLean proof environment")
    def test_kernel_checks_nonempty_union_and_refuses_resealed_optimistic_enclosure(self):
        study = Study()
        study.prediction = [["2/5", "9/20"], ["11/20", "3/5"]]
        study.error = ["1/20", "1/10"]
        selection, review = study.prepare()
        admitted = study.bind(selection, review)
        review["selection_sha256"] = admitted["selection_sha256"]
        review_raw = canonical({**review, "result_sha256": admitted["result_sha256"]})
        original = stage(admitted, study.originals, review_raw)

        # Rehash the forged review and selected result before presenting the bytes to Lean.
        review["comparison"]["scenarios"]["chrono"]["warm"]["absolute_error"] = ["1/20", "1/20"]
        forged_digest = raw_digest(canonical(review))
        forged = canonical({**review, "result_sha256": forged_digest})
        negative = stage({**admitted, "review_sha256": raw_digest(forged), "result_sha256": forged_digest}, study.originals, forged)
        negative[PROOF] = negative[PROOF].replace(
            b"(replay selected originals wireLimits).map Projection.decision = some Verdict.within",
            b"(replay selected originals wireLimits).isNone = true",
        )

        with TemporaryDirectory() as tmp:
            for label, files in (("accept", original), ("reject", negative)):
                directory = Path(tmp) / label
                directory.mkdir()
                for name, data in files.items():
                    (directory / name).write_bytes(data)
                process = subprocess.run([os.environ["GEOLEAN_R01_LEAN"], str(directory / PROOF)], cwd=directory,
                    capture_output=True, text=True, timeout=60)
                self.assertEqual(process.returncode, 0, process.stdout + process.stderr)
                self.assertIn("exact_original_comparison", process.stdout)
                self.assertNotIn("sorryAx", process.stdout)
