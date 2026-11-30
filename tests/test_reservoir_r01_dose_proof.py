"""Replay two affine residence stages with a common deposition parameter."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.reservoir_r01_comparison_proof import PROOF as COMPARISON, stage
from geolean.core.reservoir_r01_dose_proof import PROOF, stage_dose
from test_reservoir_r01_request import Study


def fixture():
    study = Study()
    start, middle, end = "start", "middle", "end"
    checkpoints = [start, middle, end]

    def location(event, family):
        return {"id": event, "section": event, "depth": "0/1", "side": "unique", "family": family}

    # Residence stages are 3-y and 3+y at the same ordinate y in [0,2].
    sections = {event: [{"depth": ["0/1", "1/1"], "start_age": [f"{age}/1", f"{slope}/1"],
                        "end_age": [f"{age+1}/1", f"{slope}/1"], "contact": "top"}]
                for event, age, slope in ((start, 6, 1), (middle, 3, 2), (end, 0, 1))}
    chrono = study.put({"format": "scicert-joint-age-depth-histories/1", "time_axis": "calendar-year-BP1950",
        "depth_axis": "metre-positive-down", "deposition_parameter": "y", "parameter_range": ["0/1", "2/1"],
        "histories": [{"id": "chrono", "sections": sections}]})
    calibration = study.put({"format": "scicert-shared-calibration-curve/1", "axis": "calendar-year-BP1950",
        "calibration_parameter": "x", "knots": ["0/1", "1/1"], "groups": {"radiometric": ["0/1", "0/1"]}})
    date = study.put({"format": "scicert-joint-dated-control/1", "axis": "calendar-year-BP1950",
        "location": {**location(start, "dated"), "id": "calibration-point"}, "observation": ["6/1", "8/1"],
        "group": "radiometric"})
    dated = study.put({"format": "scicert-joint-chronology-request/1", "request_id": "scope-dated",
        "model": chrono, "calibration": calibration, "controls": [{"id": "calibration-point", "source": date, "role": "fit"}],
        "events": [location(event, "event-" + event) for event in checkpoints],
        "contrasts": [{"id": "total", "left": start, "right": end}]})
    histories = [{"id": model, "frequency_per_year": "1/3", "activation_temperature_K": "300/1",
        "observation_operator": {"intercept": "0/1", "slope": "1/1", "absolute_error": "0/1"},
        "stages": [{"older_event": older, "younger_event": younger, "burial_m": "100/1", "surface_K": f"{surface}/1",
                    "gradient_K_per_m": "1/10"}
                   for older, younger, surface in ((start, middle, 300), (middle, end, 490))]}
                 for model in ("warm", "cold")]
    model = study.put({"format": "scicert-source-rock-thermal-histories/1", "formation": "unit-A",
        "law": "first-order-Arrhenius/equilibrium-geothermal-gradient/1", "initial_unconverted_fraction": "1/1",
        "observable": "transformed-fraction", "observation_method": "assay", "histories": histories,
        "initial_organic_potential_kg_per_tonne": ["1/1", "1/1"]})
    study.fit = sorted((chrono, calibration, date, dated, model, study.sample))
    study.thermal = study.put({"format": "scicert-basin-thermal-history-request/1", "request_id": "thermal",
        "formation": "unit-A", "chronology": dated, "model": model, "checkpoints_oldest_first": checkpoints,
        "observations": [{"sample": "s1", "source": study.sample, "family": "sample", "partition": "fit"}]})
    study.registration.update(thermal_request_sha256=study.thermal, fit_originals=study.fit)
    study.registration["fit_exposure"][date] = study.registration["fit_exposure"].pop(study.control)
    study.prediction = [["1/2", "3/4"]]
    study.error = ["0/1", "1/4"]
    study.decision = "UNRESOLVED"

    def horizon(dose, forecast):
        # Only dose and the same observed-index projection are the audited result.
        enclosing = [["0/1", "1/1"]]
        return {"dose": [dose], "observed_index": forecast, "converted_fraction": enclosing,
                "unconverted_fraction": enclosing, "converted_potential_kg_per_tonne": enclosing,
                "remaining_potential_kg_per_tonne": enclosing}

    def scenario(fit, shapes, predictions):
        return {"temperature_kelvin": ["310/1", "500/1"], "rate_per_year": [["1/12", "1/6"], ["1/6", "2/9"]],
                "predictions_after_fit": predictions, "heldout_measurements": {}, "fit_decision": fit,
                "fit_parameter_witness": ["0/1", "1/1"] if shapes else None, "fit_outer_polygons": shapes,
                "joint_fit_heldout_decision": "NO_MEASUREMENTS", "joint_parameter_witness": None, "joint_outer_polygons": []}

    report = {
        "format": "scicert-basin-thermal-history-result/1", "status": "OPEN", "resolution": "CONDITIONAL_MATURITY_EVALUATION",
        "request_id": "thermal", "request_sha256": study.thermal, "formation": "unit-A", "chronology": dated,
        "chronology_resolution": "CONDITIONAL_SUPPORT", "burial_chronology_support": "fit-dated-controls-only",
        "timeline_events": checkpoints, "model": model, "source_digests": study.fit, "observable": "transformed-fraction",
        "scenarios": {"chrono": {"warm": scenario("WITNESSED_COMPATIBLE", [[
            ["0/1", "0/1"], ["1/1", "0/1"], ["1/1", "2/1"], ["0/1", "2/1"]]], {
                middle: horizon(["1/12", "1/2"], [["0/1", "1/1"]]), end: horizon(["3/4", "23/18"], study.prediction)}),
            "cold": scenario("DISCONFIRMED", [], {middle: {}, end: {}})}}, "observations": {},
        "shared_fit_or_tuned_heldout_families": [], "heldout_families_disjoint": False, "numerics": "controlled intervals",
        "initial_organic_potential_kg_per_tonne": ["1/1", "1/1"], "physical_law_calibration_established": False,
        "native_kernel_checked": False, "charge_migration_established": False, "organic_facies_deposition_established": False,
        "source_rock_presence_established": False, "trap_seal_preservation_established": False,
        "reservoir_presence_established": False, "production_established": False, "qualification_status": "NOT_QUALIFIED",
    }
    selection, review = study.prepare()
    binding = study.bind(selection, review)
    body = {**review, "selection_sha256": binding["selection_sha256"], "result_sha256": binding["result_sha256"]}
    return binding, study.originals, canonical(body), report


class ReservoirDoseTests(unittest.TestCase):
    def test_shared_forecast_and_external_execution_report_pins(self):
        binding, originals, review, report = fixture()
        raw = canonical(report)
        dose = stage_dose(binding, originals, raw, raw_digest(raw))
        comparison = stage(binding, originals, review)
        for role in ("registration.json", "forecast.json"):
            self.assertEqual(dose[role], comparison[role])
        self.assertEqual(dose["thermal-report.json"], raw)
        with self.assertRaisesRegex(VerificationError, "RESERVOIR_R01_DOSE_PROOF"):
            stage_dose(binding, originals, raw + b" ", raw_digest(raw))

    @unittest.skipUnless(os.environ.get("GEOLEAN_R01_LEAN"), "Needs the selected GeoLean proof environment")
    def test_lean_rejects_independent_duration_mix_and_divergent_forecast(self):
        binding, originals, review, report = fixture()
        raw = canonical(report)
        positive = stage_dose(binding, originals, raw, raw_digest(raw))

        def restage():
            original = canonical(report)
            return stage_dose(binding, originals, original, raw_digest(original))

        end = report["scenarios"]["chrono"]["warm"]["predictions_after_fit"]["end"]
        end["dose"] = [["7/12", "29/18"]]  # Wrongly selects independent y for each stage.
        mixed = restage()
        end["dose"] = [["3/4", "23/18"]]
        end["observed_index"] = [["1/2", "2/3"]]  # Resealed thermal report selects a different forecast.
        divergent = restage()
        cases = (("combined", {**stage(binding, originals, review), **positive}, "true"),
                 ("mixed", mixed, "false"), ("divergent", divergent, "false"))
        with TemporaryDirectory() as tmp:
            for label, materials, expected in cases:
                root = Path(tmp) / label
                root.mkdir()
                for name, data in materials.items():
                    (root / name).write_bytes(data)
                # Run the owned checker with Lean's evaluator for the multi-document fixture.
                source = materials[PROOF].decode("utf-8")
                start, audit = source.index("theorem exact_original_dose"), source.index("#print axioms")
                probe = source[:start] + "#eval (replay selected originals wireLimits).isSome\n\n" + source[audit:]
                probe = probe.replace("#print axioms exact_original_dose\n", "")
                (root / "Evaluate.lean").write_text(probe, encoding="utf-8")
                for proof in ("Evaluate.lean", COMPARISON) if label == "combined" else ("Evaluate.lean",):
                    result = subprocess.run([os.environ["GEOLEAN_R01_LEAN"], str(root / proof)], cwd=root,
                                            capture_output=True, text=True, timeout=60)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertNotIn("sorryAx", result.stdout)
                    if proof == "Evaluate.lean":
                        self.assertIn(expected, result.stdout.splitlines())
