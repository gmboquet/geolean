"""Replay original rate and residence stages on a common deposition parameter."""

from fractions import Fraction
from math import factorial
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.reservoir_r01_comparison_proof import PROOF as COMPARISON, stage
from geolean.core.reservoir_r01_dose_proof import CONVERSION_DOCUMENTS, CONVERSION_PROOF, PROOF, RATE_PROOF, stage_dose
from test_reservoir_r01_request import Study


def _survival_reference(exponent):
    """Independent exact arithmetic for the controlled kinetic fixtures."""
    grid = 2 ** 192
    if exponent == 0:
        return Fraction(1), Fraction(1)
    if exponent >= 192:
        return Fraction(0), Fraction(1, grid)
    halvings = 0
    while exponent > 1:
        halvings += 1
        exponent /= 2
    partial = sum(exponent ** n / factorial(n) for n in range(33))
    remainder = exponent ** 33 / factorial(33) / (1 - exponent / 34)
    lo, hi = Fraction(1) / (partial + remainder), Fraction(1) / partial
    for step in range(halvings + 1):
        if step:
            lo, hi = lo * lo, hi * hi
        lo, hi = Fraction(grid * lo // 1, grid), Fraction(-(-grid * hi // 1), grid)
    return lo, hi


def _rate_reference(activation, temperature):
    lo, hi = _survival_reference(Fraction(activation, temperature))
    return lo / 3, hi / 3


def _wire_band(pair):
    return [f"{x.numerator}/{x.denominator}" for x in pair]


def fixture(*, exact_rates=False, exact_projection=False):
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
    activations = {"warm": 400, "cold": 96000} if exact_rates else {"warm": 300, "cold": 300}
    initial_mass = (Fraction(2), Fraction(3)) if exact_projection else (Fraction(1), Fraction(1))
    residual = Fraction(1, 3) if exact_projection else Fraction(0)
    histories = [{"id": model, "frequency_per_year": "1/3", "activation_temperature_K": f"{activation}/1",
        "observation_operator": {"intercept": "0/1", "slope": "1/1", "absolute_error": _wire_band((residual,))[0]},
        "stages": [{"older_event": older, "younger_event": younger, "burial_m": "100/1", "surface_K": f"{surface}/1",
                    "gradient_K_per_m": "1/10"}
                   for older, younger, surface in ((start, middle, 300), (middle, end, 490))]}
                 for model, activation in activations.items()]
    model = study.put({"format": "scicert-source-rock-thermal-histories/1", "formation": "unit-A",
        "law": "first-order-Arrhenius/equilibrium-geothermal-gradient/1", "initial_unconverted_fraction": "1/1",
        "observable": "transformed-fraction", "observation_method": "assay", "histories": histories,
        "initial_organic_potential_kg_per_tonne": _wire_band(initial_mass)})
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
        if exact_projection:
            low, high = map(Fraction, dose)
            converted = 1 - _survival_reference(low)[1], 1 - _survival_reference(high)[0]
            remaining = 1 - converted[1], 1 - converted[0]

            def potential(band):
                return _wire_band(amount * share for amount, share in zip(initial_mass, band, strict=True))

            observed = max(0, converted[0] - residual), min(1, converted[1] + residual)
            return {"dose": [dose], "converted_fraction": [_wire_band(converted)],
                    "unconverted_fraction": [_wire_band(remaining)], "converted_potential_kg_per_tonne": [potential(converted)],
                    "remaining_potential_kg_per_tonne": [potential(remaining)], "observed_index": [_wire_band(observed)]}
        # Only dose and the same observed-index projection are the audited result.
        enclosing = [["0/1", "1/1"]]
        return {"dose": [dose], "observed_index": forecast, "converted_fraction": enclosing,
                "unconverted_fraction": enclosing, "converted_potential_kg_per_tonne": enclosing,
                "remaining_potential_kg_per_tonne": enclosing}

    if exact_rates:
        rates = {model: [_rate_reference(activation, temperature) for temperature in (310, 500)]
                 for model, activation in activations.items()}
    else:
        fixed = [(Fraction(1, 12), Fraction(1, 6)), (Fraction(1, 6), Fraction(2, 9))]
        rates = {model: fixed for model in activations}
    ((lo_first, hi_first), (lo_second, hi_second)) = rates["warm"]
    first_horizon = _wire_band((lo_first, 3 * hi_first))
    final_horizon = _wire_band((min(3 * (lo_first + lo_second), lo_first + 5 * lo_second),
                                max(3 * (hi_first + hi_second), hi_first + 5 * hi_second)))
    beginning = horizon(first_horizon, [["0/1", "1/1"]])
    final = horizon(final_horizon, study.prediction)
    if exact_projection:
        low, high = map(Fraction, final["observed_index"][0])
        assay = Fraction(1, 2)
        study.prediction = final["observed_index"]
        study.error = _wire_band((max(0, low - assay, assay - high), max(abs(low - assay), abs(high - assay))))

    def scenario(model, fit, shapes, predictions):
        return {"temperature_kelvin": ["310/1", "500/1"], "rate_per_year": [_wire_band(row) for row in rates[model]],
                "predictions_after_fit": predictions, "heldout_measurements": {}, "fit_decision": fit,
                "fit_parameter_witness": ["0/1", "1/1"] if shapes else None, "fit_outer_polygons": shapes,
                "joint_fit_heldout_decision": "NO_MEASUREMENTS", "joint_parameter_witness": None, "joint_outer_polygons": []}

    report = {
        "format": "scicert-basin-thermal-history-result/1", "status": "OPEN", "resolution": "CONDITIONAL_MATURITY_EVALUATION",
        "request_id": "thermal", "request_sha256": study.thermal, "formation": "unit-A", "chronology": dated,
        "chronology_resolution": "CONDITIONAL_SUPPORT", "burial_chronology_support": "fit-dated-controls-only",
        "timeline_events": checkpoints, "model": model, "source_digests": study.fit, "observable": "transformed-fraction",
        "scenarios": {"chrono": {"warm": scenario("warm", "WITNESSED_COMPATIBLE", [[
            ["0/1", "0/1"], ["1/1", "0/1"], ["1/1", "2/1"], ["0/1", "2/1"]]], {
                middle: beginning, end: final}),
            "cold": scenario("cold", "DISCONFIRMED", [], {middle: {}, end: {}})}}, "observations": {},
        "shared_fit_or_tuned_heldout_families": [], "heldout_families_disjoint": False, "numerics": "controlled intervals",
        "initial_organic_potential_kg_per_tonne": _wire_band(initial_mass), "physical_law_calibration_established": False,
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
        self.assertIn(b"replayWithRates", dose[RATE_PROOF])
        self.assertIn(b"replayWithConversion", dose[CONVERSION_PROOF])
        with self.assertRaisesRegex(VerificationError, "RESERVOIR_R01_DOSE_PROOF"):
            stage_dose(binding, originals, raw + b" ", raw_digest(raw))

    @unittest.skipUnless(os.environ.get("GEOLEAN_R01_LEAN"), "Needs the selected GeoLean proof environment")
    def test_kernel_checks_originals_and_rejects_mixed_durations_and_divergent_forecast(self):
        binding, originals, review, report = fixture()
        raw = canonical(report)
        positive = stage_dose(binding, originals, raw, raw_digest(raw))

        def rejected():
            original = canonical(report)
            artifacts = stage_dose(binding, originals, original, raw_digest(original))
            proof = artifacts[PROOF]
            recurrence = proof.replace(b"replayDecoded originals expected = some ()", b"replayDecoded originals expected = none")
            artifacts[PROOF] = recurrence.replace(b"replay selected originals wireLimits = some ()",
                                                  b"replay selected originals wireLimits = none")
            return artifacts

        end = report["scenarios"]["chrono"]["warm"]["predictions_after_fit"]["end"]
        end["dose"] = [["7/12", "29/18"]]  # Wrongly selects independent y for each stage.
        mixed = rejected()
        end["dose"] = [["3/4", "23/18"]]
        end["observed_index"] = [["1/2", "2/3"]]  # Resealed thermal report selects a different forecast.
        divergent = rejected()
        cases = (("combined", {**stage(binding, originals, review), **positive}, (PROOF, COMPARISON)),
                 ("mixed", mixed, (PROOF,)), ("divergent", divergent, (PROOF,)))
        with TemporaryDirectory() as tmp:
            for label, materials, proofs in cases:
                root = Path(tmp) / label
                root.mkdir()
                for name, data in materials.items():
                    (root / name).write_bytes(data)
                for proof in proofs:
                    argv = [os.environ["GEOLEAN_R01_LEAN"], "-j", "1", "-M", "4096", str(root / proof)]
                    result = subprocess.run(argv, cwd=root, capture_output=True, text=True, timeout=60)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertNotIn("sorryAx", result.stdout)
                    self.assertNotIn("Lean.ofReduceBool", result.stdout)
                    self.assertIn("exact_original_dose" if proof == PROOF else "exact_original_comparison", result.stdout)

    @unittest.skipUnless(os.environ.get("GEOLEAN_R01_LEAN"), "Needs the selected GeoLean proof environment")
    def test_kernel_checks_rounded_range_reduction_and_saturation_from_originals(self):
        binding, originals, _, report = fixture(exact_rates=True)
        raw = canonical(report)
        accepted = stage_dose(binding, originals, raw, raw_digest(raw))

        # The dose-only replay accepts this disconfirmed arm's zero-width
        # enclosure. The exact rate proof still requires its physical upper bound.
        report["scenarios"]["chrono"]["cold"]["rate_per_year"][1] = ["0/1", "0/1"]
        narrowed = canonical(report)
        refused = stage_dose(binding, originals, narrowed, raw_digest(narrowed))
        rate_proof = refused[RATE_PROOF].replace(b"checkRateEnclosures expected = some ()",
                                                b"checkRateEnclosures expected = none")
        refused[RATE_PROOF] = rate_proof.replace(b"replayWithRates selected originals wireLimits = some ()",
                                                b"replayWithRates selected originals wireLimits = none")
        with TemporaryDirectory() as tmp:
            for case, files in (("production-rates", accepted), ("narrowed-cold-rate", refused)):
                root = Path(tmp) / case
                root.mkdir()
                for name, data in files.items():
                    (root / name).write_bytes(data)
                argv = [os.environ["GEOLEAN_R01_LEAN"], "-j", "1", "-M", "4096", str(root / RATE_PROOF)]
                result = subprocess.run(argv, cwd=root, capture_output=True, text=True, timeout=60)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertNotIn("sorryAx", result.stdout)
                self.assertNotIn("Lean.ofReduceBool", result.stdout)
                self.assertIn("exact_original_rates", result.stdout)

    @unittest.skipUnless(os.environ.get("GEOLEAN_R01_LEAN"), "Needs the selected GeoLean proof environment")
    def test_kernel_converts_original_dose_and_rejects_resealed_remaining_potential(self):
        binding, originals, _, report = fixture(exact_rates=True, exact_projection=True)
        raw = canonical(report)
        accepted = stage_dose(binding, originals, raw, raw_digest(raw))

        end = report["scenarios"]["chrono"]["warm"]["predictions_after_fit"]["end"]
        end["remaining_potential_kg_per_tonne"] = [["0/1", "0/1"]]
        raw = canonical(report)
        refused = stage_dose(binding, originals, raw, raw_digest(raw))
        check = refused[CONVERSION_PROOF].replace(b"replayConversionDecoded originals expected = some ()",
                                                  b"replayConversionDecoded originals expected = none")
        refused[CONVERSION_PROOF] = check.replace(b"replayWithConversion selected originals wireLimits = some ()",
                                                  b"replayWithConversion selected originals wireLimits = none")
        with TemporaryDirectory() as tmp:
            for case, files in (("converted", accepted), ("remaining-potential", refused)):
                root = Path(tmp) / case
                root.mkdir()
                for name, data in files.items():
                    (root / name).write_bytes(data)
                environment = dict(os.environ)
                environment["LEAN_PATH"] = os.pathsep.join((str(root), environment["LEAN_PATH"]))
                runner = [os.environ["GEOLEAN_R01_LEAN"], "-j", "1", "-M", "4096", f"--root={root}"]
                documents = root / CONVERSION_DOCUMENTS
                stages = ((["-o", str(documents.with_suffix(".olean")), str(documents)], "exactDocuments"),
                          ([str(root / CONVERSION_PROOF)], "exact_original_conversion"))
                for args, claim in stages:
                    result = subprocess.run([*runner, *args], cwd=root, env=environment,
                                            capture_output=True, text=True, timeout=60)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertNotIn("sorryAx", result.stdout)
                    self.assertNotIn("Lean.ofReduceBool", result.stdout)
                    self.assertIn(claim, result.stdout)
