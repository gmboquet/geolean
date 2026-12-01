#!/usr/bin/env python3
"""Bind the original U1334A census and forecasts to their exact Lean readout."""
import argparse
import csv
from fractions import Fraction
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path

PINS = {
    "PANGAEA.967480.tab": "5136a320e65a98dcc500c914e93f7345be80b34c6e59e08b0d53ff6feb33f3eb",
    "fit-sensitivity.json": "228be07a4102db42b78d5139c8dde968099b3e5035ecfeba062e95dd28c82b66",
    "focal-census-fit.csv": "934826f365fe0bb4217ec2ae4d65178b8efc19f4eb3a9b0034ba57ebf9eb03b8",
    "focal-count-comparison.json": "440417759fc5baeccf96bb51c479b0a12c7e7eef2d834c7d83e51befce121e3b",
    "focal-count-forecast.json": "ecdabf6060a4809250b156269062fb9ea1889fbeea412f4f89d9011a9c35aa9c",
    "magnetic-fit-transcription.csv": "32c1aa1325ade4ea8856cac3f829d2d49344c58d9d694c66475be8bcb82e94bd",
    "window-free-proxy-request.json": "bd55e967d97e9d39d961c2203e2fd5aa4130ac92db0a3a38386ceb99b9ebb380",
    "witness-selection.partial.json": "814d192cc29021b4b492ed2679880a7fce8f866e3ed79c76e54405baa07f3c94",
}
TARGET = "320-U1334A-10H-5,30-31"
DEPTH = Fraction("90.505")
ARMS = ("checkpoint", "magnetic_fit_only")


def pin(name):
    return "sha256:" + PINS[name]


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def reopen(folder):
    originals = {}
    for name, expected in PINS.items():
        raw = (folder / name).read_bytes()
        require(sha256(raw).hexdigest() == expected, f"changed original: {name}")
        originals[name] = raw
    return originals


def fit_rates(originals, selection):
    def rows(role):
        ref = selection["fit_originals"][role]
        name = Path(ref["path"]).name
        raw = originals[name]
        require(ref["sha256"] == pin(name) and ref["bytes"] == len(raw), f"changed fit role: {role}")
        return csv.DictReader(StringIO(raw.decode()))
    shallow, deep = rows("magnetic_fit_transcription")
    top, bottom = (Fraction(row["depth_best_csf_m"]) for row in (shallow, deep))
    young, old = (Fraction(row["published_timescale_ma"]) for row in (shallow, deep))
    require(top < DEPTH < bottom and young < old, "invalid magnetic fit bracket")
    boundary = (young + old) / 2
    counts = [[0, 0], [0, 0]]
    fit_ids = set()
    for row in rows("focal_census_fit_extract"):
        depth, sample = Fraction(row["depth_csf_m"]), row["sample_id"]
        require(top < depth < bottom and sample != TARGET and sample not in fit_ids, "invalid fit support")
        fit_ids.add(sample)
        age = young + (old - young) * (depth - top) / (bottom - top)
        band = counts[age >= boundary]
        fields = ("dentoglobigerina_venezuelana_count", "paragloborotalia_siakensis_count")
        focal, other = (int(row[name]) for name in fields)
        require(focal >= 0 and other >= 0 and focal + other > 0, "invalid fit effort")
        band[0] += focal
        band[1] += other
    require(all(sum(pair) > 0 for pair in counts), "empty fit age band")
    return boundary, counts, [Fraction(focal + 1, focal + other + 2) for focal, other in counts]


def weights_from_marginals(request, fit, boundary):
    require("time_windows" not in request and request["fossils"].count("[MASK]") == 1, "changed masked input")
    index = request["fossils"].index("[MASK]")
    require(Fraction(request["heights"][index]) == -DEPTH and Fraction(fit["target_height_m"]) == -DEPTH
            and fit["reserved_values_read"] is False
            and fit["inputs"]["request_sha256"] == pin("window-free-proxy-request.json"),
            "changed frozen marginal support")
    grid = list(map(Fraction, fit["age_grid_ma"]))
    require(0 <= grid[0] < boundary < grid[-1] and all(a < b for a, b in zip(grid, grid[1:])), "invalid age grid")
    weights = {}
    for arm in ARMS:
        report = fit["arms"][arm]
        mass = list(map(Fraction, report["target_marginal_probability"]))
        total = sum(mass)
        require(report["status"] == "CONDITIONAL_FORECAST" and len(mass) == len(grid)
                and all(p >= 0 for p in mass) and abs(total - 1) <= Fraction(1, 10**30),
                f"invalid original mass: {arm}")
        old = sum(p for age, p in zip(grid, mass, strict=True) if age >= boundary) / total
        weights[arm] = (1 - old, old)
    return weights


def census_readout(raw):
    lines = raw.decode().splitlines()
    header, = (line.split("\t") for line in lines if line.startswith("Event\tSample label\t"))
    require(header[10].startswith("Depth sed [m] (Site U1334 Depth (CSF-A)")
            and header[29:32] == ["Samp m [g]", "D. venezuelana [#]", "P. siakensis [#]"], "changed census columns")
    row, = (parts for line in lines if (parts := line.split("\t"))[1:2] == [TARGET])
    require(len(row) == len(header) and row[2:5] == ["320", "U1334", "A"] and Fraction(row[10]) == DEPTH,
            "changed census support")
    mass, focal, other = row[29:32]
    require(Fraction(mass) > 0 and all(x.isascii() and x.isdigit() for x in (focal, other)), "missing focal counts")
    return row[10], mass, int(focal), int(other)


def rat(value):
    value = Fraction(value)
    return f"({value.numerator} / {value.denominator})"


def render(originals):
    frozen, report, fit, selection = (
        json.loads(originals[name]) for name in ("focal-count-forecast.json", "focal-count-comparison.json",
                                                "fit-sensitivity.json", "witness-selection.partial.json")
    )
    request = json.loads(originals["window-free-proxy-request.json"], parse_float=Fraction)
    for name, role in (("fit-sensitivity.json", "forecast_sha256"), ("window-free-proxy-request.json", "request_sha256"),
                       ("witness-selection.partial.json", "selection_sha256")):
        require(frozen[role] == pin(name), f"wrong focal forecast origin: {role}")
    boundary, counts, rates = fit_rates(originals, selection)
    weights = weights_from_marginals(request, fit, boundary)
    require(frozen["reserved_sample_id"] == TARGET and Fraction(frozen["depth_csf_m"]) == DEPTH
            and frozen["reserved_values_read"] is False and frozen["fit_success_failure_by_age"] == counts
            and Fraction(frozen["boundary_ma"]) == boundary
            and list(map(Fraction, frozen["focal_probabilities_by_age"])) == rates, "changed frozen forecast scope")
    for arm, (young, old) in weights.items():
        forecast = frozen["arms"][arm]
        require((Fraction(forecast["younger_mass"]), Fraction(forecast["older_mass"])) == (young, old),
                f"changed frozen age mass: {arm}")
    depth, mass, focal, other = census_readout(originals["PANGAEA.967480.tab"])
    obs, comparison = report["released_focal_census"], report["conditional_comparison"]
    require(report["census_original_sha256"] == pin("PANGAEA.967480.tab")
            and report["forecast_sha256"] == pin("focal-count-forecast.json")
            and report["field_qualification_established"] is False
            and (obs["sample_id"], obs["depth_csf_m"], obs["sample_mass_g"], obs["successes"],
                 obs["other_focal_count"]) == (TARGET, depth, mass, focal, other)
            and comparison["eligible_effort"] == focal + other > 0, "changed reported census or forecast selection")
    observed_c, observed_m = (rat(comparison["observed_count_probability"][arm]) for arm in ARMS)
    ratio = rat(comparison["checkpoint_to_magnetic_probability_ratio"])
    expected_c, expected_m = (rat(frozen["arms"][arm]["expected_focal_fraction"]) for arm in ARMS)
    (cy, co), (my, mo) = (tuple(map(rat, weights[arm])) for arm in ARMS)
    (yf, yo), (of, oo) = counts
    provenance = "\n".join(f"-- {name}: {pin(name)}" for name in PINS)
    return f"""import GeoLean.OneStrata.R01.FocalCountLikelihood
import Mathlib.Tactic.NormNum

-- Generated by tools/replay_onestrata_u1334a_focal.py.
-- Sample {TARGET}, {depth} m CSF-A, {mass} g.
{provenance}
namespace GeoLean.OneStrata.R01.U1334AFocalOriginal

open FocalCountLikelihood

def youngRate : ℚ := smoothedRate {yf} {yo}
def oldRate : ℚ := smoothedRate {of} {oo}
def checkpointWeight : ℚ × ℚ := ({cy}, {co})
def magneticWeight : ℚ × ℚ := ({my}, {mo})
def youngPoint : ℚ := pointMass {focal} {other} youngRate
def oldPoint : ℚ := pointMass {focal} {other} oldRate
def checkpoint : ℚ := mixture checkpointWeight.1 checkpointWeight.2 youngPoint oldPoint
def magnetic : ℚ := mixture magneticWeight.1 magneticWeight.2 youngPoint oldPoint
def exactRatio : ℚ := {ratio}

theorem frozen_affine_mixtures :
    youngRate = {rat(rates[0])} ∧ oldRate = {rat(rates[1])} ∧
    0 ≤ checkpointWeight.1 ∧ 0 ≤ checkpointWeight.2 ∧
    checkpointWeight.1 + checkpointWeight.2 = 1 ∧
    0 ≤ magneticWeight.1 ∧ 0 ≤ magneticWeight.2 ∧
    magneticWeight.1 + magneticWeight.2 = 1 ∧
    mixture checkpointWeight.1 checkpointWeight.2 youngRate oldRate = {expected_c} ∧
    mixture magneticWeight.1 magneticWeight.2 youngRate oldRate = {expected_m} :=
  by decide +kernel

theorem observed_counts : ({focal} : ℕ) + {other} = {focal + other} := by decide +kernel

theorem exact_observed_probabilities :
    checkpoint = {observed_c} ∧ magnetic = {observed_m} ∧ 0 < magnetic ∧ magnetic < checkpoint :=
  by decide +kernel

theorem exact_likelihood_shift :
    checkpoint - magnetic =
      (checkpointWeight.1 - magneticWeight.1) * (youngPoint - oldPoint) := by
  have candidateNormalized : checkpointWeight.2 = 1 - checkpointWeight.1 := by decide +kernel
  have referenceNormalized : magneticWeight.2 = 1 - magneticWeight.1 := by decide +kernel
  unfold checkpoint magnetic
  rw [candidateNormalized, referenceNormalized]
  exact mixture_shift checkpointWeight.1 magneticWeight.1 youngPoint oldPoint

theorem exact_probability_ratio :
    checkpoint / magnetic = exactRatio ∧ (1 : ℚ) < exactRatio :=
  by decide +kernel

/-- The registered sampling law is a premise of this single-census comparison. -/
theorem negative_log_score_difference :
    (-19 / 1000 : ℝ) ≤ -Real.log (checkpoint : ℝ) + Real.log (magnetic : ℝ) ∧
    -Real.log (checkpoint : ℝ) + Real.log (magnetic : ℝ) ≤ (-18 / 1000 : ℝ) := by
  have magneticPositive : (0 : ℝ) < (magnetic : ℝ) := by
    exact_mod_cast exact_observed_probabilities.2.2.1
  have checkpointPositive : (0 : ℝ) < (checkpoint : ℝ) := by
    exact_mod_cast exact_observed_probabilities.2.2.1.trans exact_observed_probabilities.2.2.2
  have ratioExact : (checkpoint : ℝ) / (magnetic : ℝ) = (exactRatio : ℝ) := by
    exact_mod_cast exact_probability_ratio.1
  have lower : (-19 / 1000 : ℝ) ≤ 1 - (exactRatio : ℝ) := by
    norm_num [exactRatio]
  have upper : (exactRatio : ℝ)⁻¹ - 1 ≤ (-18 / 1000 : ℝ) := by
    norm_num [exactRatio]
  have score := score_bounds checkpointPositive magneticPositive ratioExact
  exact ⟨lower.trans score.1, score.2.trans upper⟩

#print axioms frozen_affine_mixtures
#print axioms observed_counts
#print axioms exact_observed_probabilities
#print axioms exact_likelihood_shift
#print axioms exact_probability_ratio
#print axioms negative_log_score_difference

end GeoLean.OneStrata.R01.U1334AFocalOriginal
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("originals", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = render(reopen(args.originals))
    with args.output.open("x") as out:
        out.write(result)


if __name__ == "__main__":
    main()
