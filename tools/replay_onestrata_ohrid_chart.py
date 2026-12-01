#!/usr/bin/env python3
"""Render the checked Lake Ohrid R01 chart without reading held outcomes."""
import argparse
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import struct
from xml.etree import ElementTree
from zipfile import ZipFile

from check_onestrata_ohrid_source_selection import (
    SELECTION, SHEET, census_depths, check, read_original, require, selected_isochrones,
)


FIT = SELECTION.with_name("fit-control-observations.json")
SITE = "ICDP5045-1 (DEEP)"
DATUM = "metres composite depth (mcd)"
FORECAST_PINS = {
    "sealed/forecast-inputs.json": "3e98e1e09a75b1972c65f69ef396e69223666bad6d24ef8cdd3b3a066d3cc7d6",
    "observed/unwindowed-checkpoint-marginals.json": "9c46216175071a29f0aeb80a32ff74dd3eff03b0ff5eb6f3717cddff9b3e5ebb",
    "observed/forecast-observation.json": "ed59cde4501e3b21ba73049a807fb8d187b559dc74878f1673d5ad27dd624f39",
}


def rat(value):
    exact = Fraction(value)
    return f"({exact.numerator} / {exact.denominator})"


def workbook_heading(raw):
    with ZipFile(BytesIO(raw)) as workbook:
        strings = ElementTree.fromstring(workbook.read("xl/sharedStrings.xml"))
        sheet = ElementTree.fromstring(workbook.read("xl/worksheets/sheet1.xml"))
    ref = sheet.findtext(".//x:c[@r='H1']/x:v", namespaces=SHEET)
    return "".join(strings[int(ref)].itertext())


def observed_chart(forecast):
    payload = {}
    for name, expected in FORECAST_PINS.items():
        raw = (forecast / name).read_bytes()
        require(sha256(raw).hexdigest() == expected, f"changed producer original: {name}")
        payload[name] = json.loads(raw)
    frozen, marginals, observed = payload.values()
    require(frozen["source_selection_sha256"] == "sha256:" + sha256(SELECTION.read_bytes()).hexdigest()
            and frozen["fit_control_sha256"] == "sha256:" + sha256(FIT.read_bytes()).hexdigest(),
            "producer used another source selection or control")
    inputs = f'sha256:{FORECAST_PINS["sealed/forecast-inputs.json"]}'
    require(observed["input_sha256"] == marginals["input_sha256"] == inputs
            and observed["marginals_sha256"] == f'sha256:{FORECAST_PINS["observed/unwindowed-checkpoint-marginals.json"]}'
            and set(observed["forward_arguments"]) == {"attention_mask", "compute_time", "height", "input_ids", "return_logits"},
            "the observed forward must bind the exact unwindowed requests and marginals")
    targets = ("date_target", "fossil_target")
    require(set(frozen["requests"]) == set(marginals["targets"]) == set(targets), "wrong target roster")
    charts, contexts = {}, []
    for role in targets:
        ask, got = frozen["requests"][role], marginals["targets"][role]
        zo = [i for i, token in enumerate(ask["fossils"]) if token == "[MASK]"]
        require(set(ask) == {"fossils", "heights_m"} and len(zo) == 1 and zo[0] == 9
                and len(ask["fossils"]) == len(ask["heights_m"]) == 22,
                f"wrong mask or context for {role}")
        slot = zo[0]
        heights = list(map(Fraction, ask["heights_m"]))
        require(all(a < b for a, b in zip(heights, heights[1:]))
                and Fraction(got["height_m"]) == heights[slot]
                and got["mask_position_one_based"] == slot + 1 and got["input_occurrences"] == len(heights),
                f"wrong observed target coordinate: {role}")
        context = list(zip(ask["fossils"], heights, strict=True))
        contexts.append(context[:slot] + context[slot + 1:])
        packed = struct.pack(">f", float(heights[slot]))
        encoded, = struct.unpack(">f", packed)
        require(float(got["height_word_as_decimal_m"]) == encoded,
                f"the observed f32 position disagrees with the frozen support: {role}")
        charts[role] = (heights[slot], Fraction(encoded), packed.hex())
    require(contexts[0] == contexts[1], "the masked runs have different fit context")
    return charts


def render(data, checkpoint, forecast):
    selected = check(data, checkpoint)
    selection = json.loads(SELECTION.read_bytes())
    fit = json.loads(FIT.read_bytes())
    originals = selection["originals"]
    require(selection["section"] == SITE and selection["depth_datum"] == DATUM, "wrong composed section datum")
    tephra = read_original(data, originals["tephra_overview"])
    census = read_original(data, originals["diatom_counts"])
    lab = read_original(data, originals["v5_laboratory"]).split(b"*/", 1)[0]
    glass = read_original(data, originals["v5_core_glass"]).split(b"*/", 1)[0]
    require(workbook_heading(tephra) == "Position of isochrone (mcd)",
            "the selected workbook column must carry the isochrone in mcd")
    require(b"upper 446.65 mcd" in census.split(b"*/", 1)[0], "the census lost its published composite-depth context")
    require(b"tephra OH-DP-2669" in glass and b"Event(s):\tICDP5045-1 (DEEP)" in glass,
            "the glass original must name the selected DEEP isochrone")
    require(b"Argon-40/Argon-39 data of tephra V5 from the Montalbano Jonico section" in lab
            and b"Age, dated [ka]" in lab and b"COMMENT: 1 sigma" in lab,
            "the lab original must name the external V5 deposit and distinguish its age unit and uncertainty")
    require(fit["age_unit"] == "Ma" and fit["depth_unit"] == "mcd" and fit["role"] == "fit-only",
            "the fit age or depth unit changed")
    date, fossil = selection["date_target"], selection["fossil_target"]
    controls = selection["fit_date_controls"]
    horizons = [row["horizon"] for row in [*controls, date]]
    isochrones = selected_isochrones(tephra, set(horizons))
    shallow, deep, tephra_depth = (isochrones[name][1] for name in horizons)
    fossil_depth = Decimal(selected["fossil_depth_mcd"])
    depths = census_depths(census, fossil["focal_column"])
    # Retain bounding neighbours in the proof as well as the complete public depth roster.
    previous_depth = max(depth for depth in depths if depth < fossil_depth)
    next_depth = min(depth for depth in depths if depth > fossil_depth)
    for original, normalized in zip(controls, fit["controls"], strict=True):
        require(original["horizon"] == normalized["horizon"]
                and Decimal(original["depth_mcd"]) == Decimal(normalized["depth"]),
                "the laboratory fit normalization uses different isochrones")
    pins = {
        "source-selection.json": sha256(SELECTION.read_bytes()).hexdigest(),
        "fit-control-observations.json": sha256(FIT.read_bytes()).hexdigest(),
        **{role: ref["sha256"] for role, ref in originals.items()},
        **FORECAST_PINS,
    }
    identities = "\n".join(f"-- {role}: sha256:{digest}" for role, digest in pins.items())
    require(all(Fraction(depth) * 100 == int(depth * 100) for depth in depths), "census depth precision changed")
    centimetres = [str(int(depth * 100)) for depth in depths]
    rows = ",\n  ".join(", ".join(centimetres[i:i + 18]) for i in range(0, len(centimetres), 18))
    chosen_cm = int(fossil_depth * 100)
    (date_input, date_encoded, date_word), (count_input, count_encoded, count_word) = observed_chart(forecast).values()
    require((date_input, count_input) == (-Fraction(tephra_depth), -Fraction(fossil_depth)),
            "the observed producer does not use the exact selected mcd coordinates")
    depth_gap = rat(abs(Fraction(tephra_depth) - Fraction(fossil_depth)))
    first_fit, second_fit = fit["controls"]
    return f"""import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

/-! Original Lake Ohrid R01 chart and measurement supports.
The host authenticates public input bytes and extracts only role labels and depths.
Scientific datum correspondence is grounded in the selected DEEP publications. -/
{identities}
namespace GeoLean.OneStrata.R01.LakeOhridChart

set_option maxRecDepth 4096
set_option maxHeartbeats 0

inductive ObservationRole where
  | externalV5Date
  | diatomFocalCount
  deriving DecidableEq

structure Support where
  sectionName : String
  datum : String
  depthMcd : ℚ
  role : ObservationRole
  targetIdentity : String
  measurementSource : String
  deriving DecidableEq

def producerHeight (positiveDownMetres : ℚ) : ℚ := -positiveDownMetres
def ageMa (ageKa : ℚ) : ℚ := ageKa / 1000
def separation (first second : ℚ) : ℚ := |first - second|

def dating : Support :=
  ⟨"{SITE}", "{DATUM}", {rat(tephra_depth)}, .externalV5Date,
    "{date["horizon"]}/{date["sample"]}", "PANGAEA.901053/Montalbano Jonico V5"⟩
def count : Support :=
  ⟨"{SITE}", "{DATUM}", {rat(fossil_depth)}, .diatomFocalCount,
    "{fossil["focal_column"]}", "PANGAEA.934402/ICDP5045-1 (DEEP)"⟩
def shallow : ℚ := {rat(shallow)}
def deep : ℚ := {rat(deep)}

def censusDepthsCm : List ℕ := [
  {rows}]

theorem chart_inverse_and_orientation (first second : ℚ) :
    -producerHeight first = first ∧ (producerHeight second < producerHeight first ↔ first < second) := by
  unfold producerHeight
  exact ⟨neg_neg first, neg_lt_neg_iff⟩

theorem same_datum_distinct_roles :
    dating.sectionName = count.sectionName ∧ dating.datum = count.datum ∧
    dating.role ≠ count.role ∧ dating.measurementSource ≠ count.measurementSource ∧
    dating.depthMcd ≠ count.depthMcd := by decide +kernel

theorem exact_producer_target_heights :
    producerHeight dating.depthMcd = {rat(date_input)} ∧
    producerHeight count.depthMcd = {rat(count_input)} ∧
    producerHeight deep < producerHeight count.depthMcd ∧
    producerHeight count.depthMcd < producerHeight dating.depthMcd ∧
    producerHeight dating.depthMcd < producerHeight shallow := by decide +kernel

-- The two observed single-precision words are {date_word} and {count_word}.
theorem observed_encoding_preserves_distinct_support :
    separation (producerHeight dating.depthMcd) {rat(date_encoded)} < 1 / 50000 ∧
    separation (producerHeight count.depthMcd) {rat(count_encoded)} < 1 / 50000 ∧
    ({rat(count_encoded)} : ℚ) < {rat(date_encoded)} := by decide +kernel

theorem original_support_gap :
    separation dating.depthMcd count.depthMcd = {depth_gap} ∧
    separation (producerHeight dating.depthMcd) (producerHeight count.depthMcd) = {depth_gap} ∧
    {rat(previous_depth)} < dating.depthMcd ∧ count.depthMcd < {rat(next_depth)} := by decide +kernel

def censusDepthM (depthCm : ℕ) : ℚ := (depthCm : ℚ) / 100

theorem original_unique_nearby_count :
    censusDepthsCm.length = 350 ∧
    censusDepthsCm.filter (fun depth => decide (separation dating.depthMcd (censusDepthM depth) ≤ {depth_gap})) =
      [{chosen_cm}] ∧ censusDepthM {chosen_cm} = count.depthMcd := by decide +kernel

theorem fit_age_units_and_checkpoint_spacing :
    ageMa 496 = {rat(first_fit["nominal_age"])} ∧
    ageMa 9 = {rat(first_fit["reported_two_sigma_radius"])} ∧
    ageMa (7919 / 10) = {rat(second_fit["nominal_age"])} ∧
    ageMa (19 / 10) = {rat(second_fit["reported_two_sigma_radius"])} ∧
    ageMa 100 = {rat(selected["grid_step_ma"])} := by decide +kernel

/-- The supports carry their distinct observation roles through chart ingress. -/
def admitsSupport (expected observed : Support) : Bool := decide (expected = observed)

theorem admit_exact_refuse_substituted_observation :
    admitsSupport dating dating = true ∧ admitsSupport count count = true ∧
    admitsSupport dating count = false ∧ admitsSupport count dating = false ∧
    admitsSupport count {{ count with depthMcd := dating.depthMcd }} = false := by decide +kernel

#print axioms chart_inverse_and_orientation
#print axioms same_datum_distinct_roles
#print axioms exact_producer_target_heights
#print axioms observed_encoding_preserves_distinct_support
#print axioms original_support_gap
#print axioms original_unique_nearby_count
#print axioms fit_age_units_and_checkpoint_spacing
#print axioms admit_exact_refuse_substituted_observation
end GeoLean.OneStrata.R01.LakeOhridChart
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data_directory", type=Path)
    parser.add_argument("checkpoint_directory", type=Path)
    parser.add_argument("forecast_directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generated = render(args.data_directory, args.checkpoint_directory, args.forecast_directory)
    with args.output.open("x") as output:
        output.write(generated)


if __name__ == "__main__":
    main()
