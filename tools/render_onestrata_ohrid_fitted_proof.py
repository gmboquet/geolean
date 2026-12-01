#!/usr/bin/env python3
"""Project the original Lake Ohrid occurrence words for the four-cell proof."""

import argparse
from fractions import Fraction
from itertools import accumulate
from pathlib import Path
from struct import iter_unpack, unpack_from

from capture_onestrata_ohrid_forecast import FIT_CONTROLS, SELECTION, digest, require
from fit_onestrata_ohrid_forecast import PROCEDURE, pinned_json


PROCEDURE_SHA = "sha256:c0af8a3569e3b7c40f305f3cbd385b02cf2e43067f5cb06b54157775e02d1ec0"
REPORT_SHA = "sha256:b22192170a7ae9de0994bd2432fae5e5865f13beb950008f0d1b30ca2e15363e"


def rational(x):
    x = Fraction(x)
    return f"({x.numerator} / {x.denominator})" if x.denominator != 1 else str(x.numerator)


def vector(data):
    return "fun i => (#[" + ", ".join(map(rational, data)) + "])[i.val]!"


def tail_tables(rows):
    states = [(Fraction(1),) * 6]
    for row in reversed(rows):
        states.append(tuple(accumulate(a * b for a, b in zip(row, states[-1], strict=True))))
    return states[::-1]


def project(case_folder):
    procedure = pinned_json(PROCEDURE, PROCEDURE_SHA)
    report = pinned_json(case_folder / "fit-conditioned" / "forecast.json", REPORT_SHA)
    require(report["procedure_sha256"] == PROCEDURE_SHA, "Changed procedure binding")
    fit = pinned_json(FIT_CONTROLS, procedure["fit_control_sha256"])
    selection = pinned_json(SELECTION, procedure["source_selection_sha256"])
    inputs = pinned_json(case_folder / "checkpoint-forward" / "forecast-inputs.json", procedure["input_sha256"])
    require(report["input_sha256"] == procedure["input_sha256"] and
            inputs["fit_control_sha256"] == procedure["fit_control_sha256"], "Changed input binding")
    factor_folder = case_folder / "fit-conditioned" / "observed-occurrence-factors"
    observed = pinned_json(factor_folder / "forecast-observation.json", procedure["forward_observation_sha256"])
    raw_forecast = pinned_json(case_folder / "checkpoint-forward" / "unwindowed-checkpoint-marginals.json",
                               procedure["unwindowed_marginals_sha256"])
    require(observed["input_sha256"] == raw_forecast["input_sha256"] == procedure["input_sha256"] and
            observed["marginals_sha256"] == procedure["unwindowed_marginals_sha256"], "Changed raw observation")
    date, fossil = procedure["held_roles"]
    date_words, fossil_words = (observed["occurrence_factors"][role] for role in (date, fossil))
    require(date_words == fossil_words and date_words["rows"] == 22 and date_words["columns"] == 7000,
            "Both sites must select the same original complete tensor")
    words = factor_folder / date_words["file"]
    original = words.read_bytes()
    require(len(original) == date_words["bytes"] == 22 * 7000 * 4 and digest(words) == date_words["sha256"],
            "Changed original complete occurrence tensor")
    require(all(word < 0x7f800000 for word, in iter_unpack("<I", original)),
            "Original probability tensor contains nonfinite or negative values")
    shallow, deep = (-Fraction(row["depth"]) for row in fit["controls"])
    for role in (date, fossil):
        heights = list(map(Fraction, inputs["requests"][role]["heights_m"]))
        tokens = inputs["requests"][role]["fossils"]
        require(len(heights) == len(tokens) == 22 and tokens[9] == "[MASK]" and tokens.count("[MASK]") == 1
                and heights == sorted(set(heights)) and heights[8] < deep < heights[9] < shallow < heights[10]
                and heights[9] == -Fraction(selection[role]["depth_mcd"]), "Changed anchored occurrence roster")
        require(raw_forecast["targets"][role]["mask_position_one_based"] == 10, "Changed observed mask row")
    require(report["targets"][date]["checkpoint_plus_laboratory_fit"] ==
            report["targets"][fossil]["checkpoint_plus_laboratory_fit"] and
            report["targets"][date]["laboratory_fit_only"] == report["targets"][fossil]["laboratory_fit_only"],
            "The two resolved fits have different numeric forecasts")

    def word(row, col):
        offset = (row * 7000 + col) * 4
        return unpack_from("<I", original, offset)[0], Fraction(unpack_from("<f", original, offset)[0])

    old, target = [word(i, 7) for i in range(9)], [word(9, i) for i in range(4, 8)]
    require(all(value > 0 for _, value in old), "No accepted older-side common factor witness")
    younger = [[word(i, j) for j in range(6)] for i in range(10, 22)]
    return fit, report["targets"][date], date_words["sha256"], old, target, younger


def render(case_folder):
    fit, report, tensor, older, target, younger = project(case_folder)
    declarations = [f"-- Original occurrence tensor {tensor}", f"-- Frozen fitted forecast {REPORT_SHA}",
                    f"-- Original procedure {PROCEDURE_SHA}"]
    rows = [[v for _, v in pairs] for pairs in younger]
    target_values = [v for _, v in target]
    checks = [f"({word}, {rational(value)})" for word, value in
              [*older, *target, *(member for row in younger for member in row)]]
    positivity = [f"0 < ({rational(value)} : ℚ)" for _, value in older]
    declarations.append("def selectedWords : List (ℕ × ℚ) := [\n    " + ",\n    ".join(checks) + "]")
    declarations.append("""theorem originalSelectedWords :
    selectedWords.all (fun (word, value) => decide (decodeFinite binary32 word = some value)) = true :=
  by decide +kernel""")
    declarations.append("theorem originalOlderPositive :\n    " + " ∧\n    ".join(positivity) + " := by decide +kernel")
    young, old = [(Fraction(c["nominal_age"]), Fraction(c["reported_two_sigma_radius"])) for c in fit["controls"]]
    require(young == (Fraction(496, 1000), Fraction(9, 1000)) and
            old == (Fraction(7919, 10000), Fraction(19, 10000)), "Changed original analytical inputs")
    declarations.append("""theorem analyticalOverlap :
    ((1/2 : ℚ) - (496/1000 - 9/1000)) / (18/1000) = 13/18 ∧
    ((496/1000 + 9/1000 : ℚ) - 1/2) / (18/1000) = 5/18 ∧
    7/10 < (7919/10000 - 19/10000 : ℚ) ∧ (7919/10000 + 19/10000 : ℚ) < 8/10 :=
  by decide +kernel""")

    for key, role, factors, selected in [
        ("candidate", "checkpoint_plus_laboratory_fit", rows, target_values),
        ("reference", "laboratory_fit_only", [[1] * 6 for _ in rows], [1] * 4),
    ]:
        states = tail_tables(factors)
        for index, row in enumerate(factors):
            declarations.append(f"def {key}Row{index} : RationalRow 6 := {vector(row)}")
            declarations.append(f"def {key}Tail{index} : RationalRow 6 := {vector(states[index])}")
        for index in reversed(range(len(factors))):
            names = ", ".join(f"{key}Row{i}" for i in range(index, len(factors)))
            rest = ".empty" if index + 1 == len(factors) else f"{key}Table{index + 1}"
            declarations.append(f"theorem {key}Table{index} : TailTable [{names}] {key}Tail{index} :=\n"
                                f"  .step {key}Row{index} {rest} (by decide +kernel)")
        declarations.append(f"def {key}Target : RationalRow 4 := {vector(selected)}")
        declarations.append(f"def {key}Reduced : RationalRow 4 := ohridReduced {key}Target {key}Tail0")
        declarations.append(f"def {key}Normalized : RationalRow 4 :=\n"
                            f"  fun i => {key}Reduced i / ∑ j, {key}Reduced j")
        original_masses = [Fraction(item["mass"]) for item in report[role]["cells"]]
        require([item["cell"] for item in report[role]["cells"]] == list(range(4, 8)), "Changed four target cells")
        declarations.append(f"def {key}Reported : RationalRow 4 := {vector(original_masses)}")
        declarations.append(f"theorem {key}NormalizedFourCells :\n"
                            f"    (0 < ∑ j, {key}Reduced j) ∧\n"
                            f"    (∀ i, 0 < {key}Normalized i ∧\n"
                            f"        |{key}Normalized i - {key}Reported i| < 1 / 10^67) := by decide +kernel")
        original_rows = ", ".join(f"{key}Row{i}" for i in range(len(factors)))
        declarations.append(f"""theorem {key}FullMarginal (older target : Weights 7000) (later : List (Weights 7000))
    (older_positive : 0 < atLeast older 7)
    (target_source : ∀ i, target (ohridGrid i) = ({key}Target i : ℝ))
    (later_source : (later.map fun row j => row (Fin.castLE (by decide : 6 ≤ 7000) j)) =
      ([{original_rows}].map fun row j => (row j : ℝ)))
    (i : Fin 4) :
    |normalizeWeights (fun j => forwardStep (forwardStep older (pointWeight 7 1)) target j *
      backwardTail ((fun k => pointWeight 4 (13 / 18) k + pointWeight 5 (5 / 18) k) :: later) j)
      (ohridGrid i) - ({key}Reported i : ℝ)| < ((1 / 10^67 : ℚ) : ℝ) := by
  rw [ohridFourCellMarginal older target later _ _ _ older_positive target_source later_source {key}Table0]
  change |({key}Normalized i : ℝ) - ({key}Reported i : ℝ)| < ((1 / 10^67 : ℚ) : ℝ)
  rw [← Rat.cast_sub, ← Rat.cast_abs, Rat.cast_lt]
  exact ({key}NormalizedFourCells.2 i).2""")
    declarations.extend([
        "#print axioms originalSelectedWords", "#print axioms originalOlderPositive", "#print axioms analyticalOverlap",
        "#print axioms candidateTable0", "#print axioms referenceTable0", "#print axioms candidateNormalizedFourCells",
        "#print axioms referenceNormalizedFourCells", "#print axioms conditionedCut_eq_reduced",
        "#print axioms olderRoster_factor_pos", "#print axioms backwardTail_restrict", "#print axioms TailTable.sound",
        "#print axioms candidateFullMarginal", "#print axioms referenceFullMarginal", "#print axioms ohridOutsideZero",
    ])
    body = "\n\n".join(declarations)
    return f"""import GeoLean.OneStrata.R01.AnchoredMonotoneMarginal
import GeoLean.General.IEEEResidual

namespace GeoLean.OneStrata.R01.OriginalOhridFittedMarginal
open AnchoredMonotoneMarginal MonotonePath GeoLean.General.IEEEResidual
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 0

{body}

end GeoLean.OneStrata.R01.OriginalOhridFittedMarginal
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case_folder", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    with args.destination.open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(render(args.case_folder))


if __name__ == "__main__":
    main()
