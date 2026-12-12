import GeoLean.Hydrology.MorphometricRatios

/-!
# Gilgel Abay printed morphometric scalar audit

Source: Alemsha Bogale, *Morphometric analysis of a drainage basin using
geographical information system in Gilgel Abay watershed, Lake Tana Basin,
upper Blue Nile Basin, Ethiopia*, Applied Water Science 11, 122 (2021),
DOI `10.1007/s13201-021-01447-9`.  Publisher PDF SHA-256:
`541e9af70c328d99a73d075a55866e75a2de4faf7d970c0f7ab5a2331721e479`.
The six formulas and `pi = 3.14` are on physical page 5, Table 2; the scalar
counts and lengths are on physical page 5, Table 1.  Physical page 2 separately
prints a longest path of flow of 141 km.

This is a bounded arithmetic audit, not a DEM/GIS replay or complete-paper
proof.  In particular, `textureRatioValue` retains `N1 = 511`, while
`textureRatioAllStreamsAlternative` explicitly uses `Nu = 662`.  Likewise,
`elongationRatioValue` retains `Lb = 93`, while the separately named
`elongationRatioLongestFlowPathAlternative` uses 141.  Neither alternative is
substituted into the source definition.
-/

namespace GeoLean.Hydrology.GilgelAbayMorphometry

open GeoLean.Hydrology.MorphometricRatios

noncomputable section

/-- Table 2 area, exactly `3785.56`. -/
def printedArea : ℚ := 378556 / 100

/-- Table 2 perimeter, exactly `564.8`. -/
def printedPerimeter : ℚ := 5648 / 10

/-- Table 1 total stream length, exactly `2252.31`. -/
def printedTotalStreamLength : ℚ := 225231 / 100

/-- Table 1 total number of streams of all orders, exactly `662`. -/
def printedTotalStreamCount : ℚ := 662

/-- Table 1 number of first-order streams, exactly `511`. -/
def printedFirstOrderStreamCount : ℚ := 511

/-- Table 2 basin length `Lb`, exactly `93`; that row prints no unit. -/
def printedBasinLength : ℚ := 93

/-- The approximation explicitly printed in Table 2, exactly `3.14`. -/
def printedPi : ℚ := 314 / 100

/-- Physical page 2's separately labeled longest path of flow, exactly 141 km.
This is not identified with Table 2's `Lb`. -/
def printedLongestFlowPath : ℚ := 141

/-- The four printed Table 1 bifurcation ratios, as exact rationals. -/
def printedBifurcationRatio12 : ℚ := 460 / 100

def printedBifurcationRatio23 : ℚ := 370 / 100

def printedBifurcationRatio34 : ℚ := 333 / 100

def printedBifurcationRatio45 : ℚ := 900 / 100

/-- Arithmetic mean of the four printed bifurcation ratios. -/
def printedMeanBifurcationRatio : ℚ :=
  (printedBifurcationRatio12 + printedBifurcationRatio23 +
    printedBifurcationRatio34 + printedBifurcationRatio45) / 4

/-- The source formula `Dd = Lu / A` evaluated at the printed scalars. -/
def drainageDensityValue : ℝ :=
  drainageDensity (printedTotalStreamLength : ℝ) (printedArea : ℝ)

/-- The source formula `Fs = Nu / A` evaluated at the printed scalars. -/
def streamFrequencyValue : ℝ :=
  streamFrequency (printedTotalStreamCount : ℝ) (printedArea : ℝ)

/-- The source formula `T = N1 / P`, preserving the first-order count. -/
def textureRatioValue : ℝ :=
  textureRatio (printedFirstOrderStreamCount : ℝ) (printedPerimeter : ℝ)

/-- Discrepancy-localizing alternative `Nu / P`; this is not the printed `T`
formula and does not replace `N1` in `textureRatioValue`. -/
def textureRatioAllStreamsAlternative : ℝ :=
  textureRatio (printedTotalStreamCount : ℝ) (printedPerimeter : ℝ)

/-- The source formula `Re` evaluated with its separately printed `Lb = 93`. -/
def elongationRatioValue : ℝ :=
  elongationRatio (printedArea : ℝ) (printedPi : ℝ) (printedBasinLength : ℝ)

/-- Discrepancy-localizing alternative using physical page 2's separately
labeled 141 km longest path of flow; this does not replace `Lb = 93`. -/
def elongationRatioLongestFlowPathAlternative : ℝ :=
  elongationRatio (printedArea : ℝ) (printedPi : ℝ) (printedLongestFlowPath : ℝ)

/-- The source formula `Rc` evaluated with the printed `pi = 3.14`. -/
def circularityRatioValue : ℝ :=
  circularityRatio (printedArea : ℝ) (printedPi : ℝ) (printedPerimeter : ℝ)

/-- The source formula `Rf` evaluated with `Lb = 93`. -/
def formFactorValue : ℝ :=
  formFactor (printedArea : ℝ) (printedBasinLength : ℝ)

/-- All printed denominators and the printed approximation to pi are positive. -/
theorem printed_denominators_positive :
    (0 : ℝ) < (printedArea : ℝ) ∧ (0 : ℝ) < (printedPerimeter : ℝ) ∧
      (0 : ℝ) < (printedBasinLength : ℝ) ∧ (0 : ℝ) < (printedPi : ℝ) := by
  norm_num [printedArea, printedPerimeter, printedBasinLength, printedPi]

/-- Printed lengths, counts, and area satisfy the nonnegative-input domain. -/
theorem printed_inputs_nonneg :
    (0 : ℝ) ≤ (printedArea : ℝ) ∧
      (0 : ℝ) ≤ (printedTotalStreamLength : ℝ) ∧
      (0 : ℝ) ≤ (printedTotalStreamCount : ℝ) ∧
      (0 : ℝ) ≤ (printedFirstOrderStreamCount : ℝ) := by
  norm_num [printedArea, printedTotalStreamLength, printedTotalStreamCount,
    printedFirstOrderStreamCount]

/-- `2252.31 / 3785.56` rounds to the displayed `0.6` at one decimal. -/
theorem drainageDensity_roundsTo_printed :
    RoundsToHalfUp drainageDensityValue (6 / 10 : ℝ) 1 := by
  constructor <;>
    norm_num [RoundsToHalfUp, decimalHalfStep, drainageDensityValue,
      drainageDensity, printedTotalStreamLength, printedArea]

/-- `662 / 3785.56` rounds to the displayed `0.2` at one decimal. -/
theorem streamFrequency_roundsTo_printed :
    RoundsToHalfUp streamFrequencyValue (2 / 10 : ℝ) 1 := by
  constructor <;>
    norm_num [RoundsToHalfUp, decimalHalfStep, streamFrequencyValue,
      streamFrequency, printedTotalStreamCount, printedArea]

/-- `4 * 3.14 * 3785.56 / 564.8²` rounds to `0.15` at two decimals. -/
theorem circularityRatio_roundsTo_printed :
    RoundsToHalfUp circularityRatioValue (15 / 100 : ℝ) 2 := by
  constructor <;>
    norm_num [RoundsToHalfUp, decimalHalfStep, circularityRatioValue,
      circularityRatio, printedArea, printedPi, printedPerimeter]

/-- `3785.56 / 93²` rounds to the displayed `0.44` at two decimals. -/
theorem formFactor_roundsTo_printed :
    RoundsToHalfUp formFactorValue (44 / 100 : ℝ) 2 := by
  constructor <;>
    norm_num [RoundsToHalfUp, decimalHalfStep, formFactorValue,
      formFactor, printedArea, printedBasinLength]

/-- The exact mean of the four printed ratios is `5.1575 = 2063/400`. -/
theorem printedMeanBifurcationRatio_eq :
    printedMeanBifurcationRatio = 2063 / 400 := by
  norm_num [printedMeanBifurcationRatio, printedBifurcationRatio12,
    printedBifurcationRatio23, printedBifurcationRatio34, printedBifurcationRatio45]

/-- The printed bifurcation-ratio mean rounds to `5.16` at two decimals. -/
theorem bifurcationMean_roundsTo_printed :
    RoundsToHalfUp (printedMeanBifurcationRatio : ℝ) (516 / 100 : ℝ) 2 := by
  constructor <;>
    norm_num [RoundsToHalfUp, decimalHalfStep, printedMeanBifurcationRatio,
      printedBifurcationRatio12, printedBifurcationRatio23,
      printedBifurcationRatio34, printedBifurcationRatio45]

/-- The table's own `N1 / P` is exactly different from its displayed `1.17`. -/
theorem textureRatio_ne_printed : textureRatioValue ≠ (117 / 100 : ℝ) := by
  norm_num [textureRatioValue, textureRatio, printedFirstOrderStreamCount,
    printedPerimeter]

/-- Stronger discrepancy: `N1 / P` does not round to `1.17` at two decimals. -/
theorem textureRatio_does_not_roundTo_printed :
    ¬ RoundsToHalfUp textureRatioValue (117 / 100 : ℝ) 2 := by
  intro h
  have hlower := h.1
  norm_num [RoundsToHalfUp, decimalHalfStep, textureRatioValue, textureRatio,
    printedFirstOrderStreamCount, printedPerimeter] at hlower

/-- The separately labeled all-stream alternative `Nu / P` does round to `1.17`.
This theorem does not alter the printed `N1 / P` definition. -/
theorem textureRatioAllStreamsAlternative_roundsTo_printed :
    RoundsToHalfUp textureRatioAllStreamsAlternative (117 / 100 : ℝ) 2 := by
  constructor <;>
    norm_num [RoundsToHalfUp, decimalHalfStep, textureRatioAllStreamsAlternative,
      textureRatio, printedTotalStreamCount, printedPerimeter]

/-- Transparent rational square bounds used for both elongation calculations:
`34.35² < 3785.56 / 3.14 < 34.85²`. -/
theorem sqrt_printedArea_over_printedPi_bounds :
    (3435 / 100 : ℝ) ≤ Real.sqrt ((printedArea : ℝ) / (printedPi : ℝ)) ∧
      Real.sqrt ((printedArea : ℝ) / (printedPi : ℝ)) ≤ (3485 / 100 : ℝ) := by
  constructor
  · apply (Real.le_sqrt (by norm_num)
      (by norm_num [printedArea, printedPi])).2
    norm_num [printedArea, printedPi]
  · apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · norm_num [printedArea, printedPi]

/-- With the table's `Lb = 93`, elongation is greater than `0.7`. -/
theorem elongationRatio_printed_lb_gt_seven_tenths :
    (7 / 10 : ℝ) < elongationRatioValue := by
  have hsqrt := sqrt_printedArea_over_printedPi_bounds.1
  norm_num [elongationRatioValue, elongationRatio, printedBasinLength]
  linarith

/-- The table's own `Lb = 93` does not yield its displayed `Re = 0.49`. -/
theorem elongationRatio_ne_printed : elongationRatioValue ≠ (49 / 100 : ℝ) := by
  intro heq
  have hgt := elongationRatio_printed_lb_gt_seven_tenths
  rw [heq] at hgt
  norm_num at hgt

/-- Stronger discrepancy: with `Lb = 93`, `Re` does not round to `0.49`. -/
theorem elongationRatio_does_not_roundTo_printed :
    ¬ RoundsToHalfUp elongationRatioValue (49 / 100 : ℝ) 2 := by
  intro h
  have hupper := h.2
  have hgt := elongationRatio_printed_lb_gt_seven_tenths
  norm_num [RoundsToHalfUp, decimalHalfStep] at hupper
  linarith

/-- The separately labeled 141 km alternative rounds to `0.49` at two decimals.
The proof uses only the explicit rational square bounds above. -/
theorem elongationRatioLongestFlowPathAlternative_roundsTo_printed :
    RoundsToHalfUp elongationRatioLongestFlowPathAlternative (49 / 100 : ℝ) 2 := by
  have hsqrtLower := sqrt_printedArea_over_printedPi_bounds.1
  have hsqrtUpper := sqrt_printedArea_over_printedPi_bounds.2
  constructor
  · norm_num [RoundsToHalfUp, decimalHalfStep,
      elongationRatioLongestFlowPathAlternative, elongationRatio,
      printedLongestFlowPath]
    linarith
  · norm_num [RoundsToHalfUp, decimalHalfStep,
      elongationRatioLongestFlowPathAlternative, elongationRatio,
      printedLongestFlowPath]
    linarith

end

end GeoLean.Hydrology.GilgelAbayMorphometry
