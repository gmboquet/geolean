import GeoLean.Proof.OneStrataDecimal
import GeoLean.OneStrata.R01.OhridReleaseOriginals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GeoLean.OneStrata.R01.OhridRelease

open GeoLean.Proof.OneStrataDecimal (decimalText?)

def crystals? : Option (List (ℚ × ℚ)) := crystalTokens.mapM fun (age, sigma) => do
  let a ← decimalText? age
  let s ← decimalText? sigma
  return (a / 1000, s / 1000)

def crystals : List (ℚ × ℚ) := crystals?.getD []
def totalWeight : ℚ := (crystals.map fun (_, sigma) => (sigma ^ 2)⁻¹).sum
def weightedMean : ℚ := (crystals.map fun (age, sigma) => age / sigma ^ 2).sum / totalWeight
def residualScale : ℚ :=
  (crystals.map fun (age, sigma) => ((age - weightedMean) / sigma) ^ 2).sum /
    ((crystals.length - 1 : ℕ) : ℚ)
def varianceForRadius : ℚ := 4 * max 1 residualScale / totalWeight
def labRadius : ℚ := (radiusYears : ℚ) / 1000000
def labLower : ℚ := weightedMean - labRadius
def labUpper : ℚ := weightedMean + labRadius

set_option maxRecDepth 16384 in
theorem original_lab_reduction : crystals.length = 14 ∧ 0 < totalWeight ∧
    weightedMean = measuredMean ∧ residualScale = measuredMSWD := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem original_lab_radius_outward :
    (labRadius - 1 / 1000000) ^ 2 < varianceForRadius ∧ varianceForRadius ≤ labRadius ^ 2 := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem lab_interval_in_cell_seven :
    7 / 10 < labLower ∧ labLower < labUpper ∧ labUpper < 8 / 10 := by
  decide +kernel

theorem held_probability_order (l u : ℚ) (positive : l < u) :
    referenceCellMass * ((u - l) / (1 / 10)) < checkpointCellMass * ((u - l) / (1 / 10)) := by
  have less : referenceCellMass < checkpointCellMass := by decide +kernel
  exact mul_lt_mul_of_pos_right less (div_pos (sub_pos.mpr positive) (by norm_num))

theorem original_date_band_score_order :
    referenceCellMass * ((labUpper - labLower) / (1 / 10)) <
      checkpointCellMass * ((labUpper - labLower) / (1 / 10)) :=
  held_probability_order labLower labUpper lab_interval_in_cell_seven.2.1

def commonFocalRate : ℚ := ((focalFit.1 + 1 : ℕ) : ℚ) / ((focalFit.2 + 2 : ℕ) : ℚ)

theorem original_census_result : focalFit = (0, 17260) ∧ focalHeld = (0, 77) ∧
    commonFocalRate = 1 / 17262 := by
  decide +kernel

#print axioms original_lab_reduction
#print axioms original_lab_radius_outward
#print axioms lab_interval_in_cell_seven
#print axioms original_date_band_score_order
#print axioms original_census_result

end GeoLean.OneStrata.R01.OhridRelease
