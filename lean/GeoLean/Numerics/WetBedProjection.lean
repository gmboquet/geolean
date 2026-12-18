import GeoLean.Continuum.LocalFieldToCellBalance
import GeoLean.Numerics.SignedFaceProjection
import Mathlib.Tactic

/-!
# Signed surveyed-bed defect for a wet hydrostatic finite-volume reach

The constant-width physical momentum law has flux q²/h + g h²/2 and bed
force -g h b'. A cellwise reference stage, fixed in space at each time,
splits this force into a reference pressure derivative and an independent
stage-departure force. Because the hydrostatic numerical flux already
has a cell-sided pressure correction, the reference derivative belongs
in the signed physical-to-numerical flux comparison. The statements
are conditional on the specified geometry and local conservation law.
-/

namespace GeoLean.Numerics.WetBedProjection

open MeasureTheory

noncomputable def pressure (gravity depth : ℝ) : ℝ := gravity * depth ^ 2 / 2

/-- Factor pressure at the physical and reference depths through the signed
difference in water levels at the same surveyed bed elevation. -/
theorem pressure_difference_from_stage
    (gravity stage referenceStage bed : ℝ) :
    pressure gravity (stage - bed) - pressure gravity (referenceStage - bed) =
      gravity * (stage - referenceStage) * ((stage - bed) + (referenceStage - bed)) / 2 := by
  unfold pressure
  ring

/-- The survey gradient supplies the exact spatial derivative of the
reference hydrostatic pressure for a fixed reference stage. -/
theorem reference_pressure_derivative
    (gravity referenceStage : ℝ) {bed : ℝ → ℝ} {s slope : ℝ}
    (survey : HasDerivAt bed slope s) :
    HasDerivAt (fun x => pressure gravity (referenceStage - bed x))
      (-(gravity * (referenceStage - bed s) * slope)) s := by
  simp only [pressure, pow_two]
  have equilibrium := survey.const_sub referenceStage
  convert ((equilibrium.fun_mul equilibrium).const_mul gravity).div_const 2 using 1 <;> ring

/-- This split is valid for any spatially fixed reference stage. Its
use as a projected mean requires the survey and state data separately. -/
theorem signed_bed_force_split (gravity depth bed slope referenceStage : ℝ) :
    -(gravity * depth * slope) =
      -(gravity * (referenceStage - bed) * slope) -
        gravity * (depth + bed - referenceStage) * slope := by
  ring

/-- The physical bed force integral becomes a pressure difference and a
remaining signed integral of the stage departure times the bed slope. -/
theorem projected_bed_force
    (gravity referenceStage left right : ℝ) (bed bedSlope depth : ℝ → ℝ)
    (survey : ∀ x ∈ Set.uIcc left right, HasDerivAt bed (bedSlope x) x)
    (referenceIntegrable : IntervalIntegrable
      (fun x => -(gravity * (referenceStage - bed x) * bedSlope x)) volume left right)
    (departureIntegrable : IntervalIntegrable
      (fun x => -(gravity * (depth x + bed x - referenceStage) * bedSlope x)) volume left right) :
    (∫ x in left..right, -(gravity * depth x * bedSlope x)) =
      pressure gravity (referenceStage - bed right) - pressure gravity (referenceStage - bed left) +
      ∫ x in left..right, -(gravity * (depth x + bed x - referenceStage) * bedSlope x) := by
  have primitive := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => reference_pressure_derivative gravity referenceStage (survey x hx)) referenceIntegrable
  have split :
      (fun x => -(gravity * depth x * bedSlope x)) =
        (fun x => -(gravity * (referenceStage - bed x) * bedSlope x) +
          -(gravity * (depth x + bed x - referenceStage) * bedSlope x)) := by
    funext x
    simpa only [sub_eq_add_neg] using signed_bed_force_split gravity (depth x) (bed x)
      (bedSlope x) referenceStage
  rw [split, intervalIntegral.integral_add referenceIntegrable departureIntegrable, primitive]

/-- Only the stage-departure part of the bed force needs a volume error
allowance after the reference pressure has been moved to its faces. -/
theorem abs_bed_departure_le (gravity stage referenceStage slope stageError slopeBound : ℝ)
    (gravityNonnegative : 0 ≤ gravity)
    (stageBound : |stage - referenceStage| ≤ stageError)
    (gradientBound : |slope| ≤ slopeBound) :
    |-(gravity * (stage - referenceStage) * slope)| ≤ gravity * stageError * slopeBound := by
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg gravityNonnegative]
  exact mul_le_mul (mul_le_mul_of_nonneg_left stageBound gravityNonnegative) gradientBound
    (abs_nonneg slope) (mul_nonneg gravityNonnegative ((abs_nonneg _).trans stageBound))

/-- The remaining bed force integrates to zero for an affine bed when
the reference stage is the physical cell-average stage. -/
theorem affine_departure_integral_zero
    (gravity slope referenceStage left right : ℝ) (stage : ℝ → ℝ)
    (stageIntegrable : IntervalIntegrable stage volume left right)
    (mean : (∫ x in left..right, stage x) = (right - left) * referenceStage) :
    (∫ x in left..right, -(gravity * (stage x - referenceStage) * slope)) = 0 := by
  have factor :
      (fun x => -(gravity * (stage x - referenceStage) * slope)) =
        fun x => (-(gravity * slope)) * (stage x - referenceStage) := by
    funext x
    ring
  rw [factor, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub stageIntegrable intervalIntegrable_const, mean]
  simp [intervalIntegral.integral_const, smul_eq_mul]

/-- Subtract the actual hydrostatic numerical side. The common cell pressure
drops out of the signed defect against the equilibrium-adjusted physical side. -/
theorem hydrostatic_momentum_side_defect
    (physical central referenceFacePressure cellPressure reconstructedPressure : ℝ) :
    (physical - referenceFacePressure + cellPressure) -
        (central + cellPressure - reconstructedPressure) =
      physical - referenceFacePressure - central + reconstructedPressure := by
  ring

/-- Terminals already compared against an issued raw flux retain that
difference and add only the equilibrium adjustment for this cell. -/
theorem terminal_equilibrium_adjustment
    (physical held referenceFacePressure cellPressure : ℝ) :
    (physical - referenceFacePressure + cellPressure) - held =
      (physical - held) + (cellPressure - referenceFacePressure) := by
  ring

/-- In the projected cell balance, the reference-pressure divergence is
absorbed in the two face defects. Its bed term never enters a second time. -/
theorem projected_momentum_difference
    (physicalLeft physicalRight numericalLeft numericalRight referenceLeft referenceRight
      cellPressure length bedForce bedDeparture physicalExternal numericalExternal : ℝ)
    (bedBalance : bedForce = (referenceRight - referenceLeft) / length + bedDeparture) :
    ((physicalLeft - physicalRight) / length + bedForce + physicalExternal) -
        ((numericalLeft - numericalRight) / length + numericalExternal) =
      (((physicalLeft - referenceLeft + cellPressure) - numericalLeft) -
        ((physicalRight - referenceRight + cellPressure) - numericalRight)) / length +
      bedDeparture + (physicalExternal - numericalExternal) := by
  rw [bedBalance]
  simp only [div_eq_mul_inv]
  ring

/-- Equal cell stages give equal reconstructed face depths even when
the surveyed average bed differs across the face. -/
theorem reconstructed_depth_eq_of_same_stage
    (leftDepth rightDepth leftBed rightBed crest : ℝ)
    (sameStage : leftDepth + leftBed = rightDepth + rightBed) :
    max 0 (leftDepth + leftBed - crest) = max 0 (rightDepth + rightBed - crest) := by
  rw [sameStage]

/-- At rest the wet equilibrium pressure cancels the physical face momentum,
and the common reconstructed pressure cancels the numerical central flux. -/
theorem lake_at_rest_signed_side_defect
    (physical referenceFacePressure central reconstructedPressure : ℝ)
    (physicalRest : physical = referenceFacePressure)
    (numericalRest : central = reconstructedPressure) :
    physical - referenceFacePressure - central + reconstructedPressure = 0 := by
  rw [physicalRest, numericalRest]
  ring

end GeoLean.Numerics.WetBedProjection
