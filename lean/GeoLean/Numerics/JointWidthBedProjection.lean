import GeoLean.Numerics.VariableWidthProjection
import Mathlib.Tactic

/-!
# Joint surveyed width and bed reduction

The pressure split uses a common width-weighted reference stage within
each cell. Physical width and bed may differ across the two cell means.
-/

namespace GeoLean.Numerics.JointWidthBedProjection

open MeasureTheory

theorem reference_pressure_derivative
    (gravity comparison referenceStage : ℝ) (width bed : ℝ → ℝ)
    {x widthSlope bedSlope : ℝ}
    (widthDerivative : HasDerivAt width widthSlope x)
    (bedDerivative : HasDerivAt bed bedSlope x) :
    HasDerivAt
      (fun y => VariableWidthProjection.pressure gravity comparison (width y) (referenceStage - bed y))
      (gravity / (2 * comparison) *
        (widthSlope * (referenceStage - bed x) ^ 2 -
          2 * width x * (referenceStage - bed x) * bedSlope)) x := by
  unfold VariableWidthProjection.pressure
  have referenceDepth := (hasDerivAt_const x referenceStage).sub bedDerivative
  convert ((referenceDepth.pow 2).const_mul (gravity / (2 * comparison))).mul widthDerivative using 1 <;>
    simp <;> ring

/-- The physical geometry force is the reference pressure derivative
plus the signed width and bed departures from the reference stage. -/
theorem geometry_force_split
    (gravity comparison width widthSlope bed bedSlope stage referenceStage : ℝ) :
    let scale := gravity / (2 * comparison)
    scale * (widthSlope * (stage - bed) ^ 2 - 2 * width * (stage - bed) * bedSlope) =
      scale * (widthSlope * (referenceStage - bed) ^ 2 -
        2 * width * (referenceStage - bed) * bedSlope) +
      scale * widthSlope * ((stage - bed) ^ 2 - (referenceStage - bed) ^ 2) -
      2 * scale * bedSlope * width * (stage - referenceStage) := by
  dsimp
  ring

/-- An affine bed has a spatially constant slope. Its remaining term
integrates to zero against the exact width-weighted reference stage. -/
theorem affine_bed_departure_integral_zero
    (width stage : ℝ → ℝ) (left right factor referenceStage : ℝ)
    (widthIntegrable : IntervalIntegrable width volume left right)
    (weightedIntegrable : IntervalIntegrable (fun x => width x * stage x) volume left right)
    (weightedMean : (∫ x in left..right, width x * stage x) =
      referenceStage * ∫ x in left..right, width x) :
    (∫ x in left..right, factor * width x * (stage x - referenceStage)) = 0 := by
  have expanded :
      (fun x => factor * width x * (stage x - referenceStage)) =
      fun x => factor * (width x * stage x - referenceStage * width x) := by
    funext x
    ring
  rw [expanded, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub weightedIntegrable (widthIntegrable.const_mul referenceStage),
    intervalIntegral.integral_const_mul, weightedMean, sub_self, mul_zero]

/-- Bed slope enters the width pressure departure through the same
centred first moment of stage used by the weighted depth projection. -/
theorem width_pressure_departure_about_stage
    (stage referenceStage bedMid bedSlope centredPosition : ℝ) :
    (stage - (bedMid + bedSlope * centredPosition)) ^ 2 -
        (referenceStage - (bedMid + bedSlope * centredPosition)) ^ 2 =
      2 * (referenceStage - bedMid) * (stage - referenceStage) -
        2 * bedSlope * centredPosition * (stage - referenceStage) + (stage - referenceStage) ^ 2 := by
  ring

theorem width_departure_covariance
    {referenceStage bedMid widthMean widthSlope bedSlope covariance variance meanOffset : ℝ}
    (offset : meanOffset = -(widthSlope / widthMean) * covariance) :
    2 * (referenceStage - bedMid) * meanOffset - 2 * bedSlope * covariance + variance =
      -2 * ((referenceStage - bedMid) * (widthSlope / widthMean) + bedSlope) * covariance + variance := by
  rw [offset]
  ring

/-- The signed terminal shift adds reference equilibrium pressure once
alongside the reviewed raw physical-minus-native terminal residual. -/
theorem terminal_pressure_shift
    (gravity stage weightedBed faceBed meanWidthRatio faceWidthRatio : ℝ) :
    gravity / 2 * ((stage - weightedBed) * meanWidthRatio) ^ 2 -
        gravity / 2 * (stage - faceBed) ^ 2 * faceWidthRatio =
      gravity / 2 * ((stage - weightedBed) ^ 2 * (meanWidthRatio ^ 2 - faceWidthRatio) +
        (2 * stage - weightedBed - faceBed) * faceWidthRatio * (faceBed - weightedBed)) := by
  ring

/-- The numerical hydrostatic pressure on each side already contains the
native cell correction. The same pressure in the projected physical side
cancels before taking the signed defect. -/
theorem cell_side_pressure_difference
    (physicalKinetic physicalDeparture numericalKinetic centralPressure cellPressure starPressure : ℝ) :
    (physicalKinetic + physicalDeparture + cellPressure) -
        (numericalKinetic + centralPressure + cellPressure - starPressure) =
      physicalKinetic + physicalDeparture - numericalKinetic - (centralPressure - starPressure) := by
  ring

theorem internal_face_volume_cancels (comparison duration defect : ℝ) :
    -(comparison * duration * defect) + comparison * duration * defect = 0 := by
  ring

end GeoLean.Numerics.JointWidthBedProjection
