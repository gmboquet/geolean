import GeoLean.Numerics.WetBedProjection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Normalized pressure and volume on a flat variable-width reach

The native comparison mesh has a fixed positive width. These statements
use physical section width to reduce the hydrostatic flux and balanced
pressure source on the same volume coordinate.
-/
namespace GeoLean.Numerics.VariableWidthProjection

open MeasureTheory Set
open scoped Interval

def pressure (gravity comparison width depth : ℝ) : ℝ :=
  gravity / (2 * comparison) * depth ^ 2 * width

/-- Normalizing both conserved fields by the comparison width preserves
the physical kinetic flux and the same-section volume units. -/
theorem normalized_momentum_flux
    (gravity comparison width depth discharge : ℝ)
    (comparisonNonzero : comparison ≠ 0) (widthNonzero : width ≠ 0) (wet : depth ≠ 0) :
    (discharge ^ 2 / (width * depth) + gravity * width * depth ^ 2 / 2) / comparison =
      (discharge / comparison) ^ 2 / (width * depth / comparison) +
      pressure gravity comparison width depth := by
  unfold pressure
  field_simp [comparisonNonzero, widthNonzero, wet] <;> ring

theorem equilibrium_pressure_derivative
    (gravity comparison meanDepth : ℝ) {width : ℝ → ℝ} {x slope : ℝ}
    (survey : HasDerivAt width slope x) :
    HasDerivAt (fun s => pressure gravity comparison (width s) meanDepth)
      (gravity / (2 * comparison) * meanDepth ^ 2 * slope) x :=
  survey.const_mul (gravity / (2 * comparison) * meanDepth ^ 2)

/-- The remainder is the only volume term after transferring the
reference pressure derivative into the two oriented faces. -/
theorem width_force_split (gravity comparison slope depth meanDepth : ℝ) :
    gravity / (2 * comparison) * depth ^ 2 * slope =
      gravity / (2 * comparison) * meanDepth ^ 2 * slope +
      gravity / (2 * comparison) * slope * (depth ^ 2 - meanDepth ^ 2) := by
  ring

theorem pressure_departure_factor (gravity comparison width depth meanDepth : ℝ) :
    pressure gravity comparison width depth - pressure gravity comparison width meanDepth =
      gravity / (2 * comparison) * width * (depth - meanDepth) * (depth + meanDepth) := by
  unfold pressure
  ring

/-- The surveyed width and a cell mean depth fix the shift that must be
added to an already compared raw terminal flux. -/
theorem reference_terminal_shift (gravity comparison nativeWidth faceWidth meanDepth : ℝ) :
    gravity * (meanDepth * nativeWidth / comparison) ^ 2 / 2 -
        pressure gravity comparison faceWidth meanDepth =
      gravity * meanDepth ^ 2 / 2 * ((nativeWidth / comparison) ^ 2 - faceWidth / comparison) := by
  unfold pressure
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- A positive beta kernel gives the centred first moment needed by
the affine-width covariance correction. -/
theorem centred_depth_moment
    (depth derivative : ℝ → ℝ) (length : ℝ)
    (hDepth : ∀ x ∈ [[0, length]], HasDerivWithinAt depth (derivative x) [[0, length]] x)
    (iDerivative : IntervalIntegrable derivative volume 0 length) :
    (∫ x in (0 : ℝ)..length, (x - length / 2) * depth x) =
      ∫ x in (0 : ℝ)..length, (x * (length - x) / 2) * derivative x := by
  let kernel := fun x : ℝ => x * (length - x) / 2
  have derivativeKernel (x : ℝ) :
      HasDerivAt kernel (length / 2 - x) x := by
    convert (((hasDerivAt_id x).mul ((hasDerivAt_const x length).sub (hasDerivAt_id x))).div_const 2) using 1 <;>
      simp [kernel, id] <;> ring
  have derivativeContinuous : Continuous (fun x : ℝ => length / 2 - x) :=
    continuous_const.sub continuous_id
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun x _ => (derivativeKernel x).hasDerivWithinAt) hDepth
    (derivativeContinuous.intervalIntegrable 0 length) iDerivative
  have swapped :
      (∫ x in (0 : ℝ)..length, (length / 2 - x) * depth x) =
        -(∫ x in (0 : ℝ)..length, (x - length / 2) * depth x) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun x _ => by ring)
  rw [swapped] at parts
  simpa [kernel] using parts.symm

/-- The affine-width covariance relates the two depth means without
introducing an independent error from subtraction of mean depths. -/
theorem mean_depth_offset_from_covariance
    (weightedDepth cellMean meanWidth widthSlope centredMoment : ℝ)
    (positiveWidth : 0 < meanWidth)
    (covariance : weightedDepth * meanWidth = cellMean * meanWidth + widthSlope * centredMoment) :
    cellMean - weightedDepth = -widthSlope * centredMoment / meanWidth := by
  apply (eq_div_iff positiveWidth.ne').2
  nlinarith only [covariance]

/-- Taper work relative to the weighted mean splits into a signed
mean departure and a nonnegative quadratic term. -/
theorem squared_depth_departure (depth weightedMean : ℝ) :
    depth ^ 2 - weightedMean ^ 2 =
      2 * weightedMean * (depth - weightedMean) + (depth - weightedMean) ^ 2 := by
  ring

end GeoLean.Numerics.VariableWidthProjection
