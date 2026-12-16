import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Meridian and parallel rectangle area bounds

The metric area integral has a longitude factor and a latitude integral.
The latitude weight is the oblate geodetic scale factor times cosine.
The statements below isolate the outward enclosure used for a registered
angular cell. The adopted coordinate registration supplies the metric
and the exact longitude span.
-/

namespace GeoLean.Numerics.AngularRectangleArea

open MeasureTheory Set

def densityFactor (minor eccentricitySq sineSq : ℝ) : ℝ :=
  minor ^ 2 / (1 - eccentricitySq * sineSq) ^ 2

def surfaceArea (width south north minor eccentricitySq : ℝ) : ℝ :=
  width * ∫ latitude in south..north,
    densityFactor minor eccentricitySq (Real.sin latitude ^ 2) * Real.cos latitude

private theorem denominator_pos {eccentricitySq sineSq : ℝ}
    (nonnegative : 0 ≤ eccentricitySq) (admitted : eccentricitySq < 1) (within : sineSq ≤ 1) :
    0 < 1 - eccentricitySq * sineSq := by
  have product := mul_le_mul_of_nonneg_left within nonnegative
  nlinarith only [product, admitted]

/-- The geodetic scale factor is monotone in squared sine on its physical range. -/
theorem densityFactor_mono (minor : ℝ) {eccentricitySq low high : ℝ}
    (nonnegative : 0 ≤ eccentricitySq) (admitted : eccentricitySq < 1)
    (ordered : low ≤ high) (within : high ≤ 1) :
    densityFactor minor eccentricitySq low ≤ densityFactor minor eccentricitySq high := by
  have positive := denominator_pos nonnegative admitted within
  have denominators : 1 - eccentricitySq * high ≤ 1 - eccentricitySq * low :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left ordered nonnegative) 1
  exact div_le_div_of_nonneg_left (sq_nonneg minor) (sq_pos_of_pos positive)
    (pow_le_pow_left₀ positive.le denominators 2)

private theorem density_integrable (minor eccentricitySq south north : ℝ)
    (nonnegative : 0 ≤ eccentricitySq) (admitted : eccentricitySq < 1) :
    IntervalIntegrable
      (fun latitude => densityFactor minor eccentricitySq (Real.sin latitude ^ 2) * Real.cos latitude)
      volume south north := by
  have denominator : Continuous (fun x : ℝ => (1 - eccentricitySq * Real.sin x ^ 2) ^ 2) :=
    (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).pow 2
  have positive (x : ℝ) : 0 < 1 - eccentricitySq * Real.sin x ^ 2 := by
    apply denominator_pos nonnegative admitted
    nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
  have scale : Continuous (fun x : ℝ => densityFactor minor eccentricitySq (Real.sin x ^ 2)) := by
    unfold densityFactor
    exact continuous_const.div denominator (fun x => pow_ne_zero 2 (ne_of_gt (positive x)))
  exact (scale.mul Real.continuous_cos).intervalIntegrable _ _

/-- If the metric is spherical, the entire latitude integral reduces to a
difference of sines. The latitude endpoints may include either pole. -/
theorem sphere_area (width south north radius : ℝ) :
    surfaceArea width south north radius 0 =
      width * (radius ^ 2 * (Real.sin north - Real.sin south)) := by
  unfold surfaceArea
  simp only [densityFactor, zero_mul, sub_zero, one_pow, div_one, intervalIntegral.integral_const_mul, integral_cos]

/-- Given bounds on squared sine throughout the latitude band, bound the
ellipsoidal area using the same exact sine difference as the sphere. -/
theorem ellipsoid_area_between_factors
    {width south north minor eccentricitySq lowerSq upperSq : ℝ}
    (width_nonnegative : 0 ≤ width) (ordered : south ≤ north)
    (southBound : -(Real.pi / 2) ≤ south) (northBound : north ≤ Real.pi / 2)
    (ecc_nonnegative : 0 ≤ eccentricitySq) (ecc_admitted : eccentricitySq < 1)
    (upper_admitted : upperSq ≤ 1)
    (range : ∀ x ∈ Icc south north, lowerSq ≤ Real.sin x ^ 2 ∧ Real.sin x ^ 2 ≤ upperSq) :
    let sineDifference := Real.sin north - Real.sin south
    width * (densityFactor minor eccentricitySq lowerSq * sineDifference) ≤
      surfaceArea width south north minor eccentricitySq ∧
    surfaceArea width south north minor eccentricitySq ≤
      width * (densityFactor minor eccentricitySq upperSq * sineDifference) := by
  have actual := density_integrable minor eccentricitySq south north ecc_nonnegative ecc_admitted
  have low : IntervalIntegrable
      (fun x : ℝ => densityFactor minor eccentricitySq lowerSq * Real.cos x) volume south north :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have high : IntervalIntegrable
      (fun x : ℝ => densityFactor minor eccentricitySq upperSq * Real.cos x) volume south north :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have cosine (x : ℝ) (hx : x ∈ Icc south north) : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨southBound.trans hx.1, hx.2.trans northBound⟩
  have lower := intervalIntegral.integral_mono_on ordered low actual
    (fun x hx => mul_le_mul_of_nonneg_right
      (densityFactor_mono minor ecc_nonnegative ecc_admitted (range x hx).1 ((range x hx).2.trans upper_admitted))
      (cosine x hx))
  have upper := intervalIntegral.integral_mono_on ordered actual high
    (fun x hx => mul_le_mul_of_nonneg_right
      (densityFactor_mono minor ecc_nonnegative ecc_admitted (range x hx).2 upper_admitted) (cosine x hx))
  rw [intervalIntegral.integral_const_mul, integral_cos] at lower upper
  exact ⟨mul_le_mul_of_nonneg_left lower width_nonnegative, mul_le_mul_of_nonneg_left upper width_nonnegative⟩

/-- A lower sine-difference bound may safely be clamped to zero when the
rectangle lies between the poles. -/
theorem sine_difference_enclosure {south north southLo southHi northLo northHi : ℝ}
    (ordered : south ≤ north) (southBound : -(Real.pi / 2) ≤ south)
    (northBound : north ≤ Real.pi / 2)
    (southRange : southLo ≤ Real.sin south ∧ Real.sin south ≤ southHi)
    (northRange : northLo ≤ Real.sin north ∧ Real.sin north ≤ northHi) :
    max 0 (northLo - southHi) ≤ Real.sin north - Real.sin south ∧
      Real.sin north - Real.sin south ≤ northHi - southLo := by
  have mass : 0 ≤ ∫ x in south..north, Real.cos x :=
    intervalIntegral.integral_nonneg ordered
      (fun x hx => Real.cos_nonneg_of_mem_Icc ⟨southBound.trans hx.1, hx.2.trans northBound⟩)
  rw [integral_cos] at mass
  exact ⟨max_le mass (sub_le_sub northRange.1 southRange.2), sub_le_sub northRange.2 southRange.1⟩

end GeoLean.Numerics.AngularRectangleArea
