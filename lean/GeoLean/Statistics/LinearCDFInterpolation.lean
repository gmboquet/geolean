import GeoLean.Numerics.SimpsonPolynomialError
import GeoLean.Statistics.ContinuousRankedProbabilityScore

/-!
# Continuous distribution functions interpolated on a segment

An increasing affine CDF segment can be inverted for a quantile at any
probability between its endpoints. Its contribution to CRPS is an exact
quadratic integral on each side of the verifying observation.
-/

namespace GeoLean.Statistics.LinearCDFInterpolation

open MeasureTheory Set
open ContinuousRankedProbabilityScore (threshold)
open scoped Interval

noncomputable section

def interpolate (a b left right t : ℝ) : ℝ :=
  left + (right - left) * (t - a) / (b - a)

def inverse (a b left right p : ℝ) : ℝ :=
  a + (b - a) * (p - left) / (right - left)

theorem interpolate_inverse (a b left right p : ℝ) (hab : a < b) (hlevels : left < right) :
    interpolate a b left right (inverse a b left right p) = p := by
  unfold interpolate inverse
  field_simp [(sub_pos.mpr hab).ne', (sub_pos.mpr hlevels).ne']
  ring

theorem inverse_mem_segment (a b left right p : ℝ) (hab : a < b) (hlevels : left < right)
    (hp : p ∈ Icc left right) : inverse a b left right p ∈ Icc a b := by
  have h₀ : 0 ≤ (p - left) / (right - left) := div_nonneg (sub_nonneg.mpr hp.1)
    (sub_nonneg.mpr hlevels.le)
  have h₁ : (p - left) / (right - left) ≤ 1 := by
    apply (div_le_iff₀ (sub_pos.mpr hlevels)).2
    linarith [hp.2]
  have h₀' := mul_nonneg (sub_nonneg.mpr hab.le) h₀
  have h₁' := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hab.le)
  unfold inverse
  rw [mul_div_assoc]
  exact ⟨by linarith, by linarith⟩

theorem interpolate_strictMono (a b left right : ℝ) (hab : a < b) (hlevels : left < right) :
    StrictMono (interpolate a b left right) := by
  intro x y hxy
  unfold interpolate
  exact add_lt_add_left
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a) (sub_pos.mpr hlevels))
      (sub_pos.mpr hab)) _

def integratedSquare (a b vₐ vᵦ : ℝ) : ℝ :=
  (b - a) * (vₐ^2 + vₐ * vᵦ + vᵦ^2) / 3

theorem affine_square_integral (a b c d : ℝ) :
    (∫ t in a..b, (c + d * t)^2) = integratedSquare a b (c + d * a) (c + d * b) := by
  have h : (fun t : ℝ => (c + d * t)^2) =
      fun t => c^2 + 2 * c * d * t + d^2 * t^2 + 0 * t^3 := by
    funext t
    ring
  calc
    _ = Numerics.SimpsonPolynomialError.simpson (fun t => (c + d * t)^2) a b := by
      rw [h]
      exact (Numerics.SimpsonPolynomialError.simpson_cubic_exact a b (c^2) (2 * c * d) (d^2) 0).symm
    _ = _ := by unfold Numerics.SimpsonPolynomialError.simpson integratedSquare; ring

theorem interpolated_square_integral (a b left right c r s : ℝ) :
    (∫ t in r..s, (interpolate a b left right t - c)^2) =
      integratedSquare r s (interpolate a b left right r - c) (interpolate a b left right s - c) := by
  let d := (right - left) / (b - a)
  have h (t : ℝ) : interpolate a b left right t - c = (left - d * a - c) + d * t := by
    unfold interpolate d
    ring
  simp_rw [h]
  exact affine_square_integral r s _ _

theorem segment_crps (a b left right y : ℝ) (hab : a ≤ b) :
    let split := max a (min b y)
    (∫ t in a..b, (interpolate a b left right t - threshold y t)^2) =
      integratedSquare a split (interpolate a b left right a) (interpolate a b left right split) +
        integratedSquare split b (interpolate a b left right split - 1) (interpolate a b left right b - 1) := by
  let z := max a (min b y)
  let f := interpolate a b left right
  let loss := fun t => (f t - threshold y t)^2
  have haz : a ≤ z := le_max_left _ _
  have hzb : z ≤ b := max_le hab (min_le_left _ _)
  have hleft : loss =ᵐ[volume.restrict (Ι a z)] fun t => (f t - 0)^2 := by
    rw [uIoc_of_le haz, ← restrict_Ico_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have ht' : t < min b y := (lt_max_iff.mp ht.2).resolve_left (not_lt_of_ge ht.1)
    simp [loss, threshold, not_le_of_gt (ht'.trans_le (min_le_right _ _))]
  have hright : loss =ᵐ[volume.restrict (Ι z b)] fun t => (f t - 1)^2 := by
    rw [uIoc_of_le hzb]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : min b y < t := (le_max_right a (min b y)).trans_lt ht.1
    have hyt : y ≤ t := by
      by_contra! h
      exact (not_lt_of_ge (le_min ht.2 h.le)) ht'
    simp [loss, threshold, hyt]
  have hf : Continuous f := by unfold f interpolate; fun_prop
  have hli : IntervalIntegrable loss volume a z :=
    ((hf.sub continuous_const).pow 2).intervalIntegrable a z |>.congr_ae hleft.symm
  have hri : IntervalIntegrable loss volume z b :=
    ((hf.sub continuous_const).pow 2).intervalIntegrable z b |>.congr_ae hright.symm
  change (∫ t in a..b, loss t) =
    integratedSquare a z (f a) (f z) + integratedSquare z b (f z - 1) (f b - 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hli hri,
    intervalIntegral.integral_congr_ae_restrict hleft, intervalIntegral.integral_congr_ae_restrict hright]
  simp only [f]
  rw [interpolated_square_integral, interpolated_square_integral, sub_zero, sub_zero]

end

end GeoLean.Statistics.LinearCDFInterpolation
