import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Powered absolute moments of a centered Gaussian

The variance parameter is used directly. The Gamma integral gives all
positive real orders, including the fractional powers in a variogram score.
The zero-variance case uses the point mass at zero.
-/

namespace GeoLean.Statistics.GaussianAbsoluteMoments

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

def moment (p : ℝ) (v : ℝ≥0) : ℝ :=
  (2 * (v : ℝ)) ^ (p / 2) * Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi

theorem integrable_absolute_power (p : ℝ) (hp : 0 ≤ p) (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => |x| ^ p) (gaussianReal m v) := by
  have h := memLp_id_gaussianReal' (μ := m) (v := v) (ENNReal.ofReal p) (by simp)
  simpa only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofReal hp] using h.integrable_norm_rpow'

theorem absolute_power_integral (p : ℝ) (hp : 0 < p) (v : ℝ≥0) :
    (∫ x : ℝ, |x| ^ p ∂gaussianReal 0 v) = moment p v := by
  by_cases hv : v = 0
  · simp [hv, moment, Real.zero_rpow hp.ne', Real.zero_rpow (by positivity : p / 2 ≠ 0)]
  let s := 2 * (v : ℝ)
  have hs : 0 < s := by
    unfold s
    exact mul_pos two_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  let c := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  have hshift (x : ℝ) :
      gaussianPDFReal 0 v x • |x| ^ p = c * (|x| ^ p * Real.exp (-s⁻¹ * |x| ^ 2)) := by
    simp only [gaussianPDFReal_def, sub_zero, smul_eq_mul, sq_abs, c, s, ← neg_div, ← div_eq_mul_inv,
      neg_mul, mul_comm ((2 * (v : ℝ))⁻¹)]
    ring
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp_rw [hshift]
  rw [integral_const_mul, integral_comp_abs (f := fun x => x ^ p * Real.exp (-s⁻¹ * x ^ 2))]
  simp_rw [← Real.rpow_two]
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
    (by linarith : -1 < p) (inv_pos.mpr hs)]
  rw [show -(p + 1) / 2 = -((p + 1) / 2) by ring, Real.rpow_neg (inv_nonneg.mpr hs.le),
    Real.inv_rpow hs.le, inv_inv, show (p + 1) / 2 = p / 2 + 1 / 2 by ring,
    Real.rpow_add hs, ← Real.sqrt_eq_rpow]
  have hc : c = (Real.sqrt s * Real.sqrt Real.pi)⁻¹ := by
    unfold c
    rw [show 2 * Real.pi * (v : ℝ) = s * Real.pi by unfold s; ring, Real.sqrt_mul hs.le]
  rw [hc, moment]
  change _ = s ^ (p / 2) * Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi
  rw [show (p + 1) / 2 = p / 2 + 1 / 2 by ring]
  field_simp [Real.sqrt_ne_zero'.mpr hs, Real.sqrt_ne_zero'.mpr Real.pi_pos]

theorem twice_order_square (p : ℝ) (x : ℝ) :
    (|x| ^ p) ^ 2 = |x| ^ (2 * p) := by
  rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg x), mul_comm p]

theorem variance_absolute_power (p : ℝ) (hp : 0 < p) (v : ℝ≥0) :
    variance (fun x : ℝ => |x| ^ p) (gaussianReal 0 v) =
      moment (2 * p) v - moment p v ^ 2 := by
  have hs : MemLp (fun x : ℝ => |x| ^ p) 2 (gaussianReal 0 v) := by
    have hc : Continuous (fun x : ℝ => |x| ^ p) :=
      continuous_abs.rpow_const fun _ => Or.inr hp.le
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    simp_rw [twice_order_square]
    exact integrable_absolute_power _ (by positivity) _ _
  rw [variance_eq_sub hs]
  change (∫ x : ℝ, (|x| ^ p)^2 ∂gaussianReal 0 v) -
    (∫ x : ℝ, |x| ^ p ∂gaussianReal 0 v)^2 = _
  simp_rw [twice_order_square]
  rw [absolute_power_integral (2 * p) (by positivity) v, absolute_power_integral p hp v]

theorem moment_one (v : ℝ≥0) : moment 1 v = Real.sqrt (2 * (v : ℝ) / Real.pi) := by
  unfold moment
  norm_num [Real.Gamma_one, ← Real.sqrt_eq_rpow, Real.sqrt_div (show 0 ≤ 2 * (v : ℝ) by positivity)]

theorem moment_two (v : ℝ≥0) : moment 2 v = (v : ℝ) := by
  unfold moment
  norm_num
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

theorem moment_four (v : ℝ≥0) : moment 4 v = 3 * (v : ℝ) ^ 2 := by
  unfold moment
  norm_num [Real.rpow_two]
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  ring

theorem absolute_power_one_variance (v : ℝ≥0) :
    variance (fun x : ℝ => |x| ^ (1 : ℝ)) (gaussianReal 0 v) = (1 - 2 / Real.pi) * v := by
  rw [variance_absolute_power 1 one_pos, mul_one, moment_two, moment_one, Real.sq_sqrt (by positivity)]
  ring

theorem absolute_power_two_variance (v : ℝ≥0) :
    variance (fun x : ℝ => |x| ^ (2 : ℝ)) (gaussianReal 0 v) = 2 * (v : ℝ)^2 := by
  rw [variance_absolute_power 2 zero_lt_two, show (2 * 2 : ℝ) = 4 by norm_num, moment_four, moment_two]
  ring

end

end GeoLean.Statistics.GaussianAbsoluteMoments
