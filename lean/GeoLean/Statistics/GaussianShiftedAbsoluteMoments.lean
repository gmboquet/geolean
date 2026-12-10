import GeoLean.Statistics.GaussianAbsoluteMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Powered absolute moments of a shifted Gaussian

Symmetrizing the density against an even function gives the centered
density times a hyperbolic cosine. Its nonnegative series can be
integrated term by term for each positive real order.
-/

namespace GeoLean.Statistics.GaussianShiftedAbsoluteMoments

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

def shiftExponent (m : ℝ) (v : ℝ≥0) : ℝ :=
  m ^ 2 / (2 * (v : ℝ))

def coefficient (m : ℝ) (v : ℝ≥0) (k : ℕ) : ℝ :=
  (m / (v : ℝ)) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)

def moment (p m : ℝ) (v : ℝ≥0) : ℝ :=
  if v = 0 then |m| ^ p else
    Real.exp (-shiftExponent m v) *
      ∑' k : ℕ, coefficient m v k * GaussianAbsoluteMoments.moment (p + 2 * (k : ℝ)) v

theorem coefficient_nonneg (m : ℝ) (v : ℝ≥0) (k : ℕ) : 0 ≤ coefficient m v k := by
  rw [coefficient, pow_mul]
  positivity

theorem symmetrized_density (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianPDFReal m v x + gaussianPDFReal (-m) v x) / 2 =
      Real.exp (-shiftExponent m v) *
        (gaussianPDFReal 0 v x * Real.cosh (m * x / (v : ℝ))) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hplus : -(x - m) ^ 2 / (2 * (v : ℝ)) =
      -shiftExponent m v + (-(x ^ 2) / (2 * (v : ℝ)) + m * x / (v : ℝ)) := by
    unfold shiftExponent
    field_simp
    ring
  have hminus : -(x - -m) ^ 2 / (2 * (v : ℝ)) =
      -shiftExponent m v + (-(x ^ 2) / (2 * (v : ℝ)) + -(m * x / (v : ℝ))) := by
    unfold shiftExponent
    field_simp
    ring
  simp only [gaussianPDFReal_def, sub_zero]
  rw [Real.cosh_eq, hplus, hminus]
  simp only [Real.exp_add]
  ring

private theorem integrable_density_iff (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ) :
    Integrable f (gaussianReal m v) ↔ Integrable (fun x => gaussianPDFReal m v x * f x) volume := by
  rw [gaussianReal_of_var_ne_zero _ hv]
  simpa only [toReal_gaussianPDF, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (g := f) (measurable_gaussianPDF m v)
      (ae_of_all volume fun _ => gaussianPDF_lt_top))

private def tilt (p m : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  |x| ^ p * Real.cosh (m * x / (v : ℝ))

private theorem density_mul_tilt (p m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 v x * tilt p m v x =
      (Real.exp (shiftExponent m v) / 2) *
        (gaussianPDFReal m v x * |x| ^ p + gaussianPDFReal (-m) v x * |x| ^ p) := by
  have h := congrArg (fun t : ℝ => Real.exp (shiftExponent m v) * t * |x| ^ p)
    (symmetrized_density m hv x)
  dsimp only at h
  rw [← mul_assoc (Real.exp (shiftExponent m v)), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul] at h
  unfold tilt
  calc
    _ = (gaussianPDFReal 0 v x * Real.cosh (m * x / (v : ℝ))) * |x| ^ p := by ring
    _ = _ := h.symm.trans (by ring)

private theorem tilt_integrable (p : ℝ) (hp : 0 ≤ p) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (tilt p m v) (gaussianReal 0 v) := by
  rw [integrable_density_iff 0 hv]
  simp_rw [density_mul_tilt p m hv]
  exact (((integrable_density_iff m hv _).1 (GaussianAbsoluteMoments.integrable_absolute_power p hp m v)).add
    ((integrable_density_iff (-m) hv _).1
      (GaussianAbsoluteMoments.integrable_absolute_power p hp (-m) v))).const_mul _

theorem absolute_power_integral_neg_mean (p m : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, |x| ^ p ∂gaussianReal (-m) v) = ∫ x : ℝ, |x| ^ p ∂gaussianReal m v := by
  have hmeas : Measurable (fun x : ℝ => |x| ^ p) := continuous_abs.measurable.pow_const _
  rw [← gaussianReal_map_neg (μ := m) (v := v), integral_map (by fun_prop) hmeas.aestronglyMeasurable]
  simp only [abs_neg]

theorem absolute_power_integral_tilt (p : ℝ) (hp : 0 ≤ p) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : ℝ, |x| ^ p ∂gaussianReal m v) =
      Real.exp (-shiftExponent m v) *
        ∫ x : ℝ, |x| ^ p * Real.cosh (m * x / (v : ℝ)) ∂gaussianReal 0 v := by
  have hplus := (integrable_density_iff m hv _).1
    (GaussianAbsoluteMoments.integrable_absolute_power p hp m v)
  have hminus := (integrable_density_iff (-m) hv _).1
    (GaussianAbsoluteMoments.integrable_absolute_power p hp (-m) v)
  change _ = _ * ∫ x, tilt p m v x ∂gaussianReal 0 v
  rw [integral_gaussianReal_eq_integral_smul hv (f := tilt p m v)]
  simp_rw [smul_eq_mul, density_mul_tilt p m hv, integral_const_mul, integral_add hplus hminus]
  have h (a : ℝ) : (∫ x, gaussianPDFReal a v x * |x| ^ p) =
      ∫ x, |x| ^ p ∂gaussianReal a v := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    rfl
  rw [h m, h (-m), absolute_power_integral_neg_mean, ← mul_assoc, div_eq_mul_inv,
    ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  ring

private def term (p m : ℝ) (v : ℝ≥0) (k : ℕ) (x : ℝ) : ℝ :=
  coefficient m v k * |x| ^ (p + 2 * (k : ℝ))

private theorem term_nonneg (p m : ℝ) (v : ℝ≥0) (k : ℕ) (x : ℝ) :
    0 ≤ term p m v k x :=
  mul_nonneg (coefficient_nonneg m v k) (Real.rpow_nonneg (abs_nonneg x) _)

private theorem term_integrable (p : ℝ) (hp : 0 < p) (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (term p m v k) (gaussianReal 0 v) :=
  (GaussianAbsoluteMoments.integrable_absolute_power _ (by positivity) 0 v).const_mul _

private theorem hasSum_term (p : ℝ) (hp : 0 < p) (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasSum (fun k => term p m v k x) (tilt p m v x) := by
  have h := (Real.hasSum_cosh (m * x / (v : ℝ))).mul_left (|x| ^ p)
  convert h using 1
  ext k
  unfold term coefficient
  by_cases hx : x = 0
  · subst x
    rw [abs_zero, Real.zero_rpow hp.ne', Real.zero_rpow (by positivity : 0 < p + 2 * (k : ℝ)).ne',
      zero_mul, mul_zero]
  · have habs : 0 < |x| := abs_pos.mpr hx
    rw [Real.rpow_add habs, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast,
      show m * x / (v : ℝ) = (m / (v : ℝ)) * x by ring, mul_pow]
    have hpow : |x| ^ (2 * k) = x ^ (2 * k) := by
      rw [pow_mul, pow_mul x, sq_abs]
    rw [hpow]
    ring

private theorem hasSum_centered_integrals (p : ℝ) (hp : 0 < p) (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    HasSum (fun k => ∫ x, term p m v k x ∂gaussianReal 0 v)
      (∫ x, tilt p m v x ∂gaussianReal 0 v) := by
  have hint := tilt_integrable p hp.le m hv
  exact hasSum_integral_of_dominated_convergence (term p m v)
    (fun k => (term_integrable p hp m v k).aestronglyMeasurable)
    (fun k => ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg p m v k x)])
    (ae_of_all _ fun x => (hasSum_term p hp m v x).summable)
    (by simpa only [funext fun x => (hasSum_term p hp m v x).tsum_eq] using hint)
    (ae_of_all _ fun x => hasSum_term p hp m v x)

theorem hasSum_moment_series (p : ℝ) (hp : 0 < p) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasSum (fun k : ℕ => coefficient m v k * GaussianAbsoluteMoments.moment (p + 2 * (k : ℝ)) v)
      (∫ x : ℝ, |x| ^ p * Real.cosh (m * x / (v : ℝ)) ∂gaussianReal 0 v) := by
  have h (k : ℕ) : (∫ x, term p m v k x ∂gaussianReal 0 v) =
      coefficient m v k * GaussianAbsoluteMoments.moment (p + 2 * (k : ℝ)) v := by
    simp only [term, integral_const_mul]
    rw [GaussianAbsoluteMoments.absolute_power_integral _ (by positivity)]
  simpa only [h] using hasSum_centered_integrals p hp m hv

theorem absolute_power_integral (p : ℝ) (hp : 0 < p) (m : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, |x| ^ p ∂gaussianReal m v) = moment p m v := by
  by_cases hv : v = 0
  · simp [hv, moment, gaussianReal_zero_var]
  · rw [moment, if_neg hv, absolute_power_integral_tilt p hp.le m hv,
      (hasSum_moment_series p hp m hv).tsum_eq]

theorem variance_absolute_power (p : ℝ) (hp : 0 < p) (m : ℝ) (v : ℝ≥0) :
    variance (fun x : ℝ => |x| ^ p) (gaussianReal m v) =
      moment (2 * p) m v - moment p m v ^ 2 := by
  have hc : Continuous (fun x : ℝ => |x| ^ p) :=
    continuous_abs.rpow_const fun _ => Or.inr hp.le
  have hs : MemLp (fun x : ℝ => |x| ^ p) 2 (gaussianReal m v) := by
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    simp_rw [GaussianAbsoluteMoments.twice_order_square]
    exact GaussianAbsoluteMoments.integrable_absolute_power _ (by positivity) _ _
  rw [variance_eq_sub hs]
  change (∫ x : ℝ, (|x| ^ p)^2 ∂gaussianReal m v) -
    (∫ x : ℝ, |x| ^ p ∂gaussianReal m v)^2 = _
  simp_rw [GaussianAbsoluteMoments.twice_order_square]
  rw [absolute_power_integral _ (by positivity), absolute_power_integral p hp]

end

end GeoLean.Statistics.GaussianShiftedAbsoluteMoments
