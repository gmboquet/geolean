import GeoLean.Statistics.GaussianExponentialTilt
import GeoLean.Statistics.ContinuousRankedProbabilityScore
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# An exponentiated Gaussian law

Log-location and log-variance parameterize the pushforward of a Gaussian
under the exponential. First moments up to a positive threshold are
Gaussian CDF values under the exponential tilt.
-/

namespace GeoLean.Statistics.LognormalLaw

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf)
open scoped NNReal ENNReal

noncomputable section

def law (m : ℝ) (v : ℝ≥0) : Measure ℝ := (gaussianReal m v).map Real.exp

instance lawProbability (m : ℝ) (v : ℝ≥0) : IsProbabilityMeasure (law m v) :=
  Measure.isProbabilityMeasure_map Real.measurable_exp.aemeasurable

theorem law_noAtoms (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) : NoAtoms (law m v) := by
  letI := noAtoms_gaussianReal (μ := m) hv
  refine ⟨fun y => ?_⟩
  rw [law, Measure.map_apply Real.measurable_exp (measurableSet_singleton y)]
  rcases (Real.exp ⁻¹' {y}).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, measure_empty]
  · have hsub : Real.exp ⁻¹' {y} ⊆ {x} := by
      intro z hz
      exact Set.mem_singleton_iff.mpr (Real.exp_injective (hz.trans hx.symm))
    exact measure_mono_null hsub (measure_singleton x)

private theorem exp_preimage_Iic_of_pos {y : ℝ} (hy : 0 < y) :
    Real.exp ⁻¹' Iic y = Iic (Real.log y) := by
  ext x
  change Real.exp x ≤ y ↔ x ≤ Real.log y
  have h : Real.exp x ≤ Real.exp (Real.log y) ↔ x ≤ Real.log y := Real.exp_le_exp
  rwa [Real.exp_log hy] at h

private theorem exp_preimage_Iic_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    Real.exp ⁻¹' Iic y = ∅ := by
  ext x
  change Real.exp x ≤ y ↔ False
  exact iff_false_intro (not_le_of_gt (hy.trans_lt (Real.exp_pos x)))

theorem cdf_exp (m x : ℝ) (v : ℝ≥0) :
    cdf (law m v) (Real.exp x) = cdf (gaussianReal m v) x := by
  rw [cdf, cdf, Measure.real, Measure.real, law, Measure.map_apply Real.measurable_exp measurableSet_Iic,
    exp_preimage_Iic_of_pos (Real.exp_pos _), Real.log_exp]

theorem cdf_of_pos (m : ℝ) (v : ℝ≥0) {y : ℝ} (hy : 0 < y) :
    cdf (law m v) y = cdf (gaussianReal m v) (Real.log y) := by
  have h := cdf_exp m (Real.log y) v
  rwa [Real.exp_log hy] at h

theorem cdf_of_nonpos (m : ℝ) (v : ℝ≥0) {y : ℝ} (hy : y ≤ 0) :
    cdf (law m v) y = 0 := by
  rw [cdf, Measure.real, law, Measure.map_apply Real.measurable_exp measurableSet_Iic,
    exp_preimage_Iic_of_nonpos hy, measure_empty, ENNReal.toReal_zero]

theorem integrable_id (m : ℝ) (v : ℝ≥0) :
    Integrable id (law m v) := by
  apply (integrable_map_measure continuous_id.aestronglyMeasurable Real.measurable_exp.aemeasurable).2
  simpa only [Function.comp_apply, id_eq, one_mul] using
    (integrable_exp_mul_gaussianReal (μ := m) (v := v) 1)

theorem first_moment (m : ℝ) (v : ℝ≥0) :
    (∫ y, y ∂law m v) = Real.exp (m + (v : ℝ) / 2) := by
  rw [law, integral_map (f := fun y : ℝ => y) Real.measurable_exp.aemeasurable
    continuous_id.aestronglyMeasurable]
  simpa only [one_mul, mul_one, one_pow, integral_const, measureReal_univ_eq_one, one_smul] using
    GaussianExponentialTilt.integral_exp_mul m 1 v (fun _ => 1)

theorem lower_first_moment_of_pos (m : ℝ) (v : ℝ≥0) {y : ℝ} (hy : 0 < y) :
    (∫ x in Iic y, x ∂law m v) =
      Real.exp (m + (v : ℝ) / 2) * cdf (gaussianReal (m + (v : ℝ)) v) (Real.log y) := by
  rw [← integral_indicator measurableSet_Iic, law,
    integral_map (f := (Iic y).indicator (fun x : ℝ => x)) Real.measurable_exp.aemeasurable
      (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable]
  have h (x : ℝ) : (Iic y).indicator (fun x : ℝ => x) (Real.exp x) =
      Real.exp (1 * x) * (Iic (Real.log y)).indicator (fun _ : ℝ => 1) x := by
    have hx : Real.exp x ≤ y ↔ x ≤ Real.log y := by
      have h : Real.exp x ≤ Real.exp (Real.log y) ↔ x ≤ Real.log y := Real.exp_le_exp
      rwa [Real.exp_log hy] at h
    simp [indicator, hx]
  simp_rw [h]
  rw [GaussianExponentialTilt.integral_exp_mul, integral_indicator_const (1 : ℝ) measurableSet_Iic,
    smul_eq_mul, mul_one, cdf]
  simp only [one_mul, mul_one, one_pow]

theorem lower_first_moment_of_nonpos (m : ℝ) (v : ℝ≥0) {y : ℝ} (hy : y ≤ 0) :
    (∫ x in Iic y, x ∂law m v) = 0 := by
  rw [← integral_indicator measurableSet_Iic, law,
    integral_map (f := (Iic y).indicator (fun x : ℝ => x)) Real.measurable_exp.aemeasurable
      (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable]
  have h (x : ℝ) : (Iic y).indicator (fun x : ℝ => x) (Real.exp x) = 0 :=
    indicator_of_notMem (s := Iic y) (not_le_of_gt (hy.trans_lt (Real.exp_pos x))) _
  simp_rw [h, integral_zero]

/-- The logarithmic change-of-variable density, extended by zero off the positive half-line. -/
def density (m : ℝ) (v : ℝ≥0) : ℝ → ℝ≥0∞ :=
  (Ioi 0).indicator (fun x => ENNReal.ofReal (gaussianPDFReal m v (Real.log x) / x))

theorem law_eq_withDensity (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    law m v = volume.withDensity (density m v) := by
  ext s hs
  rw [law, Measure.map_apply Real.measurable_exp hs, gaussianReal_apply m hv,
    withDensity_apply _ hs, density, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_comm (Ioi 0) s,
    ← Real.range_exp, ← image_preimage_eq_inter_range]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := Real.exp)
    (Real.measurable_exp hs) (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn]
  apply lintegral_congr
  intro x
  rw [abs_of_pos (Real.exp_pos x), Real.log_exp, ← ENNReal.ofReal_mul (Real.exp_pos x).le,
    mul_div_cancel₀ _ (Real.exp_ne_zero x), gaussianPDF_def]

theorem density_eq_standard_of_pos (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) {y : ℝ} (hy : 0 < y) :
    density m (σ ^ 2) y = ENNReal.ofReal
      (gaussianPDFReal 0 1 ((Real.log y - m) / (σ : ℝ)) / (y * (σ : ℝ))) := by
  have hs : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have h := gaussianPDFReal_inv_mul (μ := 0) (v := 1) hs.ne' (Real.log y - m)
  have hv : (⟨(σ : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = σ ^ 2 := NNReal.eq rfl
  rw [hv, mul_one, mul_zero, abs_of_pos hs, ← div_eq_inv_mul, gaussianPDFReal_sub, zero_add] at h
  rw [density, indicator_of_mem (show y ∈ Ioi 0 from hy)]
  congr 1
  rw [h]
  field_simp

theorem integrable_sq (m : ℝ) (v : ℝ≥0) :
    Integrable (fun y : ℝ => y ^ 2) (law m v) := by
  apply (integrable_map_measure (f := Real.exp) (g := fun y : ℝ => y ^ 2)
    (by fun_prop) Real.measurable_exp.aemeasurable).2
  simpa only [Function.comp_def, ← Real.exp_nat_mul, Nat.cast_ofNat] using
    (integrable_exp_mul_gaussianReal (μ := m) (v := v) 2)

theorem second_moment (m : ℝ) (v : ℝ≥0) :
    (∫ y, y ^ 2 ∂law m v) = Real.exp (2 * m + 2 * (v : ℝ)) := by
  rw [law, integral_map (f := fun y : ℝ => y ^ 2) Real.measurable_exp.aemeasurable (by fun_prop)]
  have h := GaussianExponentialTilt.integral_exp_mul m 2 v (fun _ => 1)
  simp only [mul_one, integral_const, measureReal_univ_eq_one, one_smul, ← mul_comm 2 m] at h
  convert h using 2
  · simp only [← Real.exp_nat_mul, Nat.cast_ofNat]
  · congr 1
    ring

theorem variance_eq (m : ℝ) (v : ℝ≥0) :
    variance id (law m v) =
      Real.exp (2 * m + (v : ℝ)) * (Real.exp (v : ℝ) - 1) := by
  have h : MemLp id 2 (law m v) :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).2 (integrable_sq m v)
  rw [variance_eq_sub h]
  change (∫ y, y ^ 2 ∂law m v) - (∫ y, y ∂law m v) ^ 2 = _
  rw [first_moment, second_moment, ← Real.exp_nat_mul, Nat.cast_ofNat,
    mul_sub, mul_one, ← Real.exp_add]
  congr 1 <;> congr 1 <;> ring

/-- Recover log-location and log-standard deviation from the first two moments. -/
theorem first_variance_recover_log_parameters (m : ℝ) (v : ℝ≥0) :
    let E := ∫ y, y ∂law m v
    let V := variance id (law m v)
    Real.log (E ^ 2 / √(V + E ^ 2)) = m ∧ √(Real.log (1 + V / E ^ 2)) = √(v : ℝ) := by
  dsimp only
  rw [first_moment, variance_eq]
  have hE : Real.exp (m + (v : ℝ) / 2) ^ 2 = Real.exp (2 * m + (v : ℝ)) := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    congr 1
    ring
  rw [hE]
  have hsum : Real.exp (2 * m + (v : ℝ)) * (Real.exp (v : ℝ) - 1) +
      Real.exp (2 * m + (v : ℝ)) = Real.exp (m + (v : ℝ)) ^ 2 := by
    rw [mul_sub, mul_one, sub_add_cancel, ← Real.exp_add, ← Real.exp_nat_mul, Nat.cast_ofNat]
    congr 1
    ring
  have hratio : 1 + Real.exp (2 * m + (v : ℝ)) * (Real.exp (v : ℝ) - 1) /
      Real.exp (2 * m + (v : ℝ)) = Real.exp (v : ℝ) := by
    rw [mul_comm, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
    ring
  rw [hsum, Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_sub, Real.log_exp, hratio, Real.log_exp]
  exact ⟨by ring, rfl⟩

end

end GeoLean.Statistics.LognormalLaw
