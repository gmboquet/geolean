import GeoLean.Statistics.ContinuousRankedProbabilityScore
import GeoLean.Statistics.GaussianShiftedAbsoluteMoments
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Truncated first moments of a Gaussian law

Integrating the derivative of the density on a half-line yields the
truncated first moment. Splitting at zero then gives the standard
Gaussian PDF/CDF expression for the absolute first moment.
-/

namespace GeoLean.Statistics.GaussianTruncatedMoments

open MeasureTheory Set Filter
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf)
open scoped NNReal Topology

noncomputable section

private theorem density_times_integrable_iff (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ) :
    Integrable f (gaussianReal m v) ↔ Integrable (fun x => gaussianPDFReal m v x * f x) volume := by
  rw [gaussianReal_of_var_ne_zero _ hv]
  simpa only [toReal_gaussianPDF, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (g := f) (measurable_gaussianPDF m v)
      (ae_of_all volume fun _ => gaussianPDF_lt_top))

private theorem density_antiderivative (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (fun t => -(v : ℝ) * gaussianPDFReal m v t)
      (gaussianPDFReal m v x * (x - m)) x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [gaussianPDFReal_def]
  have h := (((((hasDerivAt_id x).sub_const m).pow 2).neg.div_const (2 * (v : ℝ))).exp.const_mul
    (√(2 * Real.pi * (v : ℝ)))⁻¹).const_mul (-(v : ℝ))
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSubDiff,
    pow_one, mul_one] at h
  convert h using 1
  field_simp

private theorem density_tendsto_atBot (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Tendsto (fun x => -(v : ℝ) * gaussianPDFReal m v x) atBot (𝓝 0) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hs : Tendsto (fun x : ℝ => m - x) atBot atTop :=
    tendsto_atTop_add_const_right _ m tendsto_neg_atBot_atTop |>.congr
      (fun x => by ring)
  have hpow : Tendsto (fun x : ℝ => (m - x) ^ 2) atBot atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hs
  have hneg : Tendsto (fun x : ℝ => - (x - m) ^ 2 / (2 * v)) atBot atBot := by
    apply (hpow.const_mul_atTop_of_neg (neg_lt_zero.mpr (show 0 < (2 * (v : ℝ))⁻¹ by positivity))).congr
    intro x
    rw [neg_mul, inv_mul_eq_div, ← neg_div]
    ring
  have h := ((Real.tendsto_exp_atBot.comp hneg).const_mul
    (√(2 * Real.pi * (v : ℝ)))⁻¹).const_mul (-(v : ℝ))
  simpa only [Function.comp_def, mul_zero, gaussianPDFReal_def] using h

theorem centered_lower_first_moment (m t : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ x in Iic t, (x - m) ∂gaussianReal m v) = -(v : ℝ) * gaussianPDFReal m v t := by
  have hlin : Integrable (fun x : ℝ => x - m) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl |>.sub (integrable_const m)
  have hint := (density_times_integrable_iff m hv _).mp hlin
  have FTC := integral_Iic_of_hasDerivAt_of_tendsto' (a := t)
    (fun x _ => density_antiderivative m hv x) hint.integrableOn (density_tendsto_atBot m v hv)
  rw [← integral_indicator measurableSet_Iic, integral_gaussianReal_eq_integral_smul hv]
  have hweight : (fun x => gaussianPDFReal m v x • (Iic t).indicator (fun x => x - m) x) =
      (Iic t).indicator (fun x => gaussianPDFReal m v x * (x - m)) := by
    funext x
    by_cases hx : x ∈ Iic t <;> simp [hx, smul_eq_mul]
  rw [hweight, integral_indicator measurableSet_Iic, FTC, sub_zero]

theorem lower_first_moment (m t : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ x in Iic t, x ∂gaussianReal m v) = m * cdf (gaussianReal m v) t -
      (v : ℝ) * gaussianPDFReal m v t := by
  have hlin : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h := centered_lower_first_moment m t v hv
  rw [integral_sub hlin.integrableOn (integrable_const m).integrableOn, setIntegral_const,
    smul_eq_mul] at h
  unfold cdf
  linarith

theorem absolute_first_moment_eq_density_cdf (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    GaussianShiftedAbsoluteMoments.moment 1 m v =
      m * (1 - 2 * cdf (gaussianReal m v) 0) + 2 * (v : ℝ) * gaussianPDFReal m v 0 := by
  have hlin : Integrable id (gaussianReal m v) := (memLp_id_gaussianReal 1).integrable le_rfl
  have hcut : Integrable (fun x => 2 * (Iic (0 : ℝ)).indicator id x) (gaussianReal m v) :=
    (hlin.indicator measurableSet_Iic).const_mul 2
  have hsplit (x : ℝ) : |x| = x - 2 * (Iic (0 : ℝ)).indicator id x := by
    by_cases hx : x ≤ 0
    · simp [hx, abs_of_nonpos hx]
      ring
    · simp [hx, abs_of_nonneg (le_of_lt (lt_of_not_ge hx))]
  rw [← GaussianShiftedAbsoluteMoments.absolute_power_integral 1 one_pos]
  simp_rw [Real.rpow_one, hsplit]
  change (∫ x, id x - 2 * (Iic (0 : ℝ)).indicator id x ∂gaussianReal m v) = _
  rw [integral_sub hlin hcut, integral_const_mul,
    integral_indicator measurableSet_Iic]
  simp only [id_eq, integral_id_gaussianReal, lower_first_moment m 0 v hv]
  ring


/-- Translate and rescale the standard normal distribution before evaluating its CDF. -/
theorem cdf_eq_standard (m t : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    cdf (gaussianReal m v) t = cdf (gaussianReal 0 1) ((t - m) / √(v : ℝ)) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hsq := Real.sq_sqrt (le_of_lt hv')
  have hs := Real.sqrt_pos.2 hv'
  have hmul : (gaussianReal 0 1).map (fun x => √(v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq hsq
  have hmap : (gaussianReal 0 1).map (fun x => √(v : ℝ) * x + m) = gaussianReal m v := by
    rw [show (fun x : ℝ => √(v : ℝ) * x + m) = (· + m) ∘ (√(v : ℝ) * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hmul, gaussianReal_map_add_const, zero_add]
  have hpre : (fun x : ℝ => √(v : ℝ) * x + m) ⁻¹' Iic t = Iic ((t - m) / √(v : ℝ)) := by
    ext x
    change √(v : ℝ) * x + m ≤ t ↔ x ≤ (t - m) / √(v : ℝ)
    rw [le_div_iff₀ hs, mul_comm x, le_sub_iff_add_le]
  rw [cdf, cdf, Measure.real, Measure.real, ← hmap, Measure.map_apply (by fun_prop) measurableSet_Iic,
    hpre]

theorem absolute_first_moment_even (m : ℝ) (v : ℝ≥0) :
    GaussianShiftedAbsoluteMoments.moment 1 (-m) v = GaussianShiftedAbsoluteMoments.moment 1 m v := by
  simp_rw [← GaussianShiftedAbsoluteMoments.absolute_power_integral 1 one_pos, Real.rpow_one]
  rw [← gaussianReal_map_neg, integral_map (by fun_prop) continuous_abs.aestronglyMeasurable]
  simp

/-- The classical absolute moment formula with the standard normal PDF and CDF. -/
theorem absolute_first_moment_eq_standard (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    GaussianShiftedAbsoluteMoments.moment 1 m v =
      2 * √(v : ℝ) * gaussianPDFReal 0 1 (m / √(v : ℝ)) +
        m * (2 * cdf (gaussianReal 0 1) (m / √(v : ℝ)) - 1) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hs := Real.sqrt_pos.2 hv'
  have hsq := Real.sq_sqrt (le_of_lt hv')
  have hpdf : (v : ℝ) * gaussianPDFReal (-m) v 0 =
      √(v : ℝ) * gaussianPDFReal 0 1 (m / √(v : ℝ)) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, zero_sub, neg_neg, sub_zero, mul_one]
    have he : -(m ^ 2) / (2 * (v : ℝ)) = -((m / √(v : ℝ)) ^ 2) / 2 := by
      rw [div_pow, hsq]
      ring
    rw [he, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (v : ℝ), mul_inv_rev]
    calc
      _ = ((v : ℝ) / √(v : ℝ)) *
          ((√(2 * Real.pi))⁻¹ * Real.exp (-((m / √(v : ℝ)) ^ 2) / 2)) := by
        ring
      _ = _ := by
        have hdiv : (v : ℝ) / √(v : ℝ) = √(v : ℝ) := (div_eq_iff hs.ne').2 (by nlinarith)
        rw [hdiv]
  rw [← absolute_first_moment_even m v, absolute_first_moment_eq_density_cdf (-m) v hv,
    cdf_eq_standard (-m) 0 v hv, zero_sub, neg_neg, mul_assoc 2, hpdf]
  ring

end

end GeoLean.Statistics.GaussianTruncatedMoments
