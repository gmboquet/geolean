import GeoLean.Statistics.TruncatedGaussianLaw
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Second moments on a Gaussian upper tail

The derivative of the centered coordinate times the density gives the
centered square minus the variance. The resulting boundary term yields
the second moment of a Gaussian restricted to any upper tail.
-/

namespace GeoLean.Statistics.GaussianUpperSecondMoment

open MeasureTheory Set Filter ProbabilityTheory
open TruncatedGaussianLaw (tail law)
open scoped NNReal Topology

noncomputable section

theorem gaussian_integrable_sq (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal m v) :=
  (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).1 (memLp_id_gaussianReal 2)

private theorem primitive_derivative (m x : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    HasDerivAt (fun t => -(v : ℝ) * ((t - m) * gaussianPDFReal m v t))
      (gaussianPDFReal m v x * ((x - m) ^ 2 - (v : ℝ))) x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hlin := (hasDerivAt_id x).sub_const m
  have hpdf := ((hlin.pow 2).neg.div_const (2 * (v : ℝ))).exp.const_mul
    (√(2 * Real.pi * (v : ℝ)))⁻¹
  have h := (hlin.mul hpdf).const_mul (-(v : ℝ))
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSubDiff,
    pow_one, mul_one, one_mul] at h
  simp only [gaussianPDFReal_def]
  convert h using 1
  field_simp
  ring

private theorem primitive_tendsto (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Tendsto (fun t => -(v : ℝ) * ((t - m) * gaussianPDFReal m v t)) atTop (𝓝 0) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs : Tendsto (fun t : ℝ => t - m) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-m) tendsto_id
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (a := (2 * (v : ℝ))⁻¹) (by positivity) 1
  have hh := ((h.mono_left atTop_le_cocompact).comp hs).const_mul
    (-(v : ℝ) * (√(2 * Real.pi * (v : ℝ)))⁻¹)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop m] with x hx
  simp only [Function.comp_apply, Real.rpow_one, abs_of_nonneg (sub_nonneg.mpr hx), gaussianPDFReal_def]
  have hex : -(2 * (v : ℝ))⁻¹ * (x - m) ^ 2 = -(x - m) ^ 2 / (2 * (v : ℝ)) := by
    ring
  rw [hex]
  ring

private theorem correction_integrable (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => (x - m) ^ 2 - (v : ℝ)) (gaussianReal m v) :=
  ((memLp_two_iff_integrable_sq (f := fun x : ℝ => x - m) (by fun_prop)).1
    ((memLp_id_gaussianReal 2).sub (memLp_const m))).sub (integrable_const _)

theorem centered_correction_upper (m a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ x in Ioi a, ((x - m) ^ 2 - (v : ℝ)) ∂gaussianReal m v) =
      (v : ℝ) * (a - m) * gaussianPDFReal m v a := by
  have hc := correction_integrable m v
  have hc' : Integrable (fun x => gaussianPDFReal m v x * ((x - m) ^ 2 - (v : ℝ))) := by
    rw [gaussianReal_of_var_ne_zero _ hv] at hc
    simpa only [toReal_gaussianPDF, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF m v)
        (ae_of_all volume fun _ => gaussianPDF_lt_top)).1 hc
  rw [gaussianReal_of_var_ne_zero _ hv, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_gaussianPDF m v) (ae_of_all _ fun _ => gaussianPDF_lt_top) _ measurableSet_Ioi]
  simp only [toReal_gaussianPDF, smul_eq_mul]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => primitive_derivative m x v hv)
    hc'.integrableOn (primitive_tendsto m v hv)]
  ring

theorem gaussian_upper_second_moment (m a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ x in Ioi a, x ^ 2 ∂gaussianReal m v) =
      (m ^ 2 + (v : ℝ)) * tail m v a + (v : ℝ) * (a + m) * gaussianPDFReal m v a := by
  have he (x : ℝ) : x ^ 2 = ((x - m) ^ 2 - (v : ℝ)) + 2 * m * (x - m) + (m ^ 2 + (v : ℝ)) := by ring
  have hc := correction_integrable m v
  have hlin : Integrable (fun x : ℝ => x - m) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl |>.sub (integrable_const m)
  have ht : Integrable (fun x : ℝ => 2 * m * (x - m)) (gaussianReal m v) :=
    hlin.const_mul (2 * m)
  have hsum : Integrable (fun x : ℝ => ((x - m) ^ 2 - (v : ℝ)) + 2 * m * (x - m))
      (gaussianReal m v) := hc.add ht
  conv_lhs => enter [2, x]; rw [he x]
  rw [integral_add hsum.integrableOn (integrable_const _).integrableOn,
    integral_add hc.integrableOn ht.integrableOn, integral_const_mul,
    centered_correction_upper m a v hv, TruncatedGaussianLaw.centered_gaussian_upper m v hv,
    setIntegral_const, smul_eq_mul, tail]
  ring

theorem conditional_integrable_sq (m a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Integrable (fun x : ℝ => x ^ 2) (law m v a) :=
  UpperTailConditionalLaw.integrable_cond_upper _ a (TruncatedGaussianLaw.measure_tail_ne_zero m v hv a)
    (gaussian_integrable_sq m v)

theorem conditional_upper_second_moment (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) {a y : ℝ} (hy : a ≤ y) :
    (∫ x in Ioi y, x ^ 2 ∂law m v a) =
      (m ^ 2 + (v : ℝ)) * (1 - ContinuousRankedProbabilityScore.cdf (law m v a) y) +
        (v : ℝ) * (y + m) * gaussianPDFReal m v y / tail m v a := by
  letI := TruncatedGaussianLaw.law_probability m v hv a
  have hyset : Ioi y ∩ Ioi a = Ioi y := inter_eq_left.mpr (fun _ hx => hy.trans_lt hx)
  have hg : tail m v y = ∫ x in Ioi y, gaussianPDFReal m v x := by
    rw [tail, Measure.real, gaussianReal_apply_eq_integral m hv,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have htail : 1 - ContinuousRankedProbabilityScore.cdf (law m v a) y =
      tail m v y / tail m v a := by
    rw [ContinuousRankedProbabilityScore.cdf, ← measureReal_univ_eq_one (μ := law m v a),
      ← measureReal_compl measurableSet_Iic, compl_Iic, TruncatedGaussianLaw.law_real_apply m v hv,
      hyset, ← hg, div_eq_inv_mul]
  rw [htail, law, UpperTailConditionalLaw.setIntegral_cond_upper _ _ measurableSet_Ioi, hyset,
    gaussian_upper_second_moment m y v hv]
  change (tail m v a)⁻¹ * _ = _
  ring

end

end GeoLean.Statistics.GaussianUpperSecondMoment
