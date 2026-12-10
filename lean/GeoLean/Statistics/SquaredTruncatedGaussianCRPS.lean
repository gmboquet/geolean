import GeoLean.Statistics.GaussianDensitySquare
import GeoLean.Statistics.ScalarCDFWeightedIntegral
import GeoLean.Statistics.SquaredTruncatedGaussianLaw

/-!
# CRPS after squaring a truncated Gaussian

The first moment of the squared forecast comes from the second moment
of the underlying Gaussian. Reversing the probability-weighted
integral reduces the pair term to a first moment of the squared density.
-/

namespace GeoLean.Statistics.SquaredTruncatedGaussianCRPS

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf score)
open TruncatedGaussianLaw (tail)
open scoped NNReal

noncomputable section

/-- The upper integral of `(x + m)` times the squared Gaussian density. -/
def densityOverlap (m a : ℝ) (v : ℝ≥0) : ℝ :=
  (2 * √(Real.pi * (v : ℝ)))⁻¹ *
    (2 * m * tail m (v / 2) a + (v : ℝ) / 2 * gaussianPDFReal m (v / 2) a)

theorem densityOverlap_eq_integral (m a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    densityOverlap m a v = ∫ x in Ioi a, (x + m) * gaussianPDFReal m v x ∂gaussianReal m v := by
  have hh : v / 2 ≠ 0 := div_ne_zero hv (by norm_num)
  have hlinear :
      (∫ x in Ioi a, (x + m) ∂gaussianReal m (v / 2)) =
        2 * m * tail m (v / 2) a + (v : ℝ) / 2 * gaussianPDFReal m (v / 2) a := by
    have hlin : Integrable (fun x : ℝ => x - m) (gaussianReal m (v / 2)) :=
      (memLp_id_gaussianReal 1).integrable le_rfl |>.sub (integrable_const m)
    simp_rw [show ∀ x : ℝ, x + m = (x - m) + 2 * m by intro x; ring]
    rw [integral_add hlin.integrableOn (integrable_const _).integrableOn,
      TruncatedGaussianLaw.centered_gaussian_upper m (v / 2) hh,
      setIntegral_const, smul_eq_mul, tail]
    push_cast
    ring
  have hmul (x : ℝ) : gaussianPDFReal m v x * ((x + m) * gaussianPDFReal m v x) =
      (2 * √(Real.pi * (v : ℝ)))⁻¹ * (gaussianPDFReal m (v / 2) x * (x + m)) := by
    calc
      _ = (x + m) * (gaussianPDFReal m v x * gaussianPDFReal m v x) := by ring
      _ = _ := by rw [GaussianDensitySquare.density_mul_self m x v hv]; ring
  rw [densityOverlap, ← hlinear, gaussianReal_of_var_ne_zero _ hv,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF m v)
      (ae_of_all _ fun _ => gaussianPDF_lt_top) _ measurableSet_Ioi,
    gaussianReal_of_var_ne_zero _ hh,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF m (v / 2))
      (ae_of_all _ fun _ => gaussianPDF_lt_top) _ measurableSet_Ioi]
  simp_rw [toReal_gaussianPDF, smul_eq_mul, hmul, integral_const_mul]

private theorem integrable_linear_mul_pdf (F : Measure ℝ) (m : ℝ) (v : ℝ≥0)
    (hlin : Integrable (fun x : ℝ => x + m) F) :
    Integrable (fun x : ℝ => (x + m) * gaussianPDFReal m v x) F := by
  let B := (√(2 * Real.pi * (v : ℝ)))⁻¹
  have hmeas : Measurable (fun x : ℝ => (x + m) * gaussianPDFReal m v x) := by fun_prop
  apply (hlin.norm.const_mul B).mono' hmeas.aestronglyMeasurable
  filter_upwards with x
  have hex : Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hp : gaussianPDFReal m v x ≤ B := by
    rw [gaussianPDFReal_def]
    exact mul_le_of_le_one_right (show 0 ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ by positivity) hex
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg m v x)]
  calc
    _ ≤ |x + m| * B := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ = _ := mul_comm _ _

theorem cdf_weighted_conditional_second_moment (m a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ x, x ^ 2 * cdf (TruncatedGaussianLaw.law m v a) x ∂TruncatedGaussianLaw.law m v a) =
      (m ^ 2 + (v : ℝ)) / 2 + (v : ℝ) * densityOverlap m a v / (tail m v a) ^ 2 := by
  let F := TruncatedGaussianLaw.law m v a
  letI : IsProbabilityMeasure F := TruncatedGaussianLaw.law_probability m v hv a
  letI : NoAtoms F := TruncatedGaussianLaw.law_noAtoms m v hv a
  have hlin : Integrable (fun x : ℝ => x + m) F :=
    (TruncatedGaussianLaw.integrable_id m v hv a).add (integrable_const m)
  have hci : Integrable (cdf F) F := by
    simpa only [one_mul] using ScalarCDFWeightedIntegral.integrable_mul_cdf F (integrable_const (1 : ℝ))
  have hi : Integrable (fun x : ℝ => 1 - cdf F x) F := (integrable_const 1).sub hci
  have hp := integrable_linear_mul_pdf F m v hlin
  have he :
      (∫ y, (∫ x in Ioi y, x ^ 2 ∂F) ∂F) =
        ∫ y, (m ^ 2 + (v : ℝ)) * (1 - cdf F y) +
          ((v : ℝ) / tail m v a) * ((y + m) * gaussianPDFReal m v y) ∂F := by
    apply integral_congr_ae
    filter_upwards [ae_cond_mem (μ := gaussianReal m v) (s := Ioi a) measurableSet_Ioi] with y hy
    rw [GaussianUpperSecondMoment.conditional_upper_second_moment m v hv hy.le]
    ring
  change (∫ x, x ^ 2 * cdf F x ∂F) = _
  rw [ScalarCDFWeightedIntegral.cdf_weighted_integral_eq_upper F
    (GaussianUpperSecondMoment.conditional_integrable_sq m a v hv), he,
    integral_add (hi.const_mul _) (hp.const_mul _), integral_const_mul, integral_const_mul]
  rw [integral_sub (integrable_const 1) hci, integral_const, measureReal_univ_eq_one, one_smul,
    ScalarCDFWeightedIntegral.integral_cdf F]
  have hlo : (∫ x, (x + m) * gaussianPDFReal m v x ∂F) =
      (tail m v a)⁻¹ * ∫ x in Ioi a, (x + m) * gaussianPDFReal m v x ∂gaussianReal m v :=
    UpperTailConditionalLaw.integral_cond_upper _ _ _
  rw [hlo, ← densityOverlap_eq_integral m a v hv]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem cdf_weighted_first_moment (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, x * cdf (SquaredTruncatedGaussianLaw.law m v a) x ∂SquaredTruncatedGaussianLaw.law m v a) =
      (m ^ 2 + (v : ℝ)) / 2 + (v : ℝ) * densityOverlap m a v / (tail m v a) ^ 2 := by
  letI := SquaredTruncatedGaussianLaw.law_probability m v hv a
  have hm := ScalarCDFWeightedIntegral.cdf_measurable (SquaredTruncatedGaussianLaw.law m v a)
  change (∫ x, x * cdf (SquaredTruncatedGaussianLaw.law m v a) x
    ∂(TruncatedGaussianLaw.law m v a).map (fun x : ℝ => x ^ 2)) = _
  rw [integral_map (f := fun x : ℝ => x * cdf (SquaredTruncatedGaussianLaw.law m v a) x)
    (by fun_prop) (measurable_id.mul hm).aestronglyMeasurable,
    ← cdf_weighted_conditional_second_moment m a v hv]
  apply integral_congr_ae
  filter_upwards [ae_cond_mem (μ := gaussianReal m v) (s := Ioi a) measurableSet_Ioi] with x hx
  rw [SquaredTruncatedGaussianLaw.cdf_eq_sqrt m v ha (sq_nonneg x), Real.sqrt_sq (ha.trans hx.le)]

theorem score_of_cutoff_sq_le (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) {a y : ℝ} (ha : 0 ≤ a)
    (hy : a ^ 2 ≤ y) :
    score (SquaredTruncatedGaussianLaw.law m v a) y =
      (y - (m ^ 2 + (v : ℝ))) * (2 * cdf (TruncatedGaussianLaw.law m v a) (√y) - 1) +
        2 * (v : ℝ) * (√y + m) * gaussianPDFReal m v (√y) / tail m v a -
        2 * (v : ℝ) * densityOverlap m a v / (tail m v a) ^ 2 := by
  let F := SquaredTruncatedGaussianLaw.law m v a
  letI : IsProbabilityMeasure F := SquaredTruncatedGaussianLaw.law_probability m v hv a
  letI : NoAtoms F := SquaredTruncatedGaussianLaw.law_noAtoms m v hv a
  have hF := SquaredTruncatedGaussianLaw.integrable_id m a v hv
  change score F y = _
  rw [ScalarCRPSTruncatedMoments.score_eq_lower_moment_and_weighted_cdf F hF]
  have hsplit := integral_add_compl (s := Iic y) measurableSet_Iic hF
  have hup : (∫ x, x ∂F) - (∫ x in Iic y, x ∂F) = ∫ x in Ioi y, x ∂F := by
    rw [compl_Iic] at hsplit
    change (∫ x in Iic y, x ∂F) + (∫ x in Ioi y, x ∂F) = ∫ x, x ∂F at hsplit
    linarith only [hsplit]
  have hy' := (sq_nonneg a).trans hy
  have hb : a ≤ √y := (sq_le_sq₀ ha (Real.sqrt_nonneg y)).mp (by rwa [Real.sq_sqrt hy'])
  rw [hup, SquaredTruncatedGaussianLaw.upper_first_moment m v ha hy',
    GaussianUpperSecondMoment.conditional_upper_second_moment m v hv hb,
    SquaredTruncatedGaussianLaw.cdf_eq_sqrt m v ha hy', cdf_weighted_first_moment m v hv ha]
  ring

end

end GeoLean.Statistics.SquaredTruncatedGaussianCRPS
