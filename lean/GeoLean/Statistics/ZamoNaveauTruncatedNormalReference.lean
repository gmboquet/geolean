import GeoLean.Statistics.TruncatedGaussianCRPS

/-!
# The truncated-normal row of Zamo and Naveau (2018), Table 1

Thorarinsdottir and Gneiting (2010), Section 2.3, express the score of a
normal forecast conditioned above zero in terms of the standard Gaussian
CDF and density. The cited formula assumes a positive scale and a
nonnegative observation.
-/

namespace GeoLean.Statistics.ZamoNaveauTruncatedNormalReference

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf score)
open TruncatedGaussianLaw (law tail)
open scoped NNReal

noncomputable section

def reference (m : ℝ) (σ : ℝ≥0) (y : ℝ) : ℝ :=
  let q := cdf (gaussianReal 0 1) (m / (σ : ℝ))
  let z := (y - m) / (σ : ℝ)
  (σ : ℝ) / q ^ 2 *
    (z * q * (2 * cdf (gaussianReal 0 1) z + q - 2) +
      2 * gaussianPDFReal 0 1 z * q -
      (√Real.pi)⁻¹ * cdf (gaussianReal 0 1) (√2 * m / (σ : ℝ)))

private theorem density_eq_standard (m y : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) :
    gaussianPDFReal m (σ ^ 2) y = gaussianPDFReal 0 1 ((y - m) / (σ : ℝ)) / (σ : ℝ) := by
  have hs : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have h := gaussianPDFReal_inv_mul (μ := 0) (v := 1) hs.ne' (y - m)
  have hv : (⟨(σ : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = σ ^ 2 := NNReal.eq rfl
  rw [hv, mul_one, mul_zero, abs_of_pos hs, ← div_eq_inv_mul, gaussianPDFReal_sub, zero_add] at h
  rw [h, mul_comm, mul_div_cancel_right₀ _ hs.ne']

theorem normalizer_eq_standard_cdf (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) :
    tail m (σ ^ 2) 0 = cdf (gaussianReal 0 1) (m / (σ : ℝ)) := by
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero _ hσ.ne'
  rw [TruncatedGaussianLaw.tail_eq_reflected_cdf m _ hv,
    GaussianTruncatedMoments.cdf_eq_standard (-m) _ _ hv, neg_zero, zero_sub, neg_neg,
    NNReal.coe_pow, Real.sqrt_sq (NNReal.coe_nonneg σ)]

private theorem half_variance_tail (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) :
    tail m (σ ^ 2 / 2) 0 = cdf (gaussianReal 0 1) (√2 * m / (σ : ℝ)) := by
  have hv : σ ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero _ hσ.ne') (by norm_num)
  have hs : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  rw [TruncatedGaussianLaw.tail_eq_reflected_cdf m _ hv,
    GaussianTruncatedMoments.cdf_eq_standard (-m) _ _ hv, neg_zero, zero_sub, neg_neg]
  congr 1
  push_cast
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hs.le]
  field_simp

theorem table_one_truncated_normal_density (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) (s : Set ℝ) :
    (law m (σ ^ 2) 0).real s =
      ∫ y in s ∩ Ioi 0, gaussianPDFReal 0 1 ((y - m) / (σ : ℝ)) /
        ((σ : ℝ) * cdf (gaussianReal 0 1) (m / (σ : ℝ))) := by
  rw [TruncatedGaussianLaw.law_real_apply m _ (pow_ne_zero _ hσ.ne'),
    normalizer_eq_standard_cdf m σ hσ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [density_eq_standard m y σ hσ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem table_one_truncated_normal_reference (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ)
    {y : ℝ} (hy : 0 ≤ y) :
    score (law m (σ ^ 2) 0) y = reference m σ y := by
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero _ hσ.ne'
  have hs : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hc : ∀ x, cdf (gaussianReal m (σ ^ 2)) x = cdf (gaussianReal 0 1) ((x - m) / (σ : ℝ)) := by
    intro x
    rw [GaussianTruncatedMoments.cdf_eq_standard m _ _ hv, NNReal.coe_pow, Real.sqrt_sq hs.le]
  have hq := TruncatedGaussianLaw.tail_pos m _ hv 0
  rw [normalizer_eq_standard_cdf m σ hσ] at hq
  have htail : cdf (gaussianReal m (σ ^ 2)) 0 = 1 - tail m (σ ^ 2) 0 := by
    rw [tail, cdf, ← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one,
      sub_sub_cancel]
  rw [TruncatedGaussianCRPS.score_of_cutoff_le m _ hv hy,
    TruncatedGaussianLaw.cdf_of_cutoff_le m _ hy, hc y, htail,
    normalizer_eq_standard_cdf m σ hσ, half_variance_tail m σ hσ, density_eq_standard m y σ hσ]
  push_cast
  rw [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hs.le]
  unfold reference
  field_simp
  ring

theorem reference_below_zero (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) {y : ℝ} (hy : y ≤ 0) :
    score (law m (σ ^ 2) 0) y = reference m σ 0 - y := by
  rw [TruncatedGaussianCRPS.score_of_le_cutoff m _ (pow_ne_zero _ hσ.ne') hy,
    table_one_truncated_normal_reference m σ hσ le_rfl, zero_sub, sub_eq_add_neg]


private theorem standard_cdf_reflection (z : ℝ) :
    cdf (gaussianReal 0 1) z = 1 - cdf (gaussianReal 0 1) (-z) := by
  have h := TruncatedGaussianLaw.tail_eq_reflected_cdf 0 1 one_ne_zero z
  rw [neg_zero, tail, ← compl_Iic, measureReal_compl measurableSet_Iic,
    measureReal_univ_eq_one, ← cdf] at h
  linarith only [h]

/-- The survival form avoids subtracting two values near one in the CDF term. -/
theorem reference_eq_survival_form (m : ℝ) (σ : ℝ≥0) (y : ℝ) :
    reference m σ y =
      let q := cdf (gaussianReal 0 1) (m / (σ : ℝ))
      let z := (y - m) / (σ : ℝ)
      (σ : ℝ) / q ^ 2 *
        (z * q * (q - 2 * cdf (gaussianReal 0 1) (-z)) +
          2 * gaussianPDFReal 0 1 z * q -
          (√Real.pi)⁻¹ * cdf (gaussianReal 0 1) (√2 * m / (σ : ℝ))) := by
  unfold reference
  dsimp only
  rw [standard_cdf_reflection ((y - m) / (σ : ℝ))]
  ring

private theorem standard_cdf_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  have h := standard_cdf_reflection 0
  rw [neg_zero] at h
  linarith only [h]

theorem normalizer_ge_half (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) (hm : 0 ≤ m) :
    1 / 2 ≤ tail m (σ ^ 2) 0 := by
  rw [normalizer_eq_standard_cdf m σ hσ, ← standard_cdf_zero]
  simpa only [ProbabilityTheory.cdf_eq_real, cdf] using
    ProbabilityTheory.monotone_cdf (gaussianReal 0 1) (show 0 ≤ m / (σ : ℝ) by positivity)

theorem normalizer_error_of_nonneg_mean (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hm : 0 ≤ m) {q' : ℝ} (hq' : 1 / 2 ≤ q') :
    |(q' ^ 2)⁻¹ - (tail m (σ ^ 2) 0 ^ 2)⁻¹| ≤ 16 * |q' - tail m (σ ^ 2) 0| :=
  UpperTailConditionalLaw.normalizer_inverse_square_error _ _ (normalizer_ge_half m σ hσ hm) hq'

end

end GeoLean.Statistics.ZamoNaveauTruncatedNormalReference
