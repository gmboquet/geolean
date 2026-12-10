import GeoLean.Statistics.GaussianDensitySquare
import GeoLean.Statistics.ScalarCDFWeightedIntegral

/-!
# CRPS of an upper-truncated Gaussian

The centered probability-weighted first moment reverses its order of
integration. The resulting tail moment integrates the square of the
Gaussian density and evaluates at half the original variance.
-/

namespace GeoLean.Statistics.TruncatedGaussianCRPS

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf score)
open TruncatedGaussianLaw (law tail)
open scoped NNReal

noncomputable section

theorem centered_cdf_weighted_first_moment (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    (∫ x, (x - m) * cdf (law m v a) x ∂law m v a) =
      (v : ℝ) * tail m (v / 2) a / (2 * √(Real.pi * (v : ℝ)) * (tail m v a) ^ 2) := by
  letI := TruncatedGaussianLaw.law_probability m v hv a
  letI := TruncatedGaussianLaw.law_noAtoms m v hv a
  have hlin : Integrable (fun x : ℝ => x - m) (law m v a) :=
    (TruncatedGaussianLaw.integrable_id m v hv a).sub (integrable_const m)
  rw [ScalarCDFWeightedIntegral.cdf_weighted_integral_eq_upper _ hlin]
  have h : (∫ y, (∫ x in Ioi y, (x - m) ∂law m v a) ∂law m v a) =
      ∫ y, ((v : ℝ) / tail m v a) * gaussianPDFReal m v y ∂law m v a := by
    apply integral_congr_ae
    filter_upwards [ae_cond_mem (μ := gaussianReal m v) measurableSet_Ioi] with y hy
    rw [TruncatedGaussianLaw.centered_upper_first_moment m v hv hy.le]
    ring
  rw [h, integral_const_mul]
  have hf : (∫ y, gaussianPDFReal m v y ∂law m v a) =
      (tail m v a)⁻¹ * (∫ y in Ioi a, gaussianPDFReal m v y ∂gaussianReal m v) :=
    UpperTailConditionalLaw.integral_cond_upper _ _ _
  rw [hf, GaussianDensitySquare.integral_density_upper _ _ _ hv]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem score_of_cutoff_le (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) {a y : ℝ} (hy : a ≤ y) :
    score (law m v a) y =
      (y - m) * (2 * cdf (law m v a) y - 1) +
      2 * (v : ℝ) * gaussianPDFReal m v y / tail m v a -
      (v : ℝ) * tail m (v / 2) a / (√(Real.pi * (v : ℝ)) * (tail m v a) ^ 2) := by
  letI := TruncatedGaussianLaw.law_probability m v hv a
  letI := TruncatedGaussianLaw.law_noAtoms m v hv a
  rw [ScalarCDFWeightedIntegral.score_eq_centered_lower_and_weighted _
      (TruncatedGaussianLaw.integrable_id m v hv a) m y,
    TruncatedGaussianLaw.centered_first_moment m v hv,
    TruncatedGaussianLaw.centered_lower_first_moment m v hv hy,
    centered_cdf_weighted_first_moment m v hv]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem score_of_le_cutoff (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) {a y : ℝ} (hy : y ≤ a) :
    score (law m v a) y = score (law m v a) a + (a - y) := by
  letI := TruncatedGaussianLaw.law_probability m v hv a
  letI := TruncatedGaussianLaw.law_noAtoms m v hv a
  have h (z : ℝ) := ScalarCDFWeightedIntegral.score_eq_centered_lower_and_weighted
    (law m v a) (TruncatedGaussianLaw.integrable_id m v hv a) m z
  have hy' := h y
  have ha := h a
  rw [TruncatedGaussianLaw.cdf_of_le_cutoff m v hy,
    TruncatedGaussianLaw.centered_lower_first_moment_of_le m v hy] at hy'
  rw [TruncatedGaussianLaw.cdf_of_le_cutoff m v (le_refl a),
    TruncatedGaussianLaw.centered_lower_first_moment_of_le m v (le_refl a)] at ha
  linarith only [hy', ha]

end

end GeoLean.Statistics.TruncatedGaussianCRPS
