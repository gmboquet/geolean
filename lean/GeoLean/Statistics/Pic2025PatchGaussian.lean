import GeoLean.Statistics.Pic2025ScoringRules
import GeoLean.Statistics.EnsembleRankCoupling
import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Gaussian patch means and the case-study rank rearrangement

Pic et al. (2025), Eq. (15), Appendix F3, and Section 6. A field averaging
operator carries a jointly Gaussian forecast to a real Gaussian. Its
mean is the mean of site means, and its variance is the average of all
ordered-pair covariances over the patch.
-/

namespace GeoLean.Statistics.Pic2025PatchGaussian

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {Site : Type*} [Fintype Site]

def patchAverage (patch : Finset Site) : (Site → ℝ) →L[ℝ] ℝ :=
  (patch.card : ℝ)⁻¹ • ∑ i ∈ patch, ContinuousLinearMap.proj i

omit [Fintype Site] in
theorem patchAverage_apply (patch : Finset Site) (field : Site → ℝ) :
    patchAverage patch field = (∑ i ∈ patch, field i) / (patch.card : ℝ) := by
  simp [patchAverage, div_eq_inv_mul]

omit [Fintype Site] in
theorem gaussian_patch_mean (patch : Finset Site) (F : Measure (Site → ℝ)) [IsGaussian F]
    (h : ∀ i ∈ patch, MemLp (fun field => field i) 2 F) :
    F.map (patchAverage patch) =
      gaussianReal ((∑ i ∈ patch, ∫ field, field i ∂F) / (patch.card : ℝ))
        ((∑ i ∈ patch, ∑ j ∈ patch, covariance (fun field => field i) (fun field => field j) F) /
          (patch.card : ℝ) ^ 2).toNNReal := by
  have hmean : (∫ field, patchAverage patch field ∂F) =
      (∑ i ∈ patch, ∫ field, field i ∂F) / (patch.card : ℝ) := by
    simp_rw [patchAverage_apply]
    exact Pic2025ScoringRules.patch_mean_expectation patch (fun i field => field i) F
      (fun i hi => (h i hi).integrable (by norm_num))
  have hvariance : variance (patchAverage patch) F =
      (∑ i ∈ patch, ∑ j ∈ patch, covariance (fun field => field i) (fun field => field j) F) /
        (patch.card : ℝ) ^ 2 := by
    simp only [show (patchAverage patch : (Site → ℝ) → ℝ) =
      (fun field => (∑ i ∈ patch, field i) / (patch.card : ℝ)) from
      funext (patchAverage_apply patch), div_eq_inv_mul]
    rw [variance_mul, variance_fun_sum' h]
    simp [inv_pow]
  exact (IsGaussian.map_eq_gaussianReal (patchAverage patch)).trans
    (congrArg₂ gaussianReal hmean (congrArg Real.toNNReal hvariance))

/-- Either rank template in Section 6 preserves the calibrated marginal.
Its ordering determines the reconstructed ranks on strict quantile levels. -/
theorem rank_template_reordering {n : ℕ} (levels : Fin n → ℝ) (q : ℝ → ℝ)
    (rank : Equiv.Perm (Fin n)) (hq : StrictMono (q ∘ levels)) :
    (∀ test : ℝ → ℝ,
      (∑ i, test (EnsembleRankCoupling.reordered levels q rank i)) =
        ∑ i, test (q (levels i))) ∧
    (∀ i j, EnsembleRankCoupling.reordered levels q rank i <
      EnsembleRankCoupling.reordered levels q rank j ↔ rank i < rank j) :=
  ⟨EnsembleRankCoupling.marginal_preserved levels q rank,
    EnsembleRankCoupling.strict_rank_preserved levels q hq rank⟩

end

end GeoLean.Statistics.Pic2025PatchGaussian
