import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

/-! # Ranking with a common evidence and a flat prior -/

namespace GeoLean.Statistics.PosteriorRanking

variable {Model : Type*}

/-- Bayes' relation at fixed data, with the evidence supplied by the caller.
This pointwise relation also applies to densities on continuous parameter spaces. -/
def IsBayesUpdate (prior likelihood posterior : Model → ℝ) (evidence : ℝ) : Prop :=
  ∀ model, posterior model = likelihood model * prior model / evidence

theorem posterior_le_iff_weighted_le {prior likelihood posterior : Model → ℝ}
    {evidence : ℝ} (he : 0 < evidence) (update : IsBayesUpdate prior likelihood posterior evidence)
    (first second : Model) :
    posterior first ≤ posterior second ↔
      likelihood first * prior first ≤ likelihood second * prior second := by
  rw [update first, update second, div_le_div_iff_of_pos_right he]

theorem posterior_le_iff_of_flat_prior {prior likelihood posterior : Model → ℝ}
    {evidence height : ℝ} (he : 0 < evidence) (hh : 0 < height)
    (flat : ∀ model, prior model = height) (update : IsBayesUpdate prior likelihood posterior evidence)
    (first second : Model) :
    posterior first ≤ posterior second ↔ likelihood first ≤ likelihood second := by
  rw [posterior_le_iff_weighted_le he update, flat first, flat second, mul_le_mul_iff_left₀ hh]

end GeoLean.Statistics.PosteriorRanking
