import GeoLean.Statistics.VariogramScore

/-!
# Variogram score and variance error from moment intervals

Enclosures for forecast feature means give a pointwise score error.
The first two powered moments likewise enclose the feature variance.
-/

namespace GeoLean.Statistics.VariogramMomentError

open MeasureTheory VariogramScore
open scoped BigOperators

noncomputable section

theorem weighted_sum_error {ι : Type*} [Fintype ι] (weight approximation exactValue error : ι → ℝ)
    (h : ∀ i, |approximation i - exactValue i| ≤ error i) :
    |(∑ i, weight i * approximation i) - (∑ i, weight i * exactValue i)| ≤
      ∑ i, |weight i| * error i := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem score_error_of_moment_bounds {Site : Type*} [Fintype Site] (p : ℝ)
    (weight : Site × Site → ℝ) (F : Measure (Site → ℝ)) (y : Site → ℝ)
    (approximation error : Site × Site → ℝ)
    (h : ∀ ij, |approximation ij - ∫ z, differencePower p ij z ∂F| ≤ error ij) :
    |(∑ ij, weight ij * (differencePower p ij y - approximation ij)^2) -
        score p weight F y| ≤
      ∑ ij, |weight ij| *
        (2 * |differencePower p ij y - ∫ z, differencePower p ij z ∂F| * error ij + (error ij)^2) := by
  unfold score SquaredFeatureScore.score ProperScoreComposition.aggregate SquaredFeatureScore.squared
  exact weighted_sum_error weight _ _ _ fun ij =>
    SquaredFeatureScore.squared_mean_perturbation _ _ _ _ (h ij)

theorem variance_error_of_moment_bounds (mean second approxMean approxSecond error₁ error₂ : ℝ)
    (h₁ : |approxMean - mean| ≤ error₁) (h₂ : |approxSecond - second| ≤ error₂) :
    |(approxSecond - approxMean^2) - (second - mean^2)| ≤
      error₂ + (2 * |mean| * error₁ + error₁^2) := by
  have hs := SquaredFeatureScore.squared_mean_perturbation 0 mean approxMean error₁ h₁
  simp only [zero_sub, neg_sq, abs_neg] at hs
  rw [show approxSecond - approxMean^2 - (second - mean^2) =
    (approxSecond - second) - (approxMean^2 - mean^2) by ring]
  exact (abs_sub _ _).trans (add_le_add h₂ hs)

theorem expected_pair_error_of_moment_bounds (observedMean observedVariance mean second
    approxMean approxSecond count error₁ error₂ : ℝ) (hcount : 0 ≤ count)
    (h₁ : |approxMean - mean| ≤ error₁) (h₂ : |approxSecond - second| ≤ error₂) :
    |(observedVariance + (observedMean - approxMean)^2 + (approxSecond - approxMean^2) / count) -
        (observedVariance + (observedMean - mean)^2 + (second - mean^2) / count)| ≤
      2 * |observedMean - mean| * error₁ + error₁^2 +
        (error₂ + (2 * |mean| * error₁ + error₁^2)) / count := by
  have hbias := SquaredFeatureScore.squared_mean_perturbation observedMean mean approxMean error₁ h₁
  have hvariance := variance_error_of_moment_bounds mean second approxMean approxSecond error₁ error₂ h₁ h₂
  rw [show
      observedVariance + (observedMean - approxMean)^2 + (approxSecond - approxMean^2) / count -
        (observedVariance + (observedMean - mean)^2 + (second - mean^2) / count) =
      ((observedMean - approxMean)^2 - (observedMean - mean)^2) +
        ((approxSecond - approxMean^2) - (second - mean^2)) / count by ring]
  refine (abs_add_le _ _).trans (add_le_add hbias ?_)
  rw [abs_div, abs_of_nonneg hcount]
  exact div_le_div_of_nonneg_right hvariance hcount

end

end GeoLean.Statistics.VariogramMomentError
