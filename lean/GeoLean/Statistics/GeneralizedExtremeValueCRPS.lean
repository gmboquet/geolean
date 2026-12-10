import GeoLean.Statistics.GeneralizedExtremeValueLaw
import GeoLean.Statistics.ScalarCRPSTruncatedMoments

/-!
# CRPS of a generalized extreme value law with nonzero shape

In decreasing exponential coordinates, the CDF-weighted first moment is
another Gamma integral.  Together with the ordinary and truncated first
moments, this gives the closed CRPS formula in the regime `ξ < 1`.
-/

namespace GeoLean.Statistics.GeneralizedExtremeValueCRPS

open MeasureTheory Set Filter
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf score)
open GeneralizedExtremeValueLaw (coordinate law lowerIncompleteGamma)

noncomputable section

private theorem exp_probability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private theorem integrable_exp_neg :
    Integrable (fun x : ℝ => Real.exp (-x)) (expMeasure 1) := by
  simpa using GeneralizedExtremeValueLaw.integrable_rpow_exp_two 1 zero_lt_one

private theorem integral_exp_neg :
    (∫ x : ℝ, Real.exp (-x) ∂expMeasure 1) = 1 / 2 := by
  simpa using GeneralizedExtremeValueLaw.integral_rpow_exp_two 1 zero_lt_one

private theorem cdf_measurable (F : Measure ℝ) [IsProbabilityMeasure F] :
    Measurable (cdf F) := by
  have h : cdf F = (ProbabilityTheory.cdf F : ℝ → ℝ) :=
    funext fun x => (ProbabilityTheory.cdf_eq_real F x).symm
  rw [h]
  exact (ProbabilityTheory.monotone_cdf F).measurable

private theorem leftCdf_measurable (F : Measure ℝ) [IsProbabilityMeasure F] :
    Measurable (ProbabilityWeightedCRPS.leftCdf F) := by
  apply Monotone.measurable
  intro x y hxy
  exact measureReal_mono (fun _ hz => lt_of_lt_of_le hz hxy)

theorem cdf_weighted_first_moment_nonzero (μ σ ξ : ℝ) (hσ : 0 < σ)
    (hξ : ξ ≠ 0) (hξ1 : ξ < 1) :
    (∫ x, x * cdf (law μ σ ξ) x ∂law μ σ ξ) =
      (μ - σ / ξ) / 2 + (σ / ξ) * Real.Gamma (1 - ξ) / (2 : ℝ) ^ (1 - ξ) := by
  letI := exp_probability
  have ha : 0 < 1 - ξ := sub_pos.mpr hξ1
  change (∫ x, x * cdf (law μ σ ξ) x ∂(expMeasure 1).map (coordinate μ σ ξ)) = _
  rw [integral_map (f := fun x : ℝ => x * cdf (law μ σ ξ) x)
    (GeneralizedExtremeValueLaw.coordinate_measurable μ σ ξ).aemeasurable
    (measurable_id.mul (cdf_measurable (law μ σ ξ))).aestronglyMeasurable]
  have he : (fun t => coordinate μ σ ξ t * cdf (law μ σ ξ) (coordinate μ σ ξ t)) =ᵐ[expMeasure 1]
      (fun t => (μ - σ / ξ) * Real.exp (-t) +
        (σ / ξ) * (t ^ ((1 - ξ) - 1) * Real.exp (-t))) := by
    filter_upwards [GeneralizedExtremeValueLaw.exp_pos_ae] with t ht
    rw [GeneralizedExtremeValueLaw.cdf_at_coordinate μ σ ξ hσ ht]
    have hb : Real.exp (-ξ * Real.log t) = t ^ ((1 - ξ) - 1) := by
      rw [Real.rpow_def_of_pos ht]
      congr 1
      ring
    simp only [coordinate, if_neg hξ, hb]
    ring
  rw [integral_congr_ae he,
    integral_add (integrable_exp_neg.const_mul _)
      ((GeneralizedExtremeValueLaw.integrable_rpow_exp_two (1 - ξ) ha).const_mul _),
    integral_const_mul, integral_const_mul, integral_exp_neg,
    GeneralizedExtremeValueLaw.integral_rpow_exp_two (1 - ξ) ha]
  ring

theorem left_cdf_weighted_first_moment_nonzero (μ σ ξ : ℝ) (hσ : 0 < σ)
    (hξ : ξ ≠ 0) (hξ1 : ξ < 1) :
    (∫ x, x * ProbabilityWeightedCRPS.leftCdf (law μ σ ξ) x ∂law μ σ ξ) =
      (μ - σ / ξ) / 2 + (σ / ξ) * Real.Gamma (1 - ξ) / (2 : ℝ) ^ (1 - ξ) := by
  rw [← cdf_weighted_first_moment_nonzero μ σ ξ hσ hξ hξ1]
  change (∫ x, x * ProbabilityWeightedCRPS.leftCdf (law μ σ ξ) x
      ∂(expMeasure 1).map (coordinate μ σ ξ)) =
    ∫ x, x * cdf (law μ σ ξ) x ∂(expMeasure 1).map (coordinate μ σ ξ)
  rw [integral_map (f := fun x : ℝ => x * ProbabilityWeightedCRPS.leftCdf (law μ σ ξ) x)
      (GeneralizedExtremeValueLaw.coordinate_measurable μ σ ξ).aemeasurable
      (measurable_id.mul (leftCdf_measurable (law μ σ ξ))).aestronglyMeasurable,
    integral_map (f := fun x : ℝ => x * cdf (law μ σ ξ) x)
      (GeneralizedExtremeValueLaw.coordinate_measurable μ σ ξ).aemeasurable
      (measurable_id.mul (cdf_measurable (law μ σ ξ))).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [GeneralizedExtremeValueLaw.exp_pos_ae] with t ht
  rw [GeneralizedExtremeValueLaw.cdf_at_coordinate μ σ ξ hσ ht,
    GeneralizedExtremeValueLaw.leftCdf_at_coordinate μ σ ξ hσ ht]

theorem score_at_coordinate_nonzero (μ σ ξ : ℝ) (hσ : 0 < σ)
    (hξ : ξ ≠ 0) (hξ1 : ξ < 1) {t : ℝ} (ht : 0 < t) :
    score (law μ σ ξ) (coordinate μ σ ξ t) =
      (σ / ξ) * t ^ (-ξ) * (2 * Real.exp (-t) - 1) - (σ / ξ) *
        ((2 : ℝ) ^ ξ * Real.Gamma (1 - ξ) - 2 * lowerIncompleteGamma (1 - ξ) t) := by
  have hF := GeneralizedExtremeValueLaw.integrable_id_nonzero μ σ ξ hξ hξ1
  rw [ProbabilityWeightedCRPS.score_eq_probability_weighted (law μ σ ξ) hF,
    ScalarCRPSTruncatedMoments.absolute_observation_eq (law μ σ ξ) hF,
    GeneralizedExtremeValueLaw.cdf_at_coordinate μ σ ξ hσ ht,
    GeneralizedExtremeValueLaw.first_moment_nonzero μ σ ξ hξ hξ1,
    GeneralizedExtremeValueLaw.lower_first_moment_at_coordinate_nonzero μ σ ξ hσ hξ hξ1 ht,
    cdf_weighted_first_moment_nonzero μ σ ξ hσ hξ hξ1,
    left_cdf_weighted_first_moment_nonzero μ σ ξ hσ hξ hξ1]
  have hb : Real.exp (-ξ * Real.log t) = t ^ (-ξ) := by
    rw [Real.rpow_def_of_pos ht]
    congr 1
    ring
  have hc : coordinate μ σ ξ t = (μ - σ / ξ) + (σ / ξ) * t ^ (-ξ) := by
    simp only [coordinate, if_neg hξ, hb]
    ring
  have hp : (2 : ℝ) ^ ξ = 2 / (2 : ℝ) ^ (1 - ξ) := by
    calc
      (2 : ℝ) ^ ξ = 2 ^ (1 - (1 - ξ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_sub two_pos, Real.rpow_one]
  rw [hc, hp]
  ring

end

end GeoLean.Statistics.GeneralizedExtremeValueCRPS
