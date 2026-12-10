import GeoLean.Statistics.GumbelExponentialIntegral
import GeoLean.Statistics.ScalarCRPSTruncatedMoments

/-!
# CRPS of a zero-shape generalized extreme value law

In decreasing exponential coordinates, the zero-shape GEV coordinate is
`μ - σ log t`.  Its ordinary, lower, and CDF-weighted first moments therefore
reduce to logarithmic exponential moments.  The resulting score is the Gumbel
case of the closed CRPS formula.
-/

namespace GeoLean.Statistics.GumbelCRPS

open MeasureTheory Set Filter
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf score)
open GeneralizedExtremeValueLaw (coordinate law rank)
open GumbelExponentialIntegral (expIntegral)

noncomputable section

private theorem exp_probability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private theorem exp_noAtoms : NoAtoms (expMeasure 1) := GammaLaw.law_noAtoms 1 1

private theorem exp_real_Ioi {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Ioi t) = Real.exp (-t) := by
  letI := exp_probability
  letI := exp_noAtoms
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one,
    ← ProbabilityTheory.cdf_eq_real, cdf_expMeasure_eq zero_lt_one, if_pos ht]
  ring

private theorem exp_real_Ici {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Ici t) = Real.exp (-t) := by
  letI := exp_noAtoms
  have h := exp_real_Ioi ht
  rw [Measure.real, measure_congr (Ioi_ae_eq_Ici (μ := expMeasure 1))] at h
  exact h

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

/-- A zero-shape GEV law has a finite first moment for every location and scale. -/
theorem integrable_id_zero (μ σ : ℝ) : Integrable id (law μ σ 0) := by
  letI := exp_probability
  apply (integrable_map_measure continuous_id.aestronglyMeasurable
    (GeneralizedExtremeValueLaw.coordinate_measurable μ σ 0).aemeasurable).mpr
  apply Integrable.congr ((integrable_const μ).add
    (GumbelExponentialIntegral.integrable_log_expMeasure.const_mul (-σ)))
  filter_upwards with t
  simp [coordinate]

/-- The mean of the zero-shape GEV law is `μ + σ C`. -/
theorem first_moment_zero (μ σ : ℝ) :
    (∫ x : ℝ, x ∂law μ σ 0) = μ + σ * Real.eulerMascheroniConstant := by
  letI := exp_probability
  rw [law, integral_map (f := fun x : ℝ => x)
    (GeneralizedExtremeValueLaw.coordinate_measurable μ σ 0).aemeasurable
    continuous_id.aestronglyMeasurable]
  simp only [coordinate, ite_true, id_eq]
  rw [integral_add (integrable_const _)
    (GumbelExponentialIntegral.integrable_log_expMeasure.const_mul _),
    integral_const, measureReal_univ_eq_one, one_smul, integral_const_mul,
    GumbelExponentialIntegral.integral_log_expMeasure]
  ring

/-- The lower first moment at an exponential quantile coordinate. -/
theorem lower_first_moment_at_coordinate_zero (μ σ : ℝ) (hσ : 0 < σ)
    {t : ℝ} (ht : 0 < t) :
    (∫ x in Iic (coordinate μ σ 0 t), x ∂law μ σ 0) =
      coordinate μ σ 0 t * Real.exp (-t) + σ * expIntegral (-t) := by
  letI := exp_probability
  rw [← integral_indicator measurableSet_Iic, law,
    integral_map (f := (Iic (coordinate μ σ 0 t)).indicator (fun x : ℝ => x))
      (GeneralizedExtremeValueLaw.coordinate_measurable μ σ 0).aemeasurable
      (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable]
  have he : (fun x => (Iic (coordinate μ σ 0 t)).indicator (fun x : ℝ => x)
      (coordinate μ σ 0 x)) =ᵐ[expMeasure 1]
      (Ici t).indicator (fun x => coordinate μ σ 0 x) := by
    filter_upwards [GeneralizedExtremeValueLaw.exp_pos_ae] with x hx
    have hcmp := (GeneralizedExtremeValueLaw.coordinate_strictAntiOn μ σ 0 hσ).le_iff_ge hx ht
    simp only [indicator, mem_Iic, mem_Ici, hcmp]
  rw [integral_congr_ae he, integral_indicator measurableSet_Ici]
  simp only [coordinate, ite_true]
  rw [integral_add (integrable_const _)
    ((GumbelExponentialIntegral.integrable_log_expMeasure.const_mul _).integrableOn),
    integral_const, measureReal_restrict_apply_univ, exp_real_Ici ht.le,
    smul_eq_mul, integral_const_mul, GumbelExponentialIntegral.upper_log_expMeasure t ht]
  ring

/-- The CDF-weighted first moment of the zero-shape GEV law. -/
theorem cdf_weighted_first_moment_zero (μ σ : ℝ) (hσ : 0 < σ) :
    (∫ x, x * cdf (law μ σ 0) x ∂law μ σ 0) =
      μ / 2 + σ * (Real.eulerMascheroniConstant + Real.log 2) / 2 := by
  letI := exp_probability
  change (∫ x, x * cdf (law μ σ 0) x ∂(expMeasure 1).map (coordinate μ σ 0)) = _
  rw [integral_map (f := fun x : ℝ => x * cdf (law μ σ 0) x)
    (GeneralizedExtremeValueLaw.coordinate_measurable μ σ 0).aemeasurable
    (measurable_id.mul (cdf_measurable (law μ σ 0))).aestronglyMeasurable]
  have he : (fun t => coordinate μ σ 0 t * cdf (law μ σ 0) (coordinate μ σ 0 t)) =ᵐ[expMeasure 1]
      (fun t => μ * Real.exp (-t) + (-σ) * (Real.log t * Real.exp (-t))) := by
    filter_upwards [GeneralizedExtremeValueLaw.exp_pos_ae] with t ht
    rw [GeneralizedExtremeValueLaw.cdf_at_coordinate μ σ 0 hσ ht]
    simp only [coordinate, ite_true]
    ring
  rw [integral_congr_ae he,
    integral_add (integrable_exp_neg.const_mul _)
      (GumbelExponentialIntegral.integrable_log_mul_exp_expMeasure.const_mul _),
    integral_const_mul, integral_const_mul, integral_exp_neg,
    GumbelExponentialIntegral.integral_log_mul_exp_expMeasure]
  ring

/-- The left-CDF-weighted first moment agrees with the CDF-weighted moment. -/
theorem left_cdf_weighted_first_moment_zero (μ σ : ℝ) (hσ : 0 < σ) :
    (∫ x, x * ProbabilityWeightedCRPS.leftCdf (law μ σ 0) x ∂law μ σ 0) =
      μ / 2 + σ * (Real.eulerMascheroniConstant + Real.log 2) / 2 := by
  rw [← cdf_weighted_first_moment_zero μ σ hσ]
  change (∫ x, x * ProbabilityWeightedCRPS.leftCdf (law μ σ 0) x
      ∂(expMeasure 1).map (coordinate μ σ 0)) =
    ∫ x, x * cdf (law μ σ 0) x ∂(expMeasure 1).map (coordinate μ σ 0)
  rw [integral_map (f := fun x : ℝ => x * ProbabilityWeightedCRPS.leftCdf (law μ σ 0) x)
      (GeneralizedExtremeValueLaw.coordinate_measurable μ σ 0).aemeasurable
      (measurable_id.mul (leftCdf_measurable (law μ σ 0))).aestronglyMeasurable,
    integral_map (f := fun x : ℝ => x * cdf (law μ σ 0) x)
      (GeneralizedExtremeValueLaw.coordinate_measurable μ σ 0).aemeasurable
      (measurable_id.mul (cdf_measurable (law μ σ 0))).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [GeneralizedExtremeValueLaw.exp_pos_ae] with t ht
  rw [GeneralizedExtremeValueLaw.cdf_at_coordinate μ σ 0 hσ ht,
    GeneralizedExtremeValueLaw.leftCdf_at_coordinate μ σ 0 hσ ht]

/-- Closed Gumbel CRPS at the quantile coordinate with probability `exp (-t)`. -/
theorem score_at_coordinate_zero (μ σ : ℝ) (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    score (law μ σ 0) (coordinate μ σ 0 t) =
      σ * (Real.log t + Real.eulerMascheroniConstant - Real.log 2) -
        2 * σ * expIntegral (-t) := by
  have hF := integrable_id_zero μ σ
  rw [ProbabilityWeightedCRPS.score_eq_probability_weighted (law μ σ 0) hF,
    ScalarCRPSTruncatedMoments.absolute_observation_eq (law μ σ 0) hF,
    GeneralizedExtremeValueLaw.cdf_at_coordinate μ σ 0 hσ ht,
    first_moment_zero, lower_first_moment_at_coordinate_zero μ σ hσ ht,
    cdf_weighted_first_moment_zero μ σ hσ,
    left_cdf_weighted_first_moment_zero μ σ hσ]
  simp only [coordinate, ite_true]
  ring

end

end GeoLean.Statistics.GumbelCRPS
