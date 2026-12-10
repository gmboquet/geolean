import GeoLean.Statistics.ProbabilityWeightedCRPS

/-!
# CRPS from truncated first moments

The contribution of an observation splits into a lower first moment
and the CDF at the observation. This is valid in the presence of atoms.
For an atomless law the pair term uses a single probability-weighted
first moment.
-/

namespace GeoLean.Statistics.ScalarCRPSTruncatedMoments

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf score)

noncomputable section

theorem absolute_observation_eq (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Integrable id F) (y : ℝ) :
    (∫ x, |x - y| ∂F) =
      (∫ x, x ∂F) + y * (2 * cdf F y - 1) - 2 * ∫ x in Iic y, x ∂F := by
  have hdiff : Integrable (fun x : ℝ => x - y) F := hF.sub (integrable_const y)
  have hcut := hdiff.indicator (s := Iic y) measurableSet_Iic
  have hsplit (x : ℝ) : |x - y| =
      (x - y) - 2 * (Iic y).indicator (fun x => x - y) x := by
    by_cases hx : x ≤ y
    · simp [hx, abs_of_nonpos (sub_nonpos.2 hx)]
      ring
    · simp [hx, abs_of_nonneg (sub_nonneg.2 (le_of_lt (lt_of_not_ge hx)))]
  simp_rw [hsplit]
  rw [integral_sub hdiff (hcut.const_mul 2), integral_const_mul, integral_indicator measurableSet_Iic,
    integral_sub (show Integrable (fun x : ℝ => x) F from hF) (integrable_const y),
    integral_sub (show IntegrableOn (fun x : ℝ => x) (Iic y) F from hF.integrableOn)
      (integrable_const y).integrableOn, integral_const, setIntegral_const, measureReal_univ_eq_one,
    one_smul, smul_eq_mul, cdf]
  ring

theorem score_eq_lower_moment_and_weighted_cdf (F : Measure ℝ)
    [IsProbabilityMeasure F] [NoAtoms F] (hF : Integrable id F) (y : ℝ) :
    score F y = y * (2 * cdf F y - 1) + 2 * ((∫ x, x ∂F) -
      (∫ x in Iic y, x ∂F) - ∫ x, x * cdf F x ∂F) := by
  rw [ProbabilityWeightedCRPS.score_eq_pwm_of_noAtoms F hF, absolute_observation_eq F hF]
  ring

theorem score_abs_difference_le (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Integrable id F) (x y : ℝ) :
    |score F x - score F y| ≤ |x - y| := by
  open ContinuousRankedProbabilityScore in
  have hconst (t : ℝ) : Integrable (fun z : ℝ => distance (z, t)) F :=
    integrable_distance_observation hF t
  rw [ContinuousRankedProbabilityScore.score_eq_energy F hF,
    ContinuousRankedProbabilityScore.score_eq_energy F hF, EnergyScore.score, EnergyScore.score,
    sub_sub_sub_cancel_right, ← integral_sub (hconst x) (hconst y)]
  apply le_trans (abs_integral_le_integral_abs)
  have hbound : (∫ _ : ℝ, |x - y| ∂F) = |x - y| := by simp
  rw [← hbound]
  apply integral_mono ((hconst x).sub (hconst y)).abs (integrable_const _)
  intro z
  change abs (|z - x| - |z - y|) ≤ |x - y|
  calc
    _ ≤ |(z - x) - (z - y)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |x - y| := by rw [show z - x - (z - y) = -(x - y) by ring, abs_neg]

end

end GeoLean.Statistics.ScalarCRPSTruncatedMoments
