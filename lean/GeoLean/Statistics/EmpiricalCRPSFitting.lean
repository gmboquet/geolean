import GeoLean.Statistics.ContinuousRankedProbabilityScore

/-!
# Integrated quadratic distance as an empirical CRPS objective

The average CRPS against finitely many observations is integrated
squared CDF distance plus the observations' empirical self-score.
The self-score is independent of the candidate forecast.
-/

namespace GeoLean.Statistics.EmpiricalCRPSFitting

open MeasureTheory
open ContinuousRankedProbabilityScore (cdf score)

noncomputable section

def meanScore {Sample : Type*} [Fintype Sample] (F : Measure ℝ) (y : Sample → ℝ) : ℝ :=
  (∑ i, score F (y i)) / Fintype.card Sample

theorem mean_score_sub_empirical_self {Sample : Type*} [Fintype Sample] [Nonempty Sample]
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF : Integrable id F) (y : Sample → ℝ) :
    let G := SquaredFeatureScore.ensemble y
    meanScore F y - meanScore G y = ∫ t, (cdf F t - cdf G t) ^ 2 := by
  dsimp only
  letI := ContinuousRankedProbabilityScore.ensemble_probability y
  simpa only [meanScore, SquaredFeatureScore.integral_ensemble] using
    ContinuousRankedProbabilityScore.expected_score_gap F (SquaredFeatureScore.ensemble y)
      hF (ContinuousRankedProbabilityScore.ensemble_integrable_id y)

end

end GeoLean.Statistics.EmpiricalCRPSFitting
