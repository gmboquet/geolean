import GeoLean.Statistics.LognormalCRPS

/-!
# CRPS of a degenerate lognormal law

At zero log-variance, the exponentiated Gaussian law is a point mass at
`Real.exp m`. Its continuous ranked probability score is therefore the
absolute error of that point forecast.
-/

namespace GeoLean.Statistics.LognormalDegenerateCRPS

open MeasureTheory ProbabilityTheory
open ContinuousRankedProbabilityScore (score distance score_eq_energy)
open scoped NNReal

noncomputable section

theorem score_degenerate (m y : ℝ) :
    score (LognormalLaw.law m 0) y = |Real.exp m - y| := by
  rw [LognormalLaw.law, gaussianReal_zero_var, Measure.map_dirac Real.measurable_exp]
  rw [score_eq_energy _ (integrable_dirac (by simp))]
  simp [EnergyScore.score, EnergyScore.pairExpectation, distance,
    Measure.dirac_prod_dirac]

end

end GeoLean.Statistics.LognormalDegenerateCRPS
