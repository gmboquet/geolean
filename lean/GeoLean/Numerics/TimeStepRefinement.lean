import GeoLean.Statistics.SharedReadingAbsoluteLoss

/-! Classification of two successive numerical changes on one support. -/

namespace GeoLean.Numerics.TimeStepRefinement

open GeoLean.Statistics.SharedReadingAbsoluteLoss

/-- An admitted margin classifies the two discrete changes. Both differences
use the same middle value. -/
theorem classify_margin {coarse middle fine lower upper : ℝ}
    (band : lower ≤ |coarse - middle| - |fine - middle| ∧
      |coarse - middle| - |fine - middle| ≤ upper) :
    (0 < lower → |fine - middle| < |coarse - middle|) ∧
      (upper ≤ 0 → |coarse - middle| ≤ |fine - middle|) := by
  exact ⟨fun positive => by linarith only [band.1, positive],
    fun nonpositive => by linarith only [band.2, nonpositive]⟩

/-- Extrema over an admissible middle band can supply the outer margin once
they enclose the pointwise envelopes. This result concerns three values at
the same observation support. -/
theorem interval_margin_classifies (pair : IntervalLossPair)
    {coarse middle fine lower upper : ℝ}
    (unitWeight : pair.weight = 1)
    (coarseInside : pair.oldForecast.Contains coarse)
    (fineInside : pair.newForecast.Contains fine)
    (domain : lower ≤ pair.lowerEnvelope middle ∧ pair.upperEnvelope middle ≤ upper) :
    (0 < lower → |fine - middle| < |coarse - middle|) ∧
      (upper ≤ 0 → |coarse - middle| ≤ |fine - middle|) := by
  have enclosed := pair.encloses middle coarseInside fineInside
  simp only [unitWeight, one_mul] at enclosed
  exact classify_margin ⟨domain.1.trans enclosed.1, enclosed.2.trans domain.2⟩

end GeoLean.Numerics.TimeStepRefinement
