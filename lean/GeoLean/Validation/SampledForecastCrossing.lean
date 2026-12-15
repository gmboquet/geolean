import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue

/-! Conditional sampled-forecast, lead and rising-crossing implications.
The pointwise brackets and clock bounds must come from admitted originals.
The sampled results do not identify the physical crossing between samples. -/

namespace GeoLean.Validation.SampledForecastCrossing

theorem definitely_low {discharge upper threshold thresholdLower : ℝ}
    (hq : discharge ≤ upper) (ht : thresholdLower ≤ threshold)
    (below : upper < thresholdLower) : discharge < threshold :=
  hq.trans_lt (below.trans_le ht)

theorem definitely_high {discharge lower threshold thresholdUpper : ℝ}
    (hq : lower ≤ discharge) (ht : threshold ≤ thresholdUpper)
    (above : thresholdUpper ≤ lower) : threshold ≤ discharge :=
  ht.trans (above.trans hq)

theorem first_high_outer {n : ℕ} (value lower upper : Fin n → ℝ)
    (present : Fin n → Prop) (threshold thresholdLower thresholdUpper : ℝ)
    (lowerBound : ∀ i, present i → lower i ≤ value i)
    (upperBound : ∀ i, present i → value i ≤ upper i)
    (thresholdLowerBound : thresholdLower ≤ threshold)
    (thresholdUpperBound : threshold ≤ thresholdUpper)
    (first : Fin n) (high : threshold ≤ value first)
    (prefixLow : ∀ i, i < first → value i < threshold) :
    (present first → thresholdLower ≤ upper first) ∧
      (∀ i, i < first → present i → lower i < thresholdUpper) := by
  refine ⟨fun hs => thresholdLowerBound.trans (high.trans (upperBound first hs)), ?_⟩
  intro j hj hs
  exact (lowerBound j hs).trans_lt ((prefixLow j hj).trans_le thresholdUpperBound)

theorem sample_lead_bounds {issue s issueEarliest issueLatest sampleEarliest sampleLatest : ℝ}
    (hi : issueEarliest ≤ issue ∧ issue ≤ issueLatest)
    (hs : sampleEarliest ≤ s ∧ s ≤ sampleLatest) :
    sampleEarliest - issueLatest ≤ s - issue ∧ s - issue ≤ sampleLatest - issueEarliest := by
  constructor <;> linarith [hi.1, hi.2, hs.1, hs.2]

theorem timely_sample {issue s issueEarliest issueLatest sampleEarliest sampleLatest : ℝ}
    (hi : issueEarliest ≤ issue ∧ issue ≤ issueLatest)
    (hs : sampleEarliest ≤ s ∧ s ≤ sampleLatest)
    (minLead : 3600 ≤ sampleEarliest - issueLatest)
    (maxLead : sampleLatest - issueEarliest ≤ 21600) :
    3600 ≤ s - issue ∧ s - issue ≤ 21600 := by
  have enclosure := sample_lead_bounds hi hs
  exact ⟨minLead.trans enclosure.1, enclosure.2.trans maxLead⟩

theorem rising_inverse_error {x y valueAtX valueAtY amplitude slope : ℝ}
    (mpos : 0 < slope) (hxy : x ≤ y)
    (growth : slope * (y - x) ≤ valueAtY - valueAtX)
    (amplitudeBound : valueAtY - valueAtX ≤ amplitude) :
    |y - x| ≤ amplitude / slope := by
  rw [abs_of_nonneg (sub_nonneg.mpr hxy), le_div_iff₀ mpos, mul_comm]
  exact growth.trans amplitudeBound

/-- A bounded forecast must have at least one admissible input and at least
one modeled solution for every admissible input. Applicability is separate. -/
theorem nonvacuous_forecast {Input State Observation : Type}
    (allowed : Input → Prop) (solution : Input → State → Prop)
    (observe : State → Observation) (band : Observation → Prop)
    (inputExists : ∃ u, allowed u)
    (solutionsExist : ∀ u, allowed u → ∃ x, solution u x)
    (conditional : ∀ u x, allowed u → solution u x → band (observe x)) :
    (∃ u x, allowed u ∧ solution u x ∧ band (observe x)) ∧
      ∀ u x, allowed u → solution u x → band (observe x) := by
  obtain ⟨u, hu⟩ := inputExists
  obtain ⟨x, hx⟩ := solutionsExist u hu
  exact ⟨⟨u, x, hu, hx, conditional u x hu hx⟩, conditional⟩

#print axioms first_high_outer
#print axioms timely_sample
#print axioms rising_inverse_error
#print axioms nonvacuous_forecast

end GeoLean.Validation.SampledForecastCrossing
