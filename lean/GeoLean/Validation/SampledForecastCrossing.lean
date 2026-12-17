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

/-- One guaranteed high on a finite sampling roster gives a least high sample. -/
theorem first_high_exists {n : ℕ} (value : Fin n → ℝ) (threshold : ℝ)
    (witness : Fin n) (high : threshold ≤ value witness) :
    ∃ first, first ≤ witness ∧ threshold ≤ value first ∧
      ∀ earlier, earlier < first → value earlier < threshold := by
  classical
  let hits : Finset (Fin n) := Finset.univ.filter fun i => threshold ≤ value i
  have witnessMem : witness ∈ hits :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, high⟩
  have nonempty : hits.Nonempty := ⟨witness, witnessMem⟩
  let first := hits.min' nonempty
  have firstMem : first ∈ hits := Finset.min'_mem hits nonempty
  refine ⟨first, Finset.min'_le hits witness witnessMem, (Finset.mem_filter.mp firstMem).2, ?_⟩
  intro earlier before
  apply lt_of_not_ge
  intro earlierHigh
  have earlierMem : earlier ∈ hits :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, earlierHigh⟩
  exact (not_le_of_gt before) (Finset.min'_le hits earlier earlierMem)

/-- A realization covered by a branch has a timely first high when every
covering branch guarantees a high and bounds every possible first high.
Coverage refers to one joint realization of values, threshold and clocks. -/
theorem covered_branch_first_high_timing {Branch : Type*} {n : ℕ}
    (value sample earliest latest : Fin n → ℝ)
    (threshold issue issueEarliest issueLatest minLead maxLead : ℝ)
    (covers : Branch → Prop) (possibleFirst : Branch → Fin n → Prop)
    (covered : ∃ b, covers b)
    (guaranteed : ∀ b, covers b → ∃ i, threshold ≤ value i)
    (census : ∀ b, covers b → ∀ i, threshold ≤ value i →
      (∀ j, j < i → value j < threshold) → possibleFirst b i)
    (issueClock : issueEarliest ≤ issue ∧ issue ≤ issueLatest)
    (sampleClock : ∀ i, earliest i ≤ sample i ∧ sample i ≤ latest i)
    (timing : ∀ b, covers b → ∀ i, possibleFirst b i →
      minLead ≤ earliest i - issueLatest ∧ latest i - issueEarliest ≤ maxLead) :
    ∃ first, threshold ≤ value first ∧ (∀ j, j < first → value j < threshold) ∧
      minLead ≤ sample first - issue ∧ sample first - issue ≤ maxLead := by
  obtain ⟨b, hb⟩ := covered
  obtain ⟨witness, hw⟩ := guaranteed b hb
  obtain ⟨first, _, high, earlierLow⟩ := first_high_exists value threshold witness hw
  have window := timing b hb first (census b hb first high earlierLow)
  have enclosure := sample_lead_bounds issueClock (sampleClock first)
  exact ⟨first, high, earlierLow, window.1.trans enclosure.1, enclosure.2.trans window.2⟩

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
#print axioms first_high_exists
#print axioms covered_branch_first_high_timing
#print axioms rising_inverse_error
#print axioms nonvacuous_forecast

end GeoLean.Validation.SampledForecastCrossing
