import GeoLean.Numerics.PointOutletEnvelope
import GeoLean.Numerics.RectangularFirstSample
import GeoLean.Validation.SampledForecastCrossing

/-! A rectangular first-sample census on one common gauge clock. Relative
issue-minus-gauge offsets transport the lead times of admitted first samples. -/
namespace GeoLean.Validation.ClockedFirstSample

open Set
open GeoLean.Numerics.RectangularFirstSample
open GeoLean.Numerics.PointOutletEnvelope (translated_clock_covered common_clock_preserves_order)
open SampledForecastCrossing (first_high_exists)

/-- The sign agrees with the relative clock in `ClockedLowHistory`. -/
def leadAt (nominalIssue label issueMinusGauge : ℝ) : ℝ := label - nominalIssue - issueMinusGauge

def leadBand (nominalIssue label : ℝ) (relative : Band ℝ) : Band ℝ :=
  ⟨leadAt nominalIssue label relative.upper, leadAt nominalIssue label relative.lower,
    sub_le_sub_left relative.ordered _⟩

theorem realized_lead (nominalIssue label issueOffset gaugeOffset : ℝ) :
    (label + gaugeOffset) - (nominalIssue + issueOffset) = leadAt nominalIssue label (issueOffset - gaugeOffset) := by
  unfold leadAt
  ring

theorem lead_mem (nominalIssue label : ℝ) (relative : Band ℝ) {issueMinusGauge : ℝ}
    (clock : issueMinusGauge ∈ Icc relative.lower relative.upper) :
    leadAt nominalIssue label issueMinusGauge ∈
      Icc (leadBand nominalIssue label relative).lower (leadBand nominalIssue label relative).upper :=
  ⟨sub_le_sub_left clock.2 _, sub_le_sub_left clock.1 _⟩

/-- A window allows a label at some relative offset precisely when the
closed relative-lead image overlaps the registered allowed window. -/
theorem relative_lead_possible_iff (nominalIssue label : ℝ) (relative allowed : Band ℝ) :
    (∃ offset ∈ Icc relative.lower relative.upper,
        leadAt nominalIssue label offset ∈ Icc allowed.lower allowed.upper) ↔
      (leadBand nominalIssue label relative).lower ≤ allowed.upper ∧
      allowed.lower ≤ (leadBand nominalIssue label relative).upper := by
  constructor
  · rintro ⟨offset, clock, lead⟩
    have bound := lead_mem nominalIssue label relative clock
    exact ⟨bound.1.trans lead.2, lead.1.trans bound.2⟩
  · rintro ⟨left, right⟩
    change leadAt nominalIssue label relative.upper ≤ allowed.upper at left
    change allowed.lower ≤ leadAt nominalIssue label relative.lower at right
    unfold leadAt at left right
    let offset := max relative.lower (label - nominalIssue - allowed.upper)
    have offsetUpper : offset ≤ relative.upper :=
      max_le relative.ordered (by linarith only [left])
    have allowedLower : offset ≤ label - nominalIssue - allowed.lower :=
      max_le (by linarith only [right]) (sub_le_sub_left allowed.ordered _)
    refine ⟨offset, ⟨le_max_left _ _, offsetUpper⟩, ?_⟩
    change allowed.lower ≤ label - nominalIssue - offset ∧ label - nominalIssue - offset ≤ allowed.upper
    exact ⟨by linarith only [allowedLower], by linarith only [le_max_right relative.lower (label - nominalIssue - allowed.upper)]⟩

/-- The known point enclosures must cover the whole branch of translated
support. An uncovered label may remain in the roster with an open cell. -/
theorem translated_point_cells {n : ℕ} (cells : Fin n → Option (Band ℝ)) (label : Fin n → ℝ) (trace : ℝ → ℝ)
    (supportStart supportEnd : Fin n → ℝ) (gauge : Band ℝ) {offset : ℝ}
    (clock : offset ∈ Icc gauge.lower gauge.upper)
    (covered : ∀ i band, cells i = some band →
      supportStart i ≤ label i + gauge.lower ∧ label i + gauge.upper ≤ supportEnd i)
    (enclosed : ∀ i band, cells i = some band → ∀ t ∈ Icc (supportStart i) (supportEnd i),
      band.lower ≤ trace t ∧ trace t ≤ band.upper) :
    ∀ i, Admits (cells i) (trace (label i + offset)) := by
  intro i
  cases value : cells i with
  | none => simp [Admits, value]
  | some band =>
    have endpoints := covered i band value
    have atClock := translated_clock_covered clock endpoints.1 endpoints.2
    simpa only [value, Admits] using enclosed i band value (label i + offset) atClock

/-- Nominal index order is chronological for one common gauge shift, even
if the marginal absolute time bands of adjacent labels overlap. -/
theorem shifted_earlier_iff_index {n : ℕ} {label : Fin n → ℝ} (ordered : StrictMono label)
    (gaugeOffset : ℝ) (i j : Fin n) : label i + gaugeOffset < label j + gaugeOffset ↔ i < j := by
  constructor
  · intro earlier
    by_contra! later
    exact (not_lt_of_ge (add_le_add_right (ordered.monotone later) _)) earlier
  · intro earlier
    exact common_clock_preserves_order (offset := gaugeOffset) (ordered earlier)

structure Branch (n : ℕ) where
  cells : Fin n → Option (Band ℝ)
  threshold : Band ℝ
  relative : Band ℝ

structure Branch.AdmitsRealization {n : ℕ} (branch : Branch n) (values : Fin n → ℝ)
    (threshold issueOffset gaugeOffset : ℝ) : Prop where
  valuesFit : ∀ i, Admits (branch.cells i) (values i)
  thresholdFit : threshold ∈ Icc branch.threshold.lower branch.threshold.upper
  relativeFit : issueOffset - gaugeOffset ∈ Icc branch.relative.lower branch.relative.upper

/-- This criterion describes the rectangular outer image. Clock, values,
and threshold can have further joint constraints in the physical problem. -/
theorem rectangular_timely_first_iff {n : ℕ} (branch : Branch n) (nominalIssue label : ℝ)
    (allowed : Band ℝ) (query : Fin n) :
    ((∃ offset ∈ Icc branch.relative.lower branch.relative.upper,
        leadAt nominalIssue label offset ∈ Icc allowed.lower allowed.upper) ∧
      FirstPossible branch.cells branch.threshold.lower branch.threshold.upper query) ↔
    ((leadBand nominalIssue label branch.relative).lower ≤ allowed.upper ∧
      allowed.lower ≤ (leadBand nominalIssue label branch.relative).upper) ∧
      branch.threshold.lower ≤ latestThreshold branch.threshold.upper (branch.cells query) ∧
      ∀ i < query, KnownLowerLt (branch.cells i) (latestThreshold branch.threshold.upper (branch.cells query)) :=
  and_congr (relative_lead_possible_iff nominalIssue label branch.relative allowed)
    (firstPossible_iff branch.cells branch.threshold.lower branch.threshold.upper query)

theorem Branch.AdmitsRealization.actualFirstPossible {n : ℕ} {branch : Branch n} {values : Fin n → ℝ}
    {threshold issueOffset gaugeOffset : ℝ} (admitted : branch.AdmitsRealization values threshold issueOffset gaugeOffset)
    {first : Fin n} (high : threshold ≤ values first) (earlierLow : ∀ earlier < first, values earlier < threshold) :
    FirstPossible branch.cells branch.threshold.lower branch.threshold.upper first :=
  ⟨threshold, values, admitted.thresholdFit.1, admitted.thresholdFit.2, admitted.valuesFit, earlierLow, high⟩

theorem Branch.AdmitsRealization.noActualHighImpliesPossible {n : ℕ} {branch : Branch n} {values : Fin n → ℝ}
    {threshold issueOffset gaugeOffset : ℝ} (admitted : branch.AdmitsRealization values threshold issueOffset gaugeOffset)
    (low : ∀ i, values i < threshold) :
    NonattainmentPossible branch.cells branch.threshold.lower branch.threshold.upper :=
  ⟨threshold, values, admitted.thresholdFit.1, admitted.thresholdFit.2, admitted.valuesFit, low⟩

/-- A realized first high gives both a first-hit witness in the rectangular
image and exact lead membership using the relative branch. -/
theorem Branch.AdmitsRealization.actualFirstLeadMem {n : ℕ} {branch : Branch n} {values label : Fin n → ℝ}
    {threshold nominalIssue issueOffset gaugeOffset : ℝ}
    (admitted : branch.AdmitsRealization values threshold issueOffset gaugeOffset)
    {first : Fin n} (high : threshold ≤ values first) (earlierLow : ∀ earlier < first, values earlier < threshold) :
    FirstPossible branch.cells branch.threshold.lower branch.threshold.upper first ∧
      (label first + gaugeOffset) - (nominalIssue + issueOffset) ∈
        Icc (leadBand nominalIssue (label first) branch.relative).lower
          (leadBand nominalIssue (label first) branch.relative).upper := by
  exact ⟨admitted.actualFirstPossible high earlierLow,
    by rw [realized_lead]; exact lead_mem nominalIssue (label first) branch.relative admitted.relativeFit⟩

/-- For a covered complete branch roster, rule out no-hit worlds and check
every possible first label. All actual realizations of that branch then
have a chronologically first high within the registered lead window. -/
theorem Branch.AdmitsRealization.guaranteed_first_lead {n : ℕ} {branch : Branch n} {values label : Fin n → ℝ}
    {threshold nominalIssue issueOffset gaugeOffset : ℝ}
    (admitted : branch.AdmitsRealization values threshold issueOffset gaugeOffset)
    (ordered : StrictMono label) (allowed : Band ℝ)
    (excludesNoHit : ¬ NonattainmentPossible branch.cells branch.threshold.lower branch.threshold.upper)
    (timing : ∀ i, FirstPossible branch.cells branch.threshold.lower branch.threshold.upper i →
      allowed.lower ≤ (leadBand nominalIssue (label i) branch.relative).lower ∧
        (leadBand nominalIssue (label i) branch.relative).upper ≤ allowed.upper) :
    ∃ first, threshold ≤ values first ∧
      (∀ earlier, label earlier + gaugeOffset < label first + gaugeOffset → values earlier < threshold) ∧
      (label first + gaugeOffset) - (nominalIssue + issueOffset) ∈ Icc allowed.lower allowed.upper := by
  have highExists : ∃ i, threshold ≤ values i := by
    by_contra! low
    exact excludesNoHit (admitted.noActualHighImpliesPossible low)
  obtain ⟨hit, high⟩ := highExists
  obtain ⟨first, _, high, earlierLow⟩ := first_high_exists values threshold hit high
  have actual := admitted.actualFirstLeadMem (label := label) (nominalIssue := nominalIssue) high earlierLow
  have window := timing first actual.1
  refine ⟨first, high, ?_, ⟨window.1.trans actual.2.1, actual.2.2.trans window.2⟩⟩
  intro earlier chronological
  exact earlierLow earlier ((shifted_earlier_iff_index ordered gaugeOffset earlier first).mp chronological)

#print axioms relative_lead_possible_iff
#print axioms translated_point_cells
#print axioms shifted_earlier_iff_index
#print axioms rectangular_timely_first_iff
#print axioms Branch.AdmitsRealization.actualFirstLeadMem
#print axioms Branch.AdmitsRealization.guaranteed_first_lead

end GeoLean.Validation.ClockedFirstSample
