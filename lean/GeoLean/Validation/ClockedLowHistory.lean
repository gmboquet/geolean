import GeoLean.Validation.SampledForecastCrossing

/-! Conditional qualification of a complete sampled low history.

A sampled history belongs to one actual clock assignment. Its nominal labels
are selected by the relative issue-minus-gauge clock, while the availability
of an observation depends on absolute time. Closed roster boundaries retain
a sample at the oldest supported instant or exactly at issue. Evidence for
its amplitude and evidence for its as-of availability are separate premises.
-/

namespace GeoLean.Validation.ClockedLowHistory

open SampledForecastCrossing

/-- Nominal issue and sample labels become absolute times after applying
their respective offsets. Both history endpoints belong to the roster. -/
def InHistory (nominalIssue historyLength label issueOffset gaugeOffset : ℝ) : Prop :=
  nominalIssue + issueOffset - historyLength ≤ label + gaugeOffset ∧
    label + gaugeOffset ≤ nominalIssue + issueOffset

theorem history_iff_relative_clock {nominalIssue historyLength label issueOffset gaugeOffset : ℝ} :
    InHistory nominalIssue historyLength label issueOffset gaugeOffset ↔
      issueOffset - gaugeOffset ∈ Set.Icc (label - nominalIssue) (label - nominalIssue + historyLength) := by
  constructor
  · rintro ⟨oldest, latest⟩
    exact ⟨by linarith only [latest], by linarith only [oldest]⟩
  · rintro ⟨low, high⟩
    exact ⟨by linarith only [high], by linarith only [low]⟩

/-- Exact relative-clock range for independently bounded clocks. A coupled
clock constraint can instead supply a reviewed, possibly narrower range. -/
theorem independent_relative_clock_band
    {issueLower issueUpper gaugeLower gaugeUpper relative : ℝ}
    (issueOrdered : issueLower ≤ issueUpper) (gaugeOrdered : gaugeLower ≤ gaugeUpper) :
    relative ∈ Set.Icc (issueLower - gaugeUpper) (issueUpper - gaugeLower) ↔
      ∃ issueOffset ∈ Set.Icc issueLower issueUpper,
        ∃ gaugeOffset ∈ Set.Icc gaugeLower gaugeUpper, relative = issueOffset - gaugeOffset := by
  constructor
  · rintro ⟨relativeLow, relativeHigh⟩
    let issue := max issueLower (relative + gaugeLower)
    have issueLow : issueLower ≤ issue := le_max_left _ _
    have issueHigh : issue ≤ issueUpper := by
      exact max_le issueOrdered (by linarith only [relativeHigh])
    have gaugeLow : gaugeLower ≤ issue - relative := by
      have lower : relative + gaugeLower ≤ issue := le_max_right _ _
      linarith only [lower]
    have gaugeHigh : issue - relative ≤ gaugeUpper := by
      have upper : issue ≤ relative + gaugeUpper :=
        max_le (by linarith only [relativeLow]) (add_le_add_left gaugeOrdered relative)
      linarith only [upper]
    exact ⟨issue, ⟨issueLow, issueHigh⟩, issue - relative, ⟨gaugeLow, gaugeHigh⟩, by ring⟩
  · rintro ⟨issue, ⟨issueLow, issueHigh⟩, gauge, ⟨gaugeLow, gaugeHigh⟩, rfl⟩
    exact ⟨sub_le_sub issueLow gaugeHigh, sub_le_sub issueHigh gaugeLow⟩

/-- A branch requires every lattice label in this closed interval. For a
single label, feasibility is the intersection of the two clock intervals. -/
theorem possible_history_label_iff
    {nominalIssue historyLength label branchLower branchUpper : ℝ}
    (nonnegativeHistory : 0 ≤ historyLength) (orderedBranch : branchLower ≤ branchUpper) :
    (∃ relative ∈ Set.Icc branchLower branchUpper,
        relative ∈ Set.Icc (label - nominalIssue) (label - nominalIssue + historyLength)) ↔
      label ∈ Set.Icc (nominalIssue - historyLength + branchLower) (nominalIssue + branchUpper) := by
  constructor
  · rintro ⟨relative, ⟨cellLow, cellHigh⟩, ⟨labelLow, labelHigh⟩⟩
    exact ⟨by linarith only [cellLow, labelHigh], by linarith only [cellHigh, labelLow]⟩
  · rintro ⟨oldest, latest⟩
    refine ⟨max branchLower (label - nominalIssue), ⟨le_max_left _ _, ?_⟩, ⟨le_max_right _ _, ?_⟩⟩
    · exact max_le orderedBranch (by linarith only [latest])
    · exact max_le (by linarith only [oldest]) (le_add_of_nonneg_right nonnegativeHistory)

/-- Restrict a relative-clock branch to the offsets for which this label
is in the history. Empty intersections can omit the label on that branch. -/
theorem branch_history_clip_iff {nominalIssue historyLength label relative branchLower branchUpper : ℝ} :
    relative ∈ Set.Icc (max branchLower (label - nominalIssue))
      (min branchUpper (label - nominalIssue + historyLength)) ↔
      relative ∈ Set.Icc branchLower branchUpper ∧
      relative ∈ Set.Icc (label - nominalIssue) (label - nominalIssue + historyLength) := by
  constructor
  · rintro ⟨low, high⟩
    exact ⟨⟨(le_max_left _ _).trans low, high.trans (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans low, high.trans (min_le_right _ _)⟩⟩
  · rintro ⟨⟨firstLow, firstHigh⟩, ⟨secondLow, secondHigh⟩⟩
    exact ⟨max_le firstLow secondLow, le_min firstHigh secondHigh⟩

/-- Recover an absolute gauge clock band inside a relative clock branch,
using the independently bounded issue and gauge clocks. The relative band
may already have been clipped to this label's possible history support. -/
theorem absolute_gauge_band_for_relative_branch
    {issueLower issueUpper gaugeLower gaugeUpper relativeLower relativeUpper gauge : ℝ}
    (issueOrdered : issueLower ≤ issueUpper) (relativeOrdered : relativeLower ≤ relativeUpper) :
    gauge ∈ Set.Icc (max gaugeLower (issueLower - relativeUpper))
      (min gaugeUpper (issueUpper - relativeLower)) ↔
      gauge ∈ Set.Icc gaugeLower gaugeUpper ∧
      ∃ issue ∈ Set.Icc issueLower issueUpper, issue - gauge ∈ Set.Icc relativeLower relativeUpper := by
  constructor
  · rintro ⟨low, high⟩
    refine ⟨⟨(le_max_left _ _).trans low, high.trans (min_le_left _ _)⟩, ?_⟩
    let issue := max issueLower (gauge + relativeLower)
    have boundLow : issueLower - relativeUpper ≤ gauge := (le_max_right _ _).trans low
    have boundHigh : gauge ≤ issueUpper - relativeLower := high.trans (min_le_right _ _)
    have issueHigh : issue ≤ issueUpper :=
      max_le issueOrdered (by linarith only [boundHigh])
    have deltaLow : gauge + relativeLower ≤ issue := le_max_right _ _
    have deltaHigh : issue ≤ gauge + relativeUpper :=
      max_le (by linarith only [boundLow]) (add_le_add_left relativeOrdered gauge)
    exact ⟨issue, ⟨le_max_left _ _, issueHigh⟩,
      ⟨by linarith only [deltaLow], by linarith only [deltaHigh]⟩⟩
  · rintro ⟨⟨gaugeLo, gaugeHi⟩, issue, ⟨issueLo, issueHi⟩, ⟨deltaLo, deltaHi⟩⟩
    exact ⟨max_le gaugeLo (by linarith only [issueLo, deltaHi]),
      le_min gaugeHi (by linarith only [issueHi, deltaLo])⟩

/-- Enumerated adjacent closed cells cover their exterior endpoints. In
particular, a switch point between cells remains covered. -/
theorem closed_cells_cover (edge : ℕ → ℝ) (relative : ℝ) (n : ℕ)
    (positive : 0 < n) (first : edge 0 ≤ relative) (last : relative ≤ edge n) :
    ∃ k < n, relative ∈ Set.Icc (edge k) (edge (k + 1)) := by
  have cover : ∀ m, 0 < m → relative ≤ edge m →
      ∃ k < m, relative ∈ Set.Icc (edge k) (edge (k + 1)) := by
    intro m
    induction m with
    | zero =>
        intro pos
        omega
    | succ m ih =>
        intro _ right
        by_cases left : relative ≤ edge m
        · by_cases mPositive : 0 < m
          · obtain ⟨k, previous, inCell⟩ := ih mPositive left
            exact ⟨k, by omega, inCell⟩
          · have zero : m = 0 := by omega
            exact ⟨m, Nat.lt_succ_self m, ⟨by simpa only [zero] using first, right⟩⟩
        · exact ⟨m, Nat.lt_succ_self m, ⟨le_of_not_ge left, right⟩⟩
  exact cover n positive last

/-- A reading whose latest possible observation time follows the cutoff
cannot be certified by dropping the late part of its clock interval. -/
theorem straddling_sample_not_wholly_observed {label gaugeUpper cutoff : ℝ}
    (late : cutoff < label + gaugeUpper) :
    ¬ label + gaugeUpper ≤ cutoff :=
  not_le_of_gt late

/-- A conditional witness can use a wholly available observation or a
causal bridge valid on the actual sample support. The upper reading comes
from the same physical and clock branch in either case. -/
inductive AsOfLowEvidence (sampleTime reading thresholdLower cutoff : ℝ) : Prop
  | measured (latestObservation latestReady upper : ℝ)
      (timeCovered : sampleTime ≤ latestObservation)
      (observedByCutoff : latestObservation ≤ cutoff)
      (deliveredByCutoff : latestReady ≤ cutoff)
      (readingBound : reading ≤ upper) (strictlyLow : upper < thresholdLower)
  | bridge (latestInputReady validFrom validThrough upper : ℝ)
      (inputsByCutoff : latestInputReady ≤ cutoff)
      (timeCovered : sampleTime ∈ Set.Icc validFrom validThrough)
      (readingBound : reading ≤ upper) (strictlyLow : upper < thresholdLower)

theorem AsOfLowEvidence.definitelyLow {sampleTime reading thresholdLower cutoff threshold : ℝ}
    (evidence : AsOfLowEvidence sampleTime reading thresholdLower cutoff)
    (thresholdBound : thresholdLower ≤ threshold) :
    reading < threshold := by
  cases evidence with
  | measured _ _ _ _ _ _ readingBound strictlyLow =>
      exact definitely_low readingBound thresholdBound strictlyLow
  | bridge _ _ _ _ _ _ readingBound strictlyLow =>
      exact definitely_low readingBound thresholdBound strictlyLow

/-- Transfer a complete family of branch-local prefix witnesses to every
sample in the realized history. The condition is on all possible labels in
the chosen clock cell, with the same actual reading and absolute clock. -/
theorem sampled_low_history_from_clock_cells {Label : Type} (label reading : Label → ℝ)
    (edge : ℕ → ℝ) (n : ℕ)
    {nominalIssue historyLength issueOffset gaugeOffset thresholdLower threshold cutoff : ℝ}
    (nonnegativeHistory : 0 ≤ historyLength)
    (positive : 0 < n)
    (ordered : ∀ k < n, edge k ≤ edge (k + 1))
    (relativeBand : issueOffset - gaugeOffset ∈ Set.Icc (edge 0) (edge n))
    (thresholdBound : thresholdLower ≤ threshold)
    (evidence : ∀ k < n, issueOffset - gaugeOffset ∈ Set.Icc (edge k) (edge (k + 1)) →
      ∀ i, label i ∈ Set.Icc (nominalIssue - historyLength + edge k) (nominalIssue + edge (k + 1)) →
        AsOfLowEvidence (label i + gaugeOffset) (reading i) thresholdLower cutoff) :
    ∀ i, InHistory nominalIssue historyLength (label i) issueOffset gaugeOffset → reading i < threshold := by
  intro i actual
  obtain ⟨k, before, inCell⟩ := closed_cells_cover edge (issueOffset - gaugeOffset) n positive
    relativeBand.1 relativeBand.2
  have possible : label i ∈ Set.Icc (nominalIssue - historyLength + edge k) (nominalIssue + edge (k + 1)) :=
    (possible_history_label_iff nonnegativeHistory (ordered k before)).mp
      ⟨issueOffset - gaugeOffset, inCell, history_iff_relative_clock.mp actual⟩
  exact (evidence k before inCell i possible).definitelyLow thresholdBound

#print axioms history_iff_relative_clock
#print axioms independent_relative_clock_band
#print axioms possible_history_label_iff
#print axioms branch_history_clip_iff
#print axioms absolute_gauge_band_for_relative_branch
#print axioms closed_cells_cover
#print axioms straddling_sample_not_wholly_observed
#print axioms sampled_low_history_from_clock_cells

end GeoLean.Validation.ClockedLowHistory
