import Mathlib.Data.List.FinRange
import GeoLean.Validation.StrictBalanceFeasibility

/-!
# One strict margin for a finite shared-threshold sample prefix

A query names either the first inclusive high label or nonattainment on
the full roster. The same trajectory and threshold enter every row. A
nonpositive margin upper bound on a covering relaxation excludes the
corresponding physical event under exact projection to its sample labels.
-/

namespace GeoLean.Numerics.SharedSampleThresholdMargin

open GeoLean.Validation.StrictBalanceFeasibility

private def belowRow {Label : Type*} (reading : Label → ℝ) (threshold : ℝ) (i : Label) :
    Row Unit :=
  ⟨fun _ => reading i, threshold, true⟩

/-- Strict inequalities at finitely many labels admit one positive margin.
The empty list permits any positive margin. -/
theorem strict_iff_positive_margin {Label : Type*} (prefix : List Label)
    (reading : Label → ℝ) (threshold : ℝ) :
    (∀ i ∈ prefix, reading i < threshold) ↔
      ∃ margin : ℝ, 0 < margin ∧ ∀ i ∈ prefix, reading i + margin ≤ threshold := by
  constructor
  · intro strict
    have holds : Holds (prefix.map (belowRow reading threshold)) () := by
      intro row member
      obtain ⟨i, earlier, rfl⟩ := List.mem_map.mp member
      simpa [belowRow, Row.Holds] using strict i earlier
    obtain ⟨margin, positive, _, _, relaxed⟩ := (holds_iff_positive_slack _ ()).mp holds
    refine ⟨margin, positive, ?_⟩
    intro i earlier
    have row := relaxed (belowRow reading threshold i) (List.mem_map.mpr ⟨i, earlier, rfl⟩)
    simpa [belowRow, Row.WithSlack] using row
  · rintro ⟨margin, positive, relaxed⟩ i earlier
    exact (lt_add_of_pos_right _ positive).trans_le (relaxed i earlier)

/-- A first-label query uses exactly its preceding labels. Nonattainment
uses every label and has no inclusive high row. -/
def lowLabels {n : ℕ} : Option (Fin n) → List (Fin n)
  | some query => (List.finRange n).filter (fun i => decide (i < query))
  | none => List.finRange n

@[simp]
theorem mem_lowLabels_some {n : ℕ} (i query : Fin n) :
    i ∈ lowLabels (some query) ↔ i < query := by
  simp [lowLabels]

def inclusiveHigh {n : ℕ} (reading : Fin n → ℝ) (threshold : ℝ) : Option (Fin n) → Prop
  | some query => threshold ≤ reading query
  | none => True

/-- The requested sampled outcome on a single trajectory. -/
def Outcome {n : ℕ} (reading : Fin n → ℝ) (threshold : ℝ) (query : Option (Fin n)) : Prop :=
  inclusiveHigh reading threshold query ∧ ∀ i ∈ lowLabels query, reading i < threshold

/-- The closed inequalities used by a margin optimization. -/
def MarginRows {n : ℕ} (reading : Fin n → ℝ) (threshold : ℝ) (query : Option (Fin n))
    (margin : ℝ) : Prop :=
  0 ≤ margin ∧ inclusiveHigh reading threshold query ∧
    ∀ i ∈ lowLabels query, reading i + margin ≤ threshold

theorem firstAt_iff {n : ℕ} (reading : Fin n → ℝ) (threshold : ℝ) (query : Fin n) :
    Outcome reading threshold (some query) ↔
      threshold ≤ reading query ∧ ∀ i < query, reading i < threshold := by
  simp [Outcome, inclusiveHigh]

theorem nonattainment_iff {n : ℕ} (reading : Fin n → ℝ) (threshold : ℝ) :
    Outcome reading threshold none ↔ ∀ i, reading i < threshold := by
  simp [Outcome, inclusiveHigh, lowLabels]

theorem firstAt_iff_high_of_empty_prefix {n : ℕ} (reading : Fin n → ℝ)
    (threshold : ℝ) (query : Fin n) (empty : ¬ ∃ i, i < query) :
    Outcome reading threshold (some query) ↔ threshold ≤ reading query := by
  rw [firstAt_iff]
  exact ⟨And.left, fun high => ⟨high, fun i earlier => (empty ⟨i, earlier⟩).elim⟩⟩

/-- The initial sample can be queried by inclusive feasibility alone. -/
theorem firstAt_zero_iff_high {n : ℕ} (reading : Fin (n + 1) → ℝ) (threshold : ℝ) :
    Outcome reading threshold (some 0) ↔ threshold ≤ reading 0 := by
  apply firstAt_iff_high_of_empty_prefix
  rintro ⟨i, earlier⟩
  have h : i.val < (0 : Fin (n + 1)).val := earlier
  exact Nat.not_lt_zero i.val (by simpa only [Fin.val_zero] using h)

theorem outcome_iff_positive_margin {n : ℕ} (reading : Fin n → ℝ)
    (threshold : ℝ) (query : Option (Fin n)) :
    Outcome reading threshold query ↔
      ∃ margin : ℝ, 0 < margin ∧ MarginRows reading threshold query margin := by
  have shared := strict_iff_positive_margin (lowLabels query) reading threshold
  constructor
  · rintro ⟨high, low⟩
    obtain ⟨margin, positive, rows⟩ := shared.mp low
    exact ⟨margin, positive, positive.le, high, rows⟩
  · rintro ⟨margin, positive, _, high, rows⟩
    exact ⟨high, shared.mpr ⟨margin, positive, rows⟩⟩

/-- Necessary exclusion under an outer cover preserving the sample roster
and shared threshold. A positive relaxed margin alone supplies only a
witness for the relaxed rows. -/
theorem physical_outcome_excluded_of_nonpositive_margin
    {n : ℕ} {Physical Relaxed : Type*} (physical : Physical → Prop) (admitted : Relaxed → Prop)
    (physicalReading : Physical → Fin n → ℝ) (physicalThreshold : Physical → ℝ)
    (relaxedReading : Relaxed → Fin n → ℝ) (relaxedThreshold : Relaxed → ℝ)
    (query : Option (Fin n))
    (cover : ∀ world, physical world → ∃ witness, admitted witness ∧
      relaxedReading witness = physicalReading world ∧ relaxedThreshold witness = physicalThreshold world)
    (upper : ∀ witness margin, admitted witness →
      MarginRows (relaxedReading witness) (relaxedThreshold witness) query margin → margin ≤ 0) :
    ¬ ∃ world, physical world ∧ Outcome (physicalReading world) (physicalThreshold world) query := by
  rintro ⟨world, allowed, occurred⟩
  obtain ⟨witness, admittedWorld, readings, threshold⟩ := cover world allowed
  obtain ⟨margin, positive, originalRows⟩ := (outcome_iff_positive_margin _ _ _).mp occurred
  have rows : MarginRows (relaxedReading witness) (relaxedThreshold witness) query margin := by
    rw [readings, threshold]
    exact originalRows
  exact (not_lt_of_ge (upper witness margin admittedWorld rows)) positive

#print axioms strict_iff_positive_margin
#print axioms firstAt_iff
#print axioms nonattainment_iff
#print axioms firstAt_zero_iff_high
#print axioms outcome_iff_positive_margin
#print axioms physical_outcome_excluded_of_nonpositive_margin

end GeoLean.Numerics.SharedSampleThresholdMargin
