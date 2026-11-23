import GeoLean.Validation.CoDatumFloodPrediction

/-! The signed difference of forecast and survey intervals gives a
checked absolute-error range. A missing upper endpoint cannot establish
a within-threshold comparison. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open SharedSystematicConsistency (Band realBand)
open RegisteredAllowanceCriteria (Decision)

def discrepancyRange (prediction : Band) (observed : DepthRange) : DepthRange :=
  let first := observed.lower - prediction.2
  let backward := observed.upper.map (fun upper => prediction.1 - upper)
  ⟨max 0 (max first (backward.getD 0)), observed.upper.map (fun upper => max |first| |upper - prediction.1|)⟩

theorem discrepancy_sound (prediction : Band) (observed : DepthRange) {model field : ℝ}
    (modelBound : model ∈ realBand prediction) (fieldBound : observed.Contains field) :
    (discrepancyRange prediction observed).Contains |field - model| := by
  have lower : (observed.lower : ℝ) - prediction.2 ≤ field - model := sub_le_sub fieldBound.1 modelBound.2
  constructor
  · simp only [discrepancyRange, Rat.cast_max, Rat.cast_zero, Rat.cast_sub]
    refine max_le (abs_nonneg _) (max_le (lower.trans (le_abs_self _)) ?_)
    cases upper : observed.upper with
    | none => simpa only [upper, Option.map_none, Option.getD_none, Rat.cast_zero] using abs_nonneg (field - model)
    | some last =>
      have backward : (prediction.1 : ℝ) - last ≤ model - field :=
        sub_le_sub modelBound.1 (fieldBound.2 last upper)
      simp only [Option.map_some, Option.getD_some, Rat.cast_sub]
      exact backward.trans (by simpa only [neg_sub] using neg_le_abs (field - model))
  · intro endpoint found
    change observed.upper.map (fun upper => max |observed.lower - prediction.2| |upper - prediction.1|) =
      some endpoint at found
    cases upper : observed.upper with
    | none => simp [upper] at found
    | some last =>
      simp only [upper, Option.map_some, Option.some.injEq] at found
      subst endpoint
      have higher : field - model ≤ (last : ℝ) - prediction.1 :=
        sub_le_sub (fieldBound.2 last upper) modelBound.1
      simp only [Rat.cast_max, Rat.cast_abs, Rat.cast_sub]
      apply abs_le.mpr
      exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans lower),
        higher.trans ((le_abs_self _).trans (le_max_right _ _))⟩

def DepthRange.decision (range : DepthRange) (threshold : ℚ) : Decision :=
  if threshold < range.lower then .rejected
  else match range.upper with
    | none => .unresolved
    | some last => if last ≤ threshold then .within else .unresolved

theorem DepthRange.rejection_sound (range : DepthRange) (threshold : ℚ) {actual : ℝ}
    (enclosed : range.Contains actual) (rejected : range.decision threshold = .rejected) :
    (threshold : ℝ) < actual := by
  by_cases enough : threshold < range.lower
  · exact (show (threshold : ℝ) < range.lower by exact_mod_cast enough).trans_le enclosed.1
  · cases upper : range.upper <;> simp [DepthRange.decision, enough, upper] at rejected
    split at rejected <;> contradiction

theorem DepthRange.within_sound (range : DepthRange) (threshold : ℚ) {actual : ℝ}
    (enclosed : range.Contains actual) (within : range.decision threshold = .within) :
    actual ≤ (threshold : ℝ) := by
  by_cases adverse : threshold < range.lower
  · simp [DepthRange.decision, adverse] at within
  · cases upper : range.upper with
    | none => simp [DepthRange.decision, adverse, upper] at within
    | some last =>
      have bound : last ≤ threshold := by
        simpa [DepthRange.decision, adverse, upper] using within
      exact (enclosed.2 last upper).trans (by exact_mod_cast bound)

#print axioms discrepancy_sound
#print axioms DepthRange.rejection_sound
#print axioms DepthRange.within_sound

end GeoLean.Validation.CoDatumFloodObservation
