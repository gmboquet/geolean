import GeoLean.Coupling.WaterCarbonFeedback
import GeoLean.Validation.RegisteredAllowanceCriteria

/-! Exact interval decisions for the registered paired feedback experiment.
Field custody and binding of the typed projections to the selected original
protocol, measurements and model remain conditions of applying the decision. -/
namespace GeoLean.Coupling.WaterCarbonFeedback

open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open GeoLean.Validation.RegisteredAllowanceCriteria (Decision)
open Set

def differenceBand (changed baseline : Band) : Band :=
  (changed.1 - baseline.2, changed.2 - baseline.1)

def absoluteErrorBand (prediction observation : Band) : Band :=
  let difference := differenceBand observation prediction
  (max 0 (max difference.1 (-difference.2)), max |difference.1| |difference.2|)

theorem absoluteErrorBand_sound (prediction observation : Band) {model field : ℝ}
    (predicted : model ∈ realBand prediction) (observed : field ∈ realBand observation) :
    |field - model| ∈ realBand (absoluteErrorBand prediction observation) := by
  have lower : (observation.1 : ℝ) - prediction.2 ≤ field - model :=
    sub_le_sub observed.1 predicted.2
  have upper : field - model ≤ (observation.2 : ℝ) - prediction.1 :=
    sub_le_sub observed.2 predicted.1
  simp only [realBand, mem_Icc, absoluteErrorBand, differenceBand,
    Rat.cast_zero, Rat.cast_sub, Rat.cast_max, Rat.cast_neg, Rat.cast_abs]
  constructor
  · exact max_le (abs_nonneg _) (max_le (lower.trans (le_abs_self _))
      ((neg_le_neg upper).trans (neg_le_abs _)))
  · exact abs_le.mpr ⟨
      (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans lower),
      upper.trans ((le_abs_self _).trans (le_max_right _ _))⟩

def compareBand (actual expected : Band) : Decision :=
  if actual.2 < expected.1 ∨ expected.2 < actual.1 then .rejected
  else if expected.1 ≤ actual.1 ∧ actual.1 ≤ actual.2 ∧ actual.2 ≤ expected.2 then .within
  else .unresolved

theorem compareBand_sound (actual expected : Band) {outcome : ℝ}
    (enclosed : outcome ∈ realBand actual) :
    (compareBand actual expected = .within → outcome ∈ realBand expected) ∧
    (compareBand actual expected = .rejected → outcome ∉ realBand expected) := by
  by_cases separated : actual.2 < expected.1 ∨ expected.2 < actual.1
  · refine ⟨by simp [compareBand, separated], fun _ inside => ?_⟩
    rcases separated with below | above
    · have gap : (actual.2 : ℝ) < expected.1 := by exact_mod_cast below
      exact (not_lt_of_ge (inside.1.trans enclosed.2)) gap
    · have gap : (expected.2 : ℝ) < actual.1 := by exact_mod_cast above
      exact (not_lt_of_ge (enclosed.1.trans inside.2)) gap
  · have accepted : compareBand actual expected = .within →
        expected.1 ≤ actual.1 ∧ actual.1 ≤ actual.2 ∧ actual.2 ≤ expected.2 := by
      simp [compareBand, separated]
    refine ⟨fun within => ?_, by simp [compareBand, separated]; split <;> simp⟩
    have lower : (expected.1 : ℝ) ≤ actual.1 := by exact_mod_cast (accepted within).1
    have upper : (actual.2 : ℝ) ≤ expected.2 := by exact_mod_cast (accepted within).2.2
    exact ⟨lower.trans enclosed.1, enclosed.2.trans upper⟩

structure InitialPair where
  baselineControlled : Band
  baselinePeer : Band
  changedControlled : Band
  changedPeer : Band

structure FeedbackCriteria where
  baselineControlled : Band
  baselinePeer : Band
  appliedIncrement : Band
  maximumPeerDrift : ℚ
  maximumPredictionSpread : ℚ
  maximumObservationWidth : ℚ
  maximumResponseError : ℚ

def InitialPair.checks (initial : InitialPair) (criteria : FeedbackCriteria) : List Decision :=
  [compareBand initial.baselineControlled criteria.baselineControlled,
   compareBand initial.baselinePeer criteria.baselinePeer,
   compareBand (differenceBand initial.changedControlled initial.baselineControlled) criteria.appliedIncrement,
   compareBand (differenceBand initial.changedPeer initial.baselinePeer)
     (-criteria.maximumPeerDrift, criteria.maximumPeerDrift)]

def responseDecision (initial : InitialPair) (criteria : FeedbackCriteria)
    (observation : Band) (candidate : ℚ) (prediction : Option Band) : Decision :=
  let checks := initial.checks criteria
  let candidateError := absoluteErrorBand (candidate, candidate) observation
  let model := prediction.map (fun band => (band.2 - band.1, absoluteErrorBand band observation))
  if checks.contains .rejected || decide (criteria.maximumResponseError < candidateError.1) ||
      model.any (fun result => decide (criteria.maximumResponseError < result.2.1)) then .rejected
  else
    match model with
    | some (spread, error) =>
        if checks.all (· == .within) &&
            decide (spread ≤ criteria.maximumPredictionSpread ∧
              observation.2 - observation.1 ≤ criteria.maximumObservationWidth ∧
              max error.2 candidateError.2 ≤ criteria.maximumResponseError)
        then .within else .unresolved
    | none => .unresolved

theorem responseDecision_within_gates (initial : InitialPair) (criteria : FeedbackCriteria)
    (observation prediction : Band) (candidate : ℚ)
    (within : responseDecision initial criteria observation candidate (some prediction) = .within) :
    (initial.checks criteria).all (· == .within) = true ∧
      prediction.2 - prediction.1 ≤ criteria.maximumPredictionSpread ∧
      observation.2 - observation.1 ≤ criteria.maximumObservationWidth ∧
      max (absoluteErrorBand prediction observation).2
        (absoluteErrorBand (candidate, candidate) observation).2 ≤ criteria.maximumResponseError := by
  unfold responseDecision at within
  dsimp at within
  split at within
  · contradiction
  · split at within
    · rename_i passed
      obtain ⟨checks, bounds⟩ := Bool.and_eq_true_iff.mp passed
      exact ⟨checks, of_decide_eq_true bounds⟩
    · contradiction

theorem responseDecision_rejected_gates (initial : InitialPair) (criteria : FeedbackCriteria)
    (observation : Band) (candidate : ℚ) (prediction : Option Band)
    (rejected : responseDecision initial criteria observation candidate prediction = .rejected) :
    (initial.checks criteria).contains .rejected = true ∨
      criteria.maximumResponseError < (absoluteErrorBand (candidate, candidate) observation).1 ∨
      ∃ band, prediction = some band ∧ criteria.maximumResponseError < (absoluteErrorBand band observation).1 := by
  unfold responseDecision at rejected
  dsimp only at rejected
  split at rejected
  · rename_i adverse
    simp only [Bool.or_eq_true, decide_eq_true_eq] at adverse
    rcases adverse with (opening | candidate) | modeled
    · exact Or.inl opening
    · exact Or.inr (Or.inl candidate)
    · right
      right
      cases prediction with
      | none => simp at modeled
      | some band =>
          exact ⟨band, rfl, by simpa using modeled⟩
  · cases prediction with
    | none => contradiction
    | some band =>
        simp only [Option.map_some] at rejected
        split at rejected <;> contradiction

/-- With an available model band, a within-tolerance decision certifies both
the candidate response and the realized model response against the same pair. -/
theorem responseDecision_within_sound (initial : InitialPair) (criteria : FeedbackCriteria)
    (observation prediction : Band) (candidate : ℚ) {field model : ℝ}
    (observed : field ∈ realBand observation) (modeled : model ∈ realBand prediction)
    (within : responseDecision initial criteria observation candidate (some prediction) = .within) :
    |field - model| ≤ (criteria.maximumResponseError : ℝ) ∧
    |field - (candidate : ℝ)| ≤ (criteria.maximumResponseError : ℝ) := by
  have gates := (responseDecision_within_gates initial criteria observation prediction candidate within).2.2.2
  have modelLimit : ((absoluteErrorBand prediction observation).2 : ℝ) ≤ criteria.maximumResponseError := by
    exact_mod_cast (le_max_left _ _).trans gates
  have candidateLimit : ((absoluteErrorBand (candidate, candidate) observation).2 : ℝ) ≤
      criteria.maximumResponseError := by
    exact_mod_cast (le_max_right _ _).trans gates
  exact ⟨(absoluteErrorBand_sound prediction observation modeled observed).2.trans modelLimit,
    (absoluteErrorBand_sound (candidate, candidate) observation ⟨le_rfl, le_rfl⟩ observed).2.trans candidateLimit⟩

end GeoLean.Coupling.WaterCarbonFeedback
