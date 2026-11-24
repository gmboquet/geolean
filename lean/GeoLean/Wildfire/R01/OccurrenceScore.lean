import GeoLean.Coupling.ReactionConstitutiveBalance

/-! Retrospective comparison of archived binary occurrence scores.
The selected observational labels, period identities, and archived
probabilities are premises from the authorized records. -/
namespace GeoLean.Wildfire.R01.OccurrenceScore

open GeoLean.General (SourceIndex)
open GeoLean.Coupling.ReactionConstitutiveBalance (Band)

inductive Observation where
  | lightning
  | human
  | unattributed
  | verifiedNoFire
  | unresolved
  deriving DecidableEq

def Observation.event : Observation → Option Bool
  | .lightning | .human | .unattributed => some true
  | .verifiedNoFire => some false
  | .unresolved => none

def Observation.Allows (observation : Observation) (occurred : Bool) : Prop :=
  match observation.event with
  | some observed => occurred = observed
  | none => True

structure Row where
  period : String
  candidate : ℚ
  reference : ℚ
  observation : Observation
  deriving DecidableEq

def Row.Admissible (row : Row) : Prop :=
  row.period ≠ "" ∧ 0 ≤ row.candidate ∧ row.candidate ≤ 1 ∧
    0 ≤ row.reference ∧ row.reference ≤ 1

instance (row : Row) : Decidable row.Admissible := by
  unfold Row.Admissible
  infer_instance

def Row.difference (row : Row) (occurred : Bool) : ℚ :=
  let label : ℚ := if occurred then 1 else 0
  (row.candidate - label)^2 - (row.reference - label)^2

def Row.scoreBand (row : Row) : Band :=
  match row.observation.event with
  | some occurred => ⟨row.difference occurred, row.difference occurred⟩
  | none => ⟨min (row.difference false) (row.difference true),
      max (row.difference false) (row.difference true)⟩

theorem Row.difference_enclosed (row : Row) {occurred : Bool}
    (permitted : row.observation.Allows occurred) :
    row.scoreBand.Contains (row.difference occurred) := by
  cases known : row.observation.event with
  | none =>
    cases occurred with
    | false =>
      exact ⟨by simp [scoreBand, known], by simp [scoreBand, known]⟩
    | true =>
      exact ⟨by simp [scoreBand, known], by simp [scoreBand, known]⟩
  | some observed =>
    have equal : occurred = observed := by simpa [Observation.Allows, known] using permitted
    subst occurred
    simp [scoreBand, known, Band.Contains]

theorem Row.score_endpoints_attained (row : Row) :
    ∃ lower upper, row.observation.Allows lower ∧ row.observation.Allows upper ∧
      row.difference lower = row.scoreBand.lower ∧ row.difference upper = row.scoreBand.upper := by
  cases known : row.observation.event with
  | none =>
    by_cases order : row.difference false ≤ row.difference true
    · exact ⟨false, true, by simp [Observation.Allows, known], by simp [Observation.Allows, known],
        by simp [scoreBand, known, min_eq_left order],
        by simp [scoreBand, known, max_eq_right order]⟩
    · have reverse := le_of_not_ge order
      exact ⟨true, false, by simp [Observation.Allows, known], by simp [Observation.Allows, known],
        by simp [scoreBand, known, min_eq_right reverse],
        by simp [scoreBand, known, max_eq_left reverse]⟩
  | some observed =>
    exact ⟨observed, observed, by simp [Observation.Allows, known],
      by simp [Observation.Allows, known], by simp [scoreBand, known], by simp [scoreBand, known]⟩

def sumBand : List Row → Band
  | [] => ⟨0, 0⟩
  | row :: rest =>
    let tail := sumBand rest
    ⟨row.scoreBand.lower + tail.lower, row.scoreBand.upper + tail.upper⟩

/-- One score difference per original row under its observed label constraint. -/
inductive Completion : List Row → ℚ → Prop where
  | nil : Completion [] 0
  | cons {row : Row} {occurred : Bool} {rest : List Row} {total : ℚ}
      (permitted : row.observation.Allows occurred) (suffix : Completion rest total) :
      Completion (row :: rest) (row.difference occurred + total)

theorem Completion.enclosed {rows : List Row} {total : ℚ} (completion : Completion rows total) :
    (sumBand rows).Contains total := by
  induction completion with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | @cons row _ _ _ permitted _ ih =>
    have enclosed := row.difference_enclosed permitted
    exact ⟨add_le_add enclosed.1 ih.1, add_le_add enclosed.2 ih.2⟩

theorem sum_endpoints_attained (rows : List Row) :
    Completion rows (sumBand rows).lower ∧ Completion rows (sumBand rows).upper := by
  induction rows with
  | nil => exact ⟨.nil, .nil⟩
  | cons row rest ih =>
    obtain ⟨lo, hi, allowedLo, allowedHi, exactLo, exactHi⟩ := row.score_endpoints_attained
    exact ⟨by simpa only [sumBand, exactLo] using Completion.cons allowedLo ih.1,
      by simpa only [sumBand, exactHi] using Completion.cons allowedHi ih.2⟩

structure Report where
  registeredPeriods : ℕ
  lightning : ℕ
  human : ℕ
  unattributed : ℕ
  verifiedNoFire : ℕ
  unresolved : ℕ
  scoreDifference : Band
  deriving DecidableEq

def summarize (rows : List Row) : Report :=
  let count := fun label => rows.countP (fun row => decide (row.observation = label))
  let bounds := sumBand rows
  { registeredPeriods := rows.length
    lightning := count .lightning
    human := count .human
    unattributed := count .unattributed
    verifiedNoFire := count .verifiedNoFire
    unresolved := count .unresolved
    scoreDifference := ⟨bounds.lower / rows.length, bounds.upper / rows.length⟩ }

structure Origins where
  protocol : SourceIndex
  roster : SourceIndex
  candidate : SourceIndex
  reference : SourceIndex
  observations : SourceIndex
  summary : SourceIndex
  deriving DecidableEq

structure Selection where
  origins : Origins
  rows : List Row
  report : Report
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  (selected.rows ≠ [] ∧ (selected.rows.map Row.period).Nodup ∧
    ∀ row ∈ selected.rows, row.Admissible) ∧
  selected.report = summarize selected.rows

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

structure Checked (selected received : Selection) : Type where
  original : received = selected
  valid : selected.Valid

def check (selected received : Selection) : Option (Checked selected received) :=
  if valid : received = selected ∧ selected.Valid then some ⟨valid.1, valid.2⟩ else none

theorem check_accepts (selected received : Selection) :
    (check selected received).isSome = true ↔ received = selected ∧ selected.Valid := by
  unfold check
  split <;> simp_all

theorem Checked.retains_registered_denominator {selected received : Selection}
    (checked : Checked selected received) :
    received.report.registeredPeriods = selected.rows.length ∧ received.report = summarize selected.rows := by
  have report : received.report = summarize selected.rows := by rw [checked.original, checked.valid.2]
  exact ⟨congrArg Report.registeredPeriods report, report⟩

theorem Checked.mean_score_encloses {selected received : Selection} (checked : Checked selected received)
    {total : ℚ} (completion : Completion selected.rows total) :
    received.report.scoreDifference.Contains (total / received.report.registeredPeriods) := by
  rw [checked.retains_registered_denominator.2]
  have band := completion.enclosed
  have nonnegative : (0 : ℚ) ≤ selected.rows.length := by positivity
  exact ⟨div_le_div_of_nonneg_right band.1 nonnegative, div_le_div_of_nonneg_right band.2 nonnegative⟩

theorem Checked.mean_score_endpoints_attained {selected received : Selection}
    (checked : Checked selected received) :
    ∃ lo hi, Completion selected.rows lo ∧ Completion selected.rows hi ∧
      received.report.scoreDifference.lower = lo / received.report.registeredPeriods ∧
      received.report.scoreDifference.upper = hi / received.report.registeredPeriods := by
  rw [checked.retains_registered_denominator.2]
  exact ⟨_, _, (sum_endpoints_attained selected.rows).1, (sum_endpoints_attained selected.rows).2, rfl, rfl⟩

#print axioms Row.difference_enclosed
#print axioms Row.score_endpoints_attained
#print axioms Completion.enclosed
#print axioms sum_endpoints_attained
#print axioms check_accepts
#print axioms Checked.retains_registered_denominator
#print axioms Checked.mean_score_encloses
#print axioms Checked.mean_score_endpoints_attained

end GeoLean.Wildfire.R01.OccurrenceScore
