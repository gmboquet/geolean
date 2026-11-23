import GeoLean.UQ.PilotUncertaintyUtility

/-! Keep every selected target and scientific alternative in the report,
including rows that are adverse or lack a resolved inverse claim. -/
namespace GeoLean.UQ.PilotUncertaintyRoster

open PilotUncertaintyUtility

structure Row where
  criterion : Criterion
  observedScope : Scope
  observed : Observation

def Row.Valid (row : Row) : Prop :=
  row.criterion.Valid ∧ row.observed.Valid ∧ row.observedScope = row.criterion.scope

instance (row : Row) : Decidable row.Valid := by
  unfold Row.Valid
  infer_instance

def Row.decisions (row : Row) : Decisions := evaluate row.criterion row.observed

def Row.adverse (row : Row) : Prop :=
  row.decisions.coverage = .adverse ∨ row.decisions.forwardPrecision = .adverse ∨
    row.decisions.inversePrecision = .adverse

instance (row : Row) : Decidable row.adverse := by
  unfold Row.adverse
  infer_instance

def familyDecision (rows : List Row) : Assessment :=
  if ∃ row ∈ rows, row.adverse then .adverse
  else if ∀ row ∈ rows, row.decisions.Useful then .met
  else .unresolved

private theorem not_adverse_when_useful {row : Row} (passes : row.decisions.Useful) : ¬row.adverse := by
  simp [Row.adverse, passes.1, passes.2.1, passes.2.2]

theorem family_adverse_iff (rows : List Row) :
    familyDecision rows = .adverse ↔ ∃ row ∈ rows, row.adverse := by
  by_cases fails : ∃ row ∈ rows, row.adverse
  · simp [familyDecision, fails]
  · by_cases passes : ∀ row ∈ rows, row.decisions.Useful
    · rw [familyDecision, if_neg fails, if_pos passes]
      simp [fails]
    · rw [familyDecision, if_neg fails, if_neg passes]
      simp [fails]

theorem family_useful_iff (rows : List Row) :
    familyDecision rows = .met ↔ ∀ row ∈ rows, row.decisions.Useful := by
  constructor
  · intro useful
    by_contra notAll
    by_cases fails : ∃ row ∈ rows, row.adverse <;> simp [familyDecision, fails, notAll] at useful
  · intro passes
    have noFailure : ¬∃ row ∈ rows, row.adverse := by
      rintro ⟨row, member, fails⟩
      exact not_adverse_when_useful (passes row member) fails
    rw [familyDecision, if_neg noFailure, if_pos passes]

structure Certificate (approved : List Criterion) (rows : List Row) : Type where
  nonempty : approved ≠ []
  unique : (approved.map Criterion.scope).Nodup
  exact_roster : rows.map Row.criterion = approved
  exact_row : ∀ row ∈ rows, row.Valid

inductive Failure
  | emptyRoster
  | duplicateScope
  | rosterMismatch
  | invalidRow
  deriving DecidableEq, Repr

def check (approved : List Criterion) (rows : List Row) : Except Failure (Certificate approved rows) := do
  if empty : approved = [] then throw .emptyRoster else
  if unique : (approved.map Criterion.scope).Nodup then
    if exact : rows.map Row.criterion = approved then
      if valid : ∀ row ∈ rows, row.Valid then pure ⟨empty, unique, exact, valid⟩
      else throw .invalidRow
    else throw .rosterMismatch
  else throw .duplicateScope

theorem Certificate.every_selected (checked : Certificate approved rows)
    (useful : familyDecision rows = .met) {criterion : Criterion} (selected : criterion ∈ approved) :
    ∃ row ∈ rows, row.criterion = criterion ∧ row.observedScope = criterion.scope ∧
      row.decisions.Useful := by
  obtain ⟨row, enrolled, exact⟩ := List.mem_map.mp (checked.exact_roster.symm ▸ selected)
  exact ⟨row, enrolled, exact, (checked.exact_row row enrolled).2.2.trans (congrArg Criterion.scope exact),
    (family_useful_iff rows).mp useful row enrolled⟩

#print axioms family_adverse_iff
#print axioms family_useful_iff
#print axioms Certificate.every_selected

end GeoLean.UQ.PilotUncertaintyRoster
