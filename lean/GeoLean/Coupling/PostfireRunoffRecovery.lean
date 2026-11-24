import GeoLean.General.ScientificTypes
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Finite postfire runoff accounting on the original recovery partition.
The adopter authenticates the event, original producer and receiver materials,
and corresponding projected amounts in cubic metres. -/
namespace GeoLean.Coupling.PostfireRunoffRecovery

open GeoLean.General

inductive Role where
  | baseline
  | changed
  deriving DecidableEq

structure Support where
  request : SourceIndex
  protocol : SourceIndex
  producer : SourceIndex
  receiverRegistration : SourceIndex
  receiverInput : SourceIndex
  signedIssue : SourceIndex
  event : String
  catchment : String
  frame : String
  epoch : String
  role : Role
  issueTime : ℚ
  burnStart : ℚ
  burnFinish : ℚ
  deriving DecidableEq

structure RunoffImport where
  start : ℚ
  finish : ℚ
  amount : ℚ
  deriving DecidableEq

structure Row where
  start : ℚ
  finish : ℚ
  input : ℚ
  exported : ℚ
  retained : ℚ
  storageChange : ℚ
  deriving DecidableEq

def Row.importRow (row : Row) : RunoffImport := ⟨row.start, row.finish, row.exported⟩

def Row.residual (row : Row) : ℚ := row.input - row.exported - row.retained - row.storageChange

/-- The ordered projection follows the registered windows, including the first
recovery window at the burn endpoint. -/
def follows (start : ℚ) : List Row → Bool
  | [] => true
  | row :: rest => decide (row.start = start ∧ row.start < row.finish) && follows row.finish rest

structure Selection where
  support : Support
  rows : List Row
  imports : List RunoffImport
  tolerance : ℚ
  deriving DecidableEq

def Selection.WellSupported (selected : Selection) : Prop :=
  0 ≤ selected.support.issueTime ∧ selected.support.issueTime < selected.support.burnStart ∧
    selected.support.burnStart < selected.support.burnFinish ∧ selected.rows ≠ [] ∧
    follows selected.support.burnFinish selected.rows = true ∧ 0 ≤ selected.tolerance ∧
    (∀ row ∈ selected.rows, 0 ≤ row.input ∧ 0 ≤ row.exported ∧ 0 ≤ row.retained)

def Selection.Valid (selected : Selection) : Prop :=
  selected.WellSupported ∧ selected.imports = selected.rows.map Row.importRow

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid Selection.WellSupported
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

def Selection.horizonResidual (selected : Selection) : ℚ := (selected.rows.map Row.residual).sum

def Selection.WithinTolerance (selected : Selection) : Prop :=
  (∀ row ∈ selected.rows, |row.residual| ≤ selected.tolerance) ∧
    |selected.horizonResidual| ≤ selected.tolerance

def Selection.budgetPass (selected : Selection) : Bool :=
  haveI : Decidable selected.WithinTolerance := by unfold WithinTolerance; infer_instance
  decide selected.WithinTolerance

theorem Selection.budget_pass_iff (selected : Selection) :
    selected.budgetPass = true ↔
      (∀ row ∈ selected.rows, |row.residual| ≤ selected.tolerance) ∧
        |selected.horizonResidual| ≤ selected.tolerance := by
  simp [budgetPass, WithinTolerance]

private theorem sum_balance (rows : List Row) :
    (rows.map Row.input).sum - (rows.map Row.exported).sum -
      (rows.map Row.retained).sum - (rows.map Row.storageChange).sum =
    (rows.map Row.residual).sum := by
  induction rows with
  | nil => simp
  | cons row rest balance =>
    simp only [List.map_cons, List.sum_cons, Row.residual]
    linear_combination balance

theorem Checked.receiving_budget {selected received : Selection} (checked : Checked selected received) :
    received.support = selected.support ∧
    (selected.imports.map RunoffImport.amount).sum = (selected.rows.map Row.exported).sum ∧
    (selected.rows.map Row.input).sum - (selected.imports.map RunoffImport.amount).sum -
      (selected.rows.map Row.retained).sum - (selected.rows.map Row.storageChange).sum =
      selected.horizonResidual := by
  have exports : (selected.imports.map RunoffImport.amount).sum = (selected.rows.map Row.exported).sum := by
    rw [checked.valid.2, List.map_map]
    rfl
  exact ⟨congrArg Selection.support checked.original, exports, by rw [exports]; exact sum_balance selected.rows⟩

structure Band where
  lower : ℚ
  upper : ℚ

def Band.Contains (limits : Band) (amount : ℚ) : Prop := limits.lower ≤ amount ∧ amount ≤ limits.upper

/-- The four enclosures apply to the same projected accounting window, including
its signed storage change. -/
theorem Row.residual_enclosed (row : Row) (input exported retained storage : Band)
    (withinInput : input.Contains row.input) (withinExport : exported.Contains row.exported)
    (withinRetained : retained.Contains row.retained) (withinStorage : storage.Contains row.storageChange) :
    (⟨input.lower - exported.upper - retained.upper - storage.upper,
      input.upper - exported.lower - retained.lower - storage.lower⟩ : Band).Contains row.residual := by
  constructor
  · unfold Row.residual
    linarith [withinInput.1, withinExport.2, withinRetained.2, withinStorage.2]
  · unfold Row.residual
    linarith [withinInput.2, withinExport.1, withinRetained.1, withinStorage.1]

theorem Row.shared_input_storage_offset (row : Row) (offset : ℚ) :
    ({row with
      input := row.input + offset
      storageChange := row.storageChange + offset} : Row).residual = row.residual := by
  unfold Row.residual
  dsimp
  ring

#print axioms check_accepts
#print axioms Selection.budget_pass_iff
#print axioms Checked.receiving_budget
#print axioms Row.residual_enclosed
#print axioms Row.shared_input_storage_offset

end GeoLean.Coupling.PostfireRunoffRecovery
