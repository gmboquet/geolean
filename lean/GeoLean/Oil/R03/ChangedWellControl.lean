import GeoLean.General.ScientificTypes
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Conditional phase-rate verification on an exact changed well schedule.
The original chart and validated model must support the stated local
capped-drawdown relation and the fixed phase fractions. -/
namespace GeoLean.Oil.R03.ChangedWellControl

open GeoLean.General

structure Row where
  start : ℚ
  finish : ℚ
  reservoirPressure : ℚ
  setpoint : ℚ
  productivity : ℚ
  rateCap : ℚ
  liquidFraction : ℚ
  deriving DecidableEq

def Row.withSetpoint (row : Row) (pressure : ℚ) : Row := {row with setpoint := pressure}

def Row.totalRate (row : Row) : ℚ :=
  min row.rateCap (max 0 (row.productivity * (row.reservoirPressure - row.setpoint)))

structure Endpoints where
  pressure : ℚ
  liquidRate : ℚ
  gasRate : ℚ
  deriving DecidableEq

def Row.endpoints (row : Row) : Endpoints :=
  ⟨row.reservoirPressure, row.totalRate * row.liquidFraction, row.totalRate * (1 - row.liquidFraction)⟩

def Row.liquidAmount (row : Row) : ℚ := (row.finish - row.start) * row.endpoints.liquidRate

def Row.gasAmount (row : Row) : ℚ := (row.finish - row.start) * row.endpoints.gasRate

theorem Row.phase_rates_sum (row : Row) :
    row.endpoints.liquidRate + row.endpoints.gasRate = row.totalRate := by
  unfold endpoints
  dsimp
  ring

theorem Row.setpoint_antitone (row : Row) (nonnegative : 0 ≤ row.productivity) :
    Antitone (fun p => (row.withSetpoint p).totalRate) := by
  intro lower upper order
  exact min_le_min le_rfl (max_le_max le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_left order _) nonnegative))

def Row.Admissible (row : Row) : Prop :=
  row.start < row.finish ∧ 0 ≤ row.reservoirPressure ∧ 0 ≤ row.setpoint ∧
    0 ≤ row.productivity ∧ 0 ≤ row.rateCap ∧ 0 ≤ row.liquidFraction ∧ row.liquidFraction ≤ 1

instance (row : Row) : Decidable row.Admissible := by
  unfold Row.Admissible
  infer_instance

def covers (start finish : ℚ) : List Row → Bool
  | [] => decide (start = finish)
  | row :: rest => decide (row.start = start ∧ row.Admissible) && covers row.finish finish rest

structure Support where
  registration : SourceIndex
  clock : SourceIndex
  chart : SourceIndex
  model : SourceIndex
  phaseBasis : SourceIndex
  baselineSchedule : SourceIndex
  changedSchedule : SourceIndex
  baselineOutput : SourceIndex
  changedOutput : SourceIndex
  well : String
  start : ℚ
  finish : ℚ
  deriving DecidableEq

structure Selection where
  support : Support
  baseline : List Row
  changed : List Row
  changedIndex : ℕ
  newSetpoint : ℚ
  baselineEndpoints : List Endpoints
  changedEndpoints : List Endpoints
  deriving DecidableEq

def Selection.RegisteredChange (s : Selection) : Prop :=
  s.changedIndex < s.baseline.length ∧ (s.baseline.map Row.setpoint)[s.changedIndex]? ≠ some s.newSetpoint ∧
    s.changed = s.baseline.modify s.changedIndex (fun row => row.withSetpoint s.newSetpoint)

instance (s : Selection) : Decidable s.RegisteredChange := by
  unfold Selection.RegisteredChange
  infer_instance

def Selection.Valid (s : Selection) : Prop :=
  (s.support.well ≠ "" ∧ s.support.start < s.support.finish ∧ 0 ≤ s.newSetpoint ∧
    covers s.support.start s.support.finish s.baseline = true) ∧
  s.RegisteredChange ∧
  s.baselineEndpoints = s.baseline.map Row.endpoints ∧ s.changedEndpoints = s.changed.map Row.endpoints

instance (s : Selection) : Decidable s.Valid := by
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

theorem Checked.exact_registrations {selected received : Selection} (checked : Checked selected received) :
    received.support = selected.support ∧ selected.RegisteredChange ∧
    received.baselineEndpoints = selected.baseline.map Row.endpoints ∧
    received.changedEndpoints = selected.changed.map Row.endpoints := by
  rw [checked.original]
  exact ⟨rfl, checked.valid.2⟩

private theorem sum_modify_difference (rows : List Row) (index : ℕ) (change : Row → Row) (f : Row → ℚ) :
    ((rows.modify index change).map f).sum - (rows.map f).sum =
      (rows[index]?.map (fun row => f (change row) - f row)).getD 0 := by
  induction rows generalizing index with
  | nil => cases index <;> simp
  | cons row rest ih =>
    cases index with
    | zero => simp
    | succ next =>
      simp
      linear_combination ih next

theorem Checked.exact_phase_changes {selected received : Selection} (checked : Checked selected received) :
    received.support = selected.support ∧
      (received.changed.map Row.liquidAmount).sum - (received.baseline.map Row.liquidAmount).sum =
        (selected.baseline[selected.changedIndex]?.map
          (fun row => (row.withSetpoint selected.newSetpoint).liquidAmount - row.liquidAmount)).getD 0 ∧
      (received.changed.map Row.gasAmount).sum - (received.baseline.map Row.gasAmount).sum =
        (selected.baseline[selected.changedIndex]?.map
          (fun row => (row.withSetpoint selected.newSetpoint).gasAmount - row.gasAmount)).getD 0 := by
  rw [checked.original]
  refine ⟨rfl, ?_, ?_⟩
  · rw [checked.valid.2.1.2.2]
    exact sum_modify_difference _ _ _ _
  · rw [checked.valid.2.1.2.2]
    exact sum_modify_difference _ _ _ _

#print axioms Row.phase_rates_sum
#print axioms Row.setpoint_antitone
#print axioms check_accepts
#print axioms Checked.exact_registrations
#print axioms Checked.exact_phase_changes

end GeoLean.Oil.R03.ChangedWellControl
