import GeoLean.General.ScientificTypes

/-! Directed dewatering ledger arithmetic for one selected accounting window.
The adopter supplies the original byte identities and the corresponding
window-integrated quantities in cubic metres. -/
namespace GeoLean.Coupling.ExtractionDewatering

open GeoLean.General

inductive Direction where
  | sourceToReceiver
  | receiverToSource
  deriving DecidableEq

structure Support where
  request : SourceIndex
  protocol : SourceIndex
  route : SourceIndex
  baselineRun : SourceIndex
  changedRun : SourceIndex
  baselineIntake : SourceIndex
  changedIntake : SourceIndex
  baselineReceiver : SourceIndex
  changedReceiver : SourceIndex
  sourceBoundary : String
  receiverBoundary : String
  direction : Direction
  startSeconds : ℚ
  endSeconds : ℚ
  deriving DecidableEq

structure Window where
  injection : ℚ
  dewatering : ℚ
  siteOtherIn : ℚ
  siteOtherOut : ℚ
  siteStorageChange : ℚ
  receivedDewatering : ℚ
  receiverOtherIn : ℚ
  receiverOut : ℚ
  receiverStorageChange : ℚ
  deriving DecidableEq

def Window.Directed (row : Window) : Prop :=
  0 ≤ row.dewatering ∧ 0 ≤ row.receivedDewatering

instance (row : Window) : Decidable row.Directed := by
  unfold Window.Directed
  infer_instance

structure Pair where
  support : Support
  baseline : Window
  changed : Window
  deriving DecidableEq

def Pair.Valid (pair : Pair) : Prop :=
  pair.support.direction = .sourceToReceiver ∧
    pair.support.sourceBoundary ≠ pair.support.receiverBoundary ∧
    pair.support.startSeconds < pair.support.endSeconds ∧
    pair.baseline.Directed ∧ pair.changed.Directed

instance (pair : Pair) : Decidable pair.Valid := by
  unfold Pair.Valid
  infer_instance

structure Checked (selected submitted : Pair) : Type where
  original : submitted = selected
  valid : selected.Valid

def check (selected submitted : Pair) : Option (Checked selected submitted) :=
  if valid : submitted = selected ∧ selected.Valid then some ⟨valid.1, valid.2⟩ else none

theorem check_accepts (selected submitted : Pair) :
    (check selected submitted).isSome = true ↔ submitted = selected ∧ selected.Valid := by
  unfold check
  split <;> simp_all

def Window.handoffResidual (row : Window) : ℚ :=
  row.receivedDewatering - row.dewatering

def Window.siteResidual (row : Window) : ℚ :=
  row.siteOtherIn + row.injection - row.siteOtherOut - row.dewatering - row.siteStorageChange

def Window.receiverResidual (row : Window) : ℚ :=
  row.receiverOtherIn + row.receivedDewatering - row.receiverOut - row.receiverStorageChange

/-- The two operational boundaries are inside the combined water budget. -/
def Window.externalResidual (row : Window) : ℚ :=
  row.siteOtherIn + row.injection - row.siteOtherOut - row.siteStorageChange +
    row.receiverOtherIn - row.receiverOut - row.receiverStorageChange

theorem Window.external_residual_eq (row : Window) :
    row.externalResidual = row.siteResidual + row.receiverResidual - row.handoffResidual := by
  unfold externalResidual siteResidual receiverResidual handoffResidual
  ring

theorem Window.external_error (row : Window) (siteRadius receiverRadius handoffRadius : ℚ)
    (site : |row.siteResidual| ≤ siteRadius) (receiver : |row.receiverResidual| ≤ receiverRadius)
    (handoff : |row.handoffResidual| ≤ handoffRadius) :
    |row.externalResidual| ≤ siteRadius + receiverRadius + handoffRadius := by
  rw [row.external_residual_eq]
  calc
    _ ≤ |row.siteResidual + row.receiverResidual| + |row.handoffResidual| :=
      by simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (row.siteResidual + row.receiverResidual) 0 row.handoffResidual
    _ ≤ (|row.siteResidual| + |row.receiverResidual|) + |row.handoffResidual| :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤ _ := add_le_add (add_le_add site receiver) handoff

theorem Window.handoff_shared_offset (row : Window) (offset : ℚ) :
    ({row with
      dewatering := row.dewatering + offset
      receivedDewatering := row.receivedDewatering + offset} : Window).handoffResidual =
    row.handoffResidual := by
  unfold handoffResidual
  dsimp
  ring

/-- A drainage change can also reflect other inflow, storage and residuals. -/
theorem Pair.drainage_delta_eq (pair : Pair) :
    (pair.changed.receiverOut - pair.baseline.receiverOut) -
        (pair.changed.dewatering - pair.baseline.dewatering) =
      (pair.changed.receiverOtherIn - pair.baseline.receiverOtherIn) -
        (pair.changed.receiverStorageChange - pair.baseline.receiverStorageChange) +
        (pair.changed.handoffResidual - pair.baseline.handoffResidual) -
        (pair.changed.receiverResidual - pair.baseline.receiverResidual) := by
  unfold Window.handoffResidual Window.receiverResidual
  ring

#print axioms check_accepts
#print axioms Window.external_residual_eq
#print axioms Window.external_error
#print axioms Window.handoff_shared_offset
#print axioms Pair.drainage_delta_eq

end GeoLean.Coupling.ExtractionDewatering
