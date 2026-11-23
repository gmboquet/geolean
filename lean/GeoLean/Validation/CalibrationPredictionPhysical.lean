import GeoLean.Validation.CalibrationPredictionOriginals
import GeoLean.Validation.CalibratedPredictionRisk
import GeoLean.Validation.DiscrepancyTransferSource

/-! Bind the physical discrepancy supplied to the calibrated prediction
to a separately selected original transfer on the same candidate. -/
namespace GeoLean.Validation.CalibrationPredictionPhysical

open GeoLean.General (SourceIndex)
open GeoLean.Wire (Limits)
open CalibrationPredictionOriginals (Study)
open CalibratedPredictionRisk (Budget)
open DiscrepancyScope (Profile)
open DiscrepancyApplication (Application)

structure Selection where
  request : SourceIndex
  report : SourceIndex
  quantity : DiscrepancyScope.Quantity
  target : Profile
  deriving DecidableEq

structure Inputs where
  originals : DiscrepancyTransferSource.Originals
  pins : DiscrepancyTransferSource.Pins
  approved : DiscrepancyTransferRequest.Request
  limits : Limits
  bits : ℕ

def Selection.Matches (selected : Selection) (study : Study) (inputs : Inputs) : Prop :=
  inputs.pins.request = selected.request ∧ inputs.pins.report = selected.report ∧
    inputs.approved.candidate = study.selection.identity.candidate ∧ inputs.approved.quantity = selected.quantity ∧
    inputs.approved.target = selected.target

instance (selected : Selection) (study : Study) (inputs : Inputs) : Decidable (selected.Matches study inputs) := by
  unfold Selection.Matches
  infer_instance

structure Certificate (selected : Selection) (study : Study) (budget : Budget) (inputs : Inputs) where
  scope : selected.Matches study inputs
  original : DiscrepancyTransferSource.Certificate inputs.originals inputs.pins inputs.approved inputs.limits inputs.bits
  exact_radius : budget.physical = original.report.val.result.upper

inductive Failure
  | selectionMismatch
  | transferRejected (reason : DiscrepancyTransferSource.Failure)
  | radiusMismatch
  deriving DecidableEq, Repr

def replay (selected : Selection) (study : Study) (budget : Budget) (inputs : Inputs) :
    Except Failure (Certificate selected study budget inputs) := do
  if scope : selected.Matches study inputs then
    let original ← (DiscrepancyTransferSource.replay inputs.originals inputs.pins inputs.approved inputs.limits
      inputs.bits).mapError .transferRejected
    if exact : budget.physical = original.report.val.result.upper then
      pure ⟨scope, original, exact⟩
    else throw .radiusMismatch
  else throw .selectionMismatch

theorem Certificate.correction_bounded {selected study budget inputs}
    (checked : Certificate selected study budget inputs) (application : Application)
    (premises : ∀ channel original, inputs.approved.bundle.atChannel channel = some original →
      application.Confirms channel original) :
    |application.discrepancy selected.target| ≤ (budget.physical : ℝ) := by
  rw [← checked.scope.2.2.2.2, checked.exact_radius]
  exact checked.original.conditional_target_bound application premises

theorem Certificate.physical_premise {selected study budget inputs} {Ω : Type*}
    (checked : Certificate selected study budget inputs) (interpretation : Ω → Application)
    (correction : Ω → ℝ) (exactCorrection : ∀ sample, correction sample = (interpretation sample).discrepancy selected.target)
    (premises : ∀ sample channel original, inputs.approved.bundle.atChannel channel = some original →
      (interpretation sample).Confirms channel original) :
    ∀ sample, |correction sample| ≤ (budget.physical : ℝ) := by
  intro sample
  rw [exactCorrection sample]
  exact checked.correction_bounded (interpretation sample) (premises sample)

#print axioms Certificate.correction_bounded
#print axioms Certificate.physical_premise

end GeoLean.Validation.CalibrationPredictionPhysical
