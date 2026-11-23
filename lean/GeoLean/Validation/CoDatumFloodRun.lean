import GeoLean.Validation.CoDatumFloodPlan

/-! Match the independently measured hydraulic run to the exact
prospective survey. The verifier authenticates the original observer
receipt and the selected acquisition clock. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)

structure RunIdentity where
  implementation : SourceIndex
  environment : SourceIndex
  inputs : SourceIndex
  workload : SourceIndex
  observerReceipt : SourceIndex
  output : SourceIndex
  deriving DecidableEq

structure RunRecord where
  scope : SurveyScope
  plan : SourceIndex
  identity : RunIdentity
  startedAt : ℕ
  finishedAt : ℕ

private def runIdentity? (value : Value) : Option RunIdentity := do
  let fields ← Fields.object? ["implementation", "environment", "inputs", "workload", "observer_receipt", "output"] value
  return ⟨← ref? fields "implementation", ← ref? fields "environment", ← ref? fields "inputs",
    ← ref? fields "workload", ← ref? fields "observer_receipt", ← ref? fields "output"⟩

def decodeRun (value : Value) : Option RunRecord := do
  let fields ← Fields.object? ["format", "scope", "plan", "identity", "started_at", "finished_at"] value
  Fields.literal? "geolean-codatum-flood-measured-run/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← ref? fields "plan",
    ← Fields.field? fields "identity" >>= runIdentity?, ← Fields.field? fields "started_at" >>= second?,
    ← Fields.field? fields "finished_at" >>= second?⟩

structure RunSelection where
  original : SourceIndex
  identity : RunIdentity
  startedAt : ℕ
  finishedAt : ℕ

structure CheckedRun {selected : PlanSelection} {planBytes : Document} {limits : Limits}
    (plan : CheckedPlan selected planBytes limits) (selectedRun : RunSelection) (original : Document) where
  decoded : Decoded decodeRun original limits
  exact_original : original.Binds selectedRun.original
  same_plan : decoded.val.plan = selected.original ∧ decoded.val.scope = plan.decoded.val.scope
  same_run : decoded.val.identity = selectedRun.identity ∧ decoded.val.startedAt = selectedRun.startedAt ∧
    decoded.val.finishedAt = selectedRun.finishedAt
  prospective : selected.adoptedAt < selectedRun.startedAt ∧ selectedRun.startedAt ≤ selectedRun.finishedAt
  distinct_output : selectedRun.identity.output.digest ≠ selectedRun.original.digest

inductive RunFailure
  | runMismatch
  | runRejected
  | planMismatch
  | observationMismatch
  | custodyRejected
  | outputAlias
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : RunFailure) :
    Except RunFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def checkRun {selected planBytes limits} (plan : CheckedPlan selected planBytes limits)
    (selectedRun : RunSelection) (original : Document) :
    Except RunFailure (CheckedRun plan selectedRun original) := do
  let bound ← require (original.Binds selectedRun.original) .runMismatch
  let decoded ← (match exact : Fields.decodeBytes decodeRun original.contents limits with
    | none => .error .runRejected
    | some run => .ok ⟨run, exact⟩ : Except RunFailure (Decoded decodeRun original limits))
  let context ← require (decoded.val.plan = selected.original ∧ decoded.val.scope = plan.decoded.val.scope) .planMismatch
  let captured ← require (decoded.val.identity = selectedRun.identity ∧ decoded.val.startedAt = selectedRun.startedAt ∧
    decoded.val.finishedAt = selectedRun.finishedAt) .observationMismatch
  let order ← require (selected.adoptedAt < selectedRun.startedAt ∧ selectedRun.startedAt ≤ selectedRun.finishedAt)
    .custodyRejected
  let distinct ← require (selectedRun.identity.output.digest ≠ selectedRun.original.digest) .outputAlias
  return ⟨decoded, bound.down, context.down, captured.down, order.down, distinct.down⟩

theorem CheckedRun.original_clock {selected planBytes limits} {plan : CheckedPlan selected planBytes limits}
    {selectedRun original} (checked : CheckedRun plan selectedRun original) :
    plan.decoded.val.adoptedAt < checked.decoded.val.startedAt ∧
      checked.decoded.val.startedAt ≤ checked.decoded.val.finishedAt := by
  rw [plan.same_selection.2.1, checked.same_run.2.1, checked.same_run.2.2]
  exact checked.prospective

#print axioms CheckedRun.original_clock

end GeoLean.Validation.CoDatumFloodObservation
