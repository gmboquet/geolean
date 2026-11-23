import GeoLean.Validation.CoDatumFloodRisk

/-! Reopen the exact measured producer output for the same adopted
instant, coordinate system, support, units, and depth/extent targets. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)
open SharedSystematicConsistency (Band)

structure PredictedDepth where
  cell : String
  band : Band
  deriving DecidableEq

structure Prediction where
  scope : SurveyScope
  plan : SourceIndex
  inputs : SourceIndex
  depth : List PredictedDepth
  extent : Band

private def depth? (value : Value) : Option PredictedDepth := do
  let fields ← Fields.object? ["cell", "mean_depth_m"] value
  let .string cell ← Fields.field? fields "cell" | none
  return ⟨cell, ← Fields.field? fields "mean_depth_m" >>= SharedBiasOriginals.band? 256⟩

def decodePrediction (value : Value) : Option Prediction := do
  let fields ← Fields.object? ["format", "scope", "plan", "inputs", "depth", "inundated_area_m2"] value
  Fields.literal? "geolean-codatum-flood-prediction/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← ref? fields "plan", ← ref? fields "inputs",
    ← Fields.field? fields "depth" >>= Fields.array? depth?,
    ← Fields.field? fields "inundated_area_m2" >>= SharedBiasOriginals.band? 256⟩

def Prediction.Valid (predicted : Prediction) (plan : SurveyPlan) : Prop :=
  (predicted.depth.map PredictedDepth.cell).Nodup ∧
    List.Perm (predicted.depth.map PredictedDepth.cell) ((plan.cells.filter Cell.compareDepth).map Cell.name) ∧
      0 ≤ predicted.extent.1 ∧ predicted.extent.1 ≤ predicted.extent.2 ∧
        predicted.extent.2 ≤ (plan.cells.map Cell.area).sum ∧
          ∀ row ∈ predicted.depth, 0 ≤ row.band.1 ∧ row.band.1 ≤ row.band.2

instance (predicted : Prediction) (plan : SurveyPlan) : Decidable (predicted.Valid plan) := by
  unfold Prediction.Valid
  infer_instance

structure CheckedPrediction {selected : PlanSelection} {planBytes : Document} {limits : Limits}
    {plan : CheckedPlan selected planBytes limits} {selectedRun : RunSelection} {runBytes : Document}
    (run : CheckedRun plan selectedRun runBytes) (original : Document) where
  decoded : Decoded decodePrediction original limits
  exact_original : original.Binds selectedRun.identity.output
  run_context : decoded.val.scope = selected.scope ∧ decoded.val.plan = selected.original ∧
    decoded.val.inputs = selectedRun.identity.inputs
  targets : decoded.val.Valid plan.decoded.val

inductive PredictionFailure
  | originalMismatch
  | outputRejected
  | runMismatch
  | targetMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : PredictionFailure) :
    Except PredictionFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def checkPrediction {selected planBytes limits} {plan : CheckedPlan selected planBytes limits}
    {selectedRun runBytes} (run : CheckedRun plan selectedRun runBytes) (original : Document) :
    Except PredictionFailure (CheckedPrediction run original) := do
  let bound ← require (original.Binds selectedRun.identity.output) .originalMismatch
  let decoded ← (match exact : Fields.decodeBytes decodePrediction original.contents limits with
    | none => .error .outputRejected
    | some found => .ok ⟨found, exact⟩ : Except PredictionFailure (Decoded decodePrediction original limits))
  let context ← require (decoded.val.scope = selected.scope ∧ decoded.val.plan = selected.original ∧
    decoded.val.inputs = selectedRun.identity.inputs) .runMismatch
  let targets ← require (decoded.val.Valid plan.decoded.val) .targetMismatch
  return ⟨decoded, bound.down, context.down, targets.down⟩

theorem CheckedPrediction.measured_output {selected planBytes limits}
    {plan : CheckedPlan selected planBytes limits} {selectedRun runBytes}
    {run : CheckedRun plan selectedRun runBytes} {original} (checked : CheckedPrediction run original) :
    original.Binds run.decoded.val.identity.output ∧ checked.decoded.val.scope = run.decoded.val.scope := by
  constructor
  · rw [run.same_run.1]
    exact checked.exact_original
  · exact checked.run_context.1.trans (run.same_plan.2.trans plan.same_selection.1).symm

#print axioms CheckedPrediction.measured_output

end GeoLean.Validation.CoDatumFloodObservation
