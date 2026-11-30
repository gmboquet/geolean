import GeoLean.Dynamics.ForcedMultirateHistory
import GeoLean.Dynamics.RegisteredAffineReference

/-! Bind the registered PP10 producer and independent Taylor reference to the
same original affine source and the tolerance in the selected execution
protocol. The producer's own nominal forcing has zero radius. This proof
does not supply the upstream FEM forcing enclosure or execution attestation. -/
namespace GeoLean.Dynamics.RegisteredAffineProducer

open GeoLean.Wire GeoLean.Wire.Fields
open ForcedMultirateHistory

structure Pins where
  execution : String
  reference : RegisteredAffineReference.Pins
  producerModel : String

private def producerHistory (pins : Pins) (source producer : Value) : Option Value := do
  let _ ← RegisteredAffineReference.decodeSource source
  let .object sourceFields := source | none
  let .object model ← field? sourceFields "model" | none
  let .object fast ← field? model "fast" | none
  let nominal ← field? fast "offset"
  let .object output := producer | none
  literal? pins.reference.source (← field? output "source_digest")
  ProducerWitnessSource.decodeNotEstablished (← field? output "not_established")
  let .object witness ← field? output "dynamics_witness" | none
  literal? pins.producerModel (← field? witness "model_digest")
  ProducerWitnessSource.rationalLiteral? 0 (← field? witness "initial_error")
  let .array stages ← field? witness "stages" | none
  let enclosures ← stages.mapM fun stage => do
    let .object fields := stage | none
    ProducerWitnessSource.rationalLiteral? 0 (← field? fields "roundoff_bound")
    let id ← field? fields "stage_digest"
    return Value.object [
      ("stage_digest", id), ("exchange_lag", .string "3/128"), ("lower", nominal), ("upper", nominal)]
  let forcing := Value.object [
    ("format", .string "scicert-e2e-forcing-enclosure/0.1"),
    ("source_digest", .string pins.reference.source),
    ("component", .string "fast"), ("stages", .array enclosures)]
  -- This Value is a local input to the shared trajectory checker. None of its
  -- synthesized fields are presented as an original forcing publication.
  return .object [
    ("format", .string "scicert-forced-multirate-history/0.1"),
    ("history_digest", .string ""), ("source", source), ("producer_output", producer),
    ("forcing_enclosure", forcing), ("output_tolerance", .string "1/50")]

structure ProducerCheck where
  original : OriginalHistory
  steps : List TraceStep
  result : Result
  trace : original.replayTrace = some (steps, result)

def decodeProducer (pins : Pins) (source producer : Value) : Option OriginalHistory := do
  let document ← producerHistory pins source producer
  decodeOriginalHistory 4096 16384 document

def replayProducer (pins : Pins) (source producer : Value) : Option ProducerCheck := do
  let original ← decodeProducer pins source producer
  match recorded : original.replayTrace with
  | some (steps, result) => some ⟨original, steps, result, recorded⟩
  | none => none

theorem ProducerCheck.stage_chain (checked : ProducerCheck) :
    checked.original.history.chain = some checked.steps :=
  (History.trace_view (OriginalHistory.replayTrace_checked checked.trace)).2.1

structure Tolerances where
  field : ℚ
  observation : ℚ
  referenceTail : ℚ

def decodeTolerances (executionPin : String) (execution : Value) : Option Tolerances := do
  let .object fields := execution | none
  literal? "scicert-e2e-geoscience-protocol/0.1" (← field? fields "format")
  literal? "e2e-geoscience/v1" (← field? fields "case_id")
  let identity ← (field? fields "identity").bind (object? ["algorithm","digest"])
  literal? "scicert-canonical-json-sha256-domain" (← field? identity "algorithm")
  literal? executionPin (← field? identity "digest")
  let .object targets ← field? fields "targets" | none
  let wiring ← (field? targets "affine_wiring_only").bind (object? [
    "comparison_policy", "producer_reference_field_absolute_error",
    "producer_reference_observation_absolute_error", "reference_series_truncation_bound_strictly_below"])
  let read (key : String) := (field? wiring key).bind (rational? 4096)
  let field ← read "producer_reference_field_absolute_error"
  let observation ← read "producer_reference_observation_absolute_error"
  let referenceTail ← read "reference_series_truncation_bound_strictly_below"
  guard (0 < field ∧ 0 < observation ∧ 0 < referenceTail)
  some ⟨field, observation, referenceTail⟩

structure Discrepancy where
  time : ℚ
  field : ℚ
  observation : ℚ

private def differences (producer : ProducerCheck) (reference : RegisteredAffineReference.Checked) :
    Option (List Discrepancy) :=
  producer.result.fields.mapM fun (time, point) => do
    let state ← reference.states.find? (fun row => row.time == time)
    let maps := producer.original.history.maps
    let referencePoint : Point := ⟨state.slow, state.fast⟩
    return ⟨time, max |point.slow - state.slow| |point.fast - state.fast|,
      max |maps.1.at point - maps.1.at referencePoint| |maps.2.at point - maps.2.at referencePoint|⟩

def Within (limits : Tolerances) (rows : List Discrepancy)
    (states : List RegisteredAffineReference.State) : Prop :=
  (∀ row ∈ rows, row.field ≤ limits.field ∧ row.observation ≤ limits.observation) ∧
    ∀ row ∈ states, row.tail < limits.referenceTail

instance (limits : Tolerances) (rows : List Discrepancy)
    (states : List RegisteredAffineReference.State) : Decidable (Within limits rows states) := by
  unfold Within
  infer_instance

structure Comparison where
  limits : Tolerances
  producer : ProducerCheck
  reference : RegisteredAffineReference.Checked
  differences : List Discrepancy
  computed : RegisteredAffineProducer.differences producer reference = some differences
  within : Within limits differences reference.states

def replay (pins : Pins) (execution source producer reference : Value) : Option Comparison := do
  let limits ← decodeTolerances pins.execution execution
  let produced ← replayProducer pins source producer
  let compared ← RegisteredAffineReference.replayValues pins.reference source reference
  let computed := differences produced compared
  if existsRows : computed.isSome then
    let rows := computed.get existsRows
    if within : Within limits rows compared.states then
      return ⟨limits, produced, compared, rows, Option.eq_some_of_isSome existsRows, within⟩
    else none
  else none

def FromOriginal (pins : Pins) (execution source producer reference : List UInt8)
    (compared : Comparison) : Prop :=
  ∃ e a p r,
    Grammar.ByteDocument execution e ∧ Grammar.ByteDocument source a ∧
      Grammar.ByteDocument producer p ∧ Grammar.ByteDocument reference r ∧
      replay pins e a p r = some compared

theorem original_comparison {pins : Pins} {execution source producer reference : List UInt8}
    {e a p r : Value} {compared : Comparison}
    (executionDocument : Grammar.ByteDocument execution e)
    (sourceDocument : Grammar.ByteDocument source a)
    (producerDocument : Grammar.ByteDocument producer p)
    (referenceDocument : Grammar.ByteDocument reference r)
    (checked : replay pins e a p r = some compared) :
    FromOriginal pins execution source producer reference compared :=
  ⟨e, a, p, r, executionDocument, sourceDocument, producerDocument, referenceDocument, checked⟩

theorem Comparison.compared_readout_bounds (compared : Comparison) {row : Discrepancy}
    (member : row ∈ compared.differences) :
    row.field ≤ compared.limits.field ∧ row.observation ≤ compared.limits.observation :=
  compared.within.1 row member

#print axioms ProducerCheck.stage_chain
#print axioms original_comparison
#print axioms Comparison.compared_readout_bounds

end GeoLean.Dynamics.RegisteredAffineProducer
