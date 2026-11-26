import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Applicability of the external R03 wet/dry producer witness. The verifier
supplies independently authenticated digests. This checker reopens the four
original documents and proves that the stated observation and witness apply to
one adopted run. Signatures, actual execution and physical error remain premises. -/
namespace GeoLean.Foundation.HydraulicWitnessApplicability

open GeoLean.Wire GeoLean.Wire.Fields

structure Original where
  contents : List UInt8
  measuredDigest : String

structure Originals where
  protocol : Original
  endpoint : Original
  observation : Original
  witness : Original

structure Inputs where
  model : String
  mesh : String
  structures : String
  boundary : String
  forcing : String
  deriving DecidableEq

def Inputs.digests (inputs : Inputs) : List String :=
  [inputs.model, inputs.mesh, inputs.structures, inputs.boundary, inputs.forcing]

structure Scope where
  frame : String
  verticalDatum : String
  timeEpoch : String
  start : ℚ
  finish : ℚ
  deriving DecidableEq

structure Context where
  scope : Scope
  wetDepth : ℚ
  waterTolerance : ℚ
  sedimentTolerance : ℚ
  deriving DecidableEq

structure Producer where
  issuer : String
  entry : String
  source : String
  environment : String
  deriving DecidableEq

structure Protocol where
  runId : String
  hostId : String
  registered : Nat
  producer : Producer
  observer : String
  workload : String
  inputs : Inputs
  context : Context

structure Endpoint where
  model : String
  mesh : String
  witness : String
  context : Context

structure Observation where
  protocol : String
  runId : String
  hostId : String
  endpoint : String
  workload : String
  inputs : Inputs
  witness : String
  implementation : String
  workloadReport : String
  workloadInput : String
  workloadBytes : Nat
  solverError : String
  started : Nat
  readStarted : Nat
  readFinished : Nat
  finished : Nat

structure Witness where
  model : String
  mesh : String
  scope : Scope

structure Selection where
  protocol : String
  endpoint : String
  observation : String
  witness : String
  producer : Producer
  observer : String
  implementation : String
  workloadInput : String
  workloadBytes : Nat

private abbrev Object := List (String × Value)

private def label? : Value → Option String
  | .string value => if value.toList.any (fun c => !whitespace c) then some value else none
  | _ => none

private def digest? : Value → Option String
  | .string value => if Graph.digestSyntax value then some value else none
  | _ => none

private def labelField? (fields : Object) (name : String) :=
  field? fields name >>= label?

private def digestField? (fields : Object) (name : String) :=
  field? fields name >>= digest?

private def second? (fields : Object) (name : String) :=
  field? fields name >>= natural? (2 ^ 96 - 1)

private def number? := Fields.rational? 96

private def decodeScope (value : Value) : Option Scope := do
  let fields ← object? ["frame", "vertical_datum", "time_epoch", "window_s"] value
  let [start, finish] ← field? fields "window_s" >>= array? number? | none
  guard (start < finish)
  return ⟨← labelField? fields "frame", ← labelField? fields "vertical_datum",
    ← labelField? fields "time_epoch", start, finish⟩

private def decodeContext (fields : Object) : Option Context := do
  let scope ← field? fields "scope" >>= decodeScope
  let wetDepth ← field? fields "wet_depth_m" >>= number?
  let tolerances ← field? fields "budget_tolerances" >>= object? ["water_m3", "sediment_kg"]
  let water ← field? tolerances "water_m3" >>= number?
  let sediment ← field? tolerances "sediment_kg" >>= number?
  guard (0 < wetDepth ∧ 0 ≤ water ∧ 0 ≤ sediment)
  return ⟨scope, wetDepth, water, sediment⟩

private def decodeInputs (value : Value) : Option Inputs := do
  let fields ← object? ["model", "mesh", "structures", "boundary", "forcing"] value
  return ⟨← digestField? fields "model", ← digestField? fields "mesh",
    ← digestField? fields "structures", ← digestField? fields "boundary", ← digestField? fields "forcing"⟩

private def decodeProducer (value : Value) : Option Producer := do
  let fields ← object? ["issuer", "entry", "source", "environment"] value
  return ⟨← labelField? fields "issuer", ← labelField? fields "entry",
    ← digestField? fields "source", ← digestField? fields "environment"⟩

private def contextKeys := ["scope", "wet_depth_m", "budget_tolerances"]

def decodeProtocol (value : Value) : Option Protocol := do
  let fields ← object? (["format", "run_id", "host_id", "registered_at", "producer", "observer",
    "workload_protocol_sha256", "inputs"] ++ contextKeys) value
  literal? "scicert-flood-wet-dry-run-protocol/1" (← field? fields "format")
  return ⟨← labelField? fields "run_id", ← labelField? fields "host_id", ← second? fields "registered_at",
    ← field? fields "producer" >>= decodeProducer, ← labelField? fields "observer",
    ← digestField? fields "workload_protocol_sha256", ← field? fields "inputs" >>= decodeInputs,
    ← decodeContext fields⟩

def decodeEndpoint (value : Value) : Option Endpoint := do
  let fields ← object? (["format", "model", "mesh", "witness"] ++ contextKeys) value
  literal? "scicert-flood-wet-dry-endpoints-request/1" (← field? fields "format")
  return ⟨← digestField? fields "model", ← digestField? fields "mesh", ← digestField? fields "witness",
    ← decodeContext fields⟩

def decodeObservation (value : Value) : Option Observation := do
  let fields ← object? ["format", "protocol_sha256", "run_id", "host_id", "endpoint_request_sha256",
    "workload_protocol_sha256", "inputs", "witness_sha256", "implementation_sha256", "workload_report_sha256",
    "workload_input_sha256", "workload_input_bytes", "solver_error_sha256", "started_at", "read_started_at",
    "read_finished_at", "finished_at"] value
  literal? "scicert-flood-wet-dry-run-observer/1" (← field? fields "format")
  let bytes ← field? fields "workload_input_bytes" >>= natural? (2 ^ 96 - 1)
  guard (0 < bytes)
  return ⟨← digestField? fields "protocol_sha256", ← labelField? fields "run_id", ← labelField? fields "host_id",
    ← digestField? fields "endpoint_request_sha256", ← digestField? fields "workload_protocol_sha256",
    ← field? fields "inputs" >>= decodeInputs, ← digestField? fields "witness_sha256",
    ← digestField? fields "implementation_sha256", ← digestField? fields "workload_report_sha256",
    ← digestField? fields "workload_input_sha256", bytes, ← digestField? fields "solver_error_sha256",
    ← second? fields "started_at", ← second? fields "read_started_at",
    ← second? fields "read_finished_at", ← second? fields "finished_at"⟩

def decodeWitness (value : Value) : Option Witness := do
  let fields ← object? ["format", "model", "mesh", "scope", "cells", "boundary_fluxes", "temporal"] value
  literal? "scicert-flood-wet-dry-endpoints-witness/2" (← field? fields "format")
  return ⟨← digestField? fields "model", ← digestField? fields "mesh", ← field? fields "scope" >>= decodeScope⟩

abbrev Decoded {α : Type} (decode : Value → Option α) (original : Original) (limits : Limits) :=
  {result : α // decodeBytes decode original.contents limits = some result}

theorem Decoded.original_bytes {α : Type} {decode : Value → Option α} {original : Original} {limits : Limits}
    (decoded : Decoded decode original limits) :
    ∃ value, Grammar.ByteDocument original.contents value ∧ Grammar.Admissible limits original.contents value ∧
      decode value = some decoded.val :=
  decodeBytes_sound decoded.property

structure Checked (selected : Selection) (originals : Originals) (limits : Limits) where
  protocol : Decoded decodeProtocol originals.protocol limits
  endpoint : Decoded decodeEndpoint originals.endpoint limits
  observation : Decoded decodeObservation originals.observation limits
  witness : Decoded decodeWitness originals.witness limits
  exact_originals :
    originals.protocol.measuredDigest = selected.protocol ∧ originals.endpoint.measuredDigest = selected.endpoint ∧
    originals.observation.measuredDigest = selected.observation ∧ originals.witness.measuredDigest = selected.witness
  producer_exact : protocol.val.producer = selected.producer ∧ protocol.val.observer = selected.observer ∧
    protocol.val.producer.issuer ≠ protocol.val.observer
  request_exact : endpoint.val.model = protocol.val.inputs.model ∧ endpoint.val.mesh = protocol.val.inputs.mesh ∧
    endpoint.val.context = protocol.val.context ∧ endpoint.val.witness = selected.witness
  observation_exact : observation.val.protocol = selected.protocol ∧ observation.val.endpoint = selected.endpoint ∧
    observation.val.runId = protocol.val.runId ∧ observation.val.hostId = protocol.val.hostId ∧
    observation.val.workload = protocol.val.workload ∧ observation.val.witness = selected.witness ∧
    observation.val.implementation = selected.implementation ∧
    observation.val.workloadInput = selected.workloadInput ∧ observation.val.workloadBytes = selected.workloadBytes
  inputs_exact : observation.val.inputs = protocol.val.inputs
  prospective : protocol.val.registered < observation.val.started ∧
    observation.val.started ≤ observation.val.readStarted ∧ observation.val.readStarted ≤ observation.val.readFinished ∧
    observation.val.readFinished ≤ observation.val.finished
  witness_exact : witness.val.model = endpoint.val.model ∧ witness.val.mesh = endpoint.val.mesh ∧
    witness.val.scope = endpoint.val.context.scope
  output_distinct : selected.witness ∉ protocol.val.inputs.digests

inductive Failure where
  | originalMismatch | protocolRejected | endpointRejected | observationRejected | witnessRejected
  | producerMismatch | endpointMismatch | observationMismatch | inputsMismatch | chronologyMismatch
  | witnessMismatch | outputAlias
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : Failure) :
    Except Failure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def readOriginal {α : Type} (decode : Value → Option α) (original : Original) (limits : Limits)
    (failure : Failure) : Except Failure (Decoded decode original limits) :=
  match exact : decodeBytes decode original.contents limits with
  | none => .error failure
  | some result => .ok ⟨result, exact⟩

/-- Establish original identity and selected-run correspondence before
providing a witness to the separate numerical verification layer. -/
def check (selected : Selection) (originals : Originals) (limits : Limits) :
    Except Failure (Checked selected originals limits) := do
  let pins ← require (originals.protocol.measuredDigest = selected.protocol ∧
    originals.endpoint.measuredDigest = selected.endpoint ∧ originals.observation.measuredDigest = selected.observation ∧
    originals.witness.measuredDigest = selected.witness) .originalMismatch
  let protocol ← readOriginal decodeProtocol originals.protocol limits .protocolRejected
  let endpoint ← readOriginal decodeEndpoint originals.endpoint limits .endpointRejected
  let observation ← readOriginal decodeObservation originals.observation limits .observationRejected
  let witness ← readOriginal decodeWitness originals.witness limits .witnessRejected
  let producer ← require (protocol.val.producer = selected.producer ∧ protocol.val.observer = selected.observer ∧
    protocol.val.producer.issuer ≠ protocol.val.observer) .producerMismatch
  let request ← require (endpoint.val.model = protocol.val.inputs.model ∧ endpoint.val.mesh = protocol.val.inputs.mesh ∧
    endpoint.val.context = protocol.val.context ∧ endpoint.val.witness = selected.witness) .endpointMismatch
  let statement ← require (observation.val.protocol = selected.protocol ∧ observation.val.endpoint = selected.endpoint ∧
    observation.val.runId = protocol.val.runId ∧ observation.val.hostId = protocol.val.hostId ∧
    observation.val.workload = protocol.val.workload ∧ observation.val.witness = selected.witness ∧
    observation.val.implementation = selected.implementation ∧ observation.val.workloadInput = selected.workloadInput ∧
    observation.val.workloadBytes = selected.workloadBytes) .observationMismatch
  let inputs ← require (observation.val.inputs = protocol.val.inputs) .inputsMismatch
  let order ← require (protocol.val.registered < observation.val.started ∧
    observation.val.started ≤ observation.val.readStarted ∧ observation.val.readStarted ≤ observation.val.readFinished ∧
    observation.val.readFinished ≤ observation.val.finished) .chronologyMismatch
  let scope ← require (witness.val.model = endpoint.val.model ∧ witness.val.mesh = endpoint.val.mesh ∧
    witness.val.scope = endpoint.val.context.scope) .witnessMismatch
  let output ← require (selected.witness ∉ protocol.val.inputs.digests) .outputAlias
  return ⟨protocol, endpoint, observation, witness, pins.down, producer.down, request.down, statement.down,
    inputs.down, order.down, scope.down, output.down⟩

theorem Checked.applies_to_endpoint {selected originals limits} (checked : Checked selected originals limits) :
    checked.observation.val.inputs = checked.protocol.val.inputs ∧
    checked.witness.val.model = checked.observation.val.inputs.model ∧
    checked.witness.val.mesh = checked.observation.val.inputs.mesh ∧
    checked.witness.val.scope = checked.protocol.val.context.scope ∧
    checked.observation.val.witness = checked.endpoint.val.witness ∧
    checked.endpoint.val.witness = originals.witness.measuredDigest := by
  refine ⟨checked.inputs_exact, ?_, ?_, ?_, ?_, ?_⟩
  · rw [checked.inputs_exact, checked.witness_exact.1, checked.request_exact.1]
  · rw [checked.inputs_exact, checked.witness_exact.2.1, checked.request_exact.2.1]
  · rw [checked.witness_exact.2.2, checked.request_exact.2.2.1]
  · rw [checked.observation_exact.2.2.2.2.2.1, checked.request_exact.2.2.2]
  · rw [checked.exact_originals.2.2.2, checked.request_exact.2.2.2]

theorem Checked.observed_read_is_prospective {selected originals limits} (checked : Checked selected originals limits) :
    checked.protocol.val.registered < checked.observation.val.readStarted ∧
    checked.observation.val.readStarted ≤ checked.observation.val.readFinished ∧
    checked.observation.val.readFinished ≤ checked.observation.val.finished :=
  ⟨lt_of_lt_of_le checked.prospective.1 checked.prospective.2.1,
    checked.prospective.2.2.1, checked.prospective.2.2.2⟩

structure R03PreparedRequest where
  baselineProtocol : String
  registered : Nat
  model : String
  mesh : String
  equations : String
  targetMap : String
  scope : Scope

/-- Read the prospective R03 request carrying an exact baseline protocol pin.
The host authenticates the request, contracts, charter and formal obligations. -/
def decodeR03PreparedRequest (value : Value) : Option R03PreparedRequest := do
  let fields ← object? ["format", "task_id", "phase", "status", "case_id", "regime_cell", "owner",
    "registered_at", "baseline_protocol_sha256", "formal_contract_sha256", "pilot_contract_sha256",
    "charter_sha256", "registered_model", "formal_obligations"] value
  literal? "scicert-formal-proof-request/1" (← field? fields "format")
  literal? "PROOF-REQUEST-PILOT-FLOODING-R03" (← field? fields "task_id")
  literal? "prepare" (← field? fields "phase")
  literal? "PREPARED_SOURCE_SCOPE" (← field? fields "status")
  literal? "FLOODING" (← field? fields "case_id")
  literal? "wet_dry_shocks_structures_and_sediment" (← field? fields "regime_cell")
  literal? "PP02 with method owners" (← field? fields "owner")
  for key in ["formal_contract_sha256", "pilot_contract_sha256", "charter_sha256"] do
    let _ ← digestField? fields key
  let model ← field? fields "registered_model" >>= object?
    ["model_sha256", "mesh_sha256", "equations_sha256", "target_map_sha256", "scope"]
  return ⟨← digestField? fields "baseline_protocol_sha256", ← second? fields "registered_at",
    ← digestField? model "model_sha256", ← digestField? model "mesh_sha256",
    ← digestField? model "equations_sha256", ← digestField? model "target_map_sha256",
    ← field? model "scope" >>= decodeScope⟩

structure R03PreparedBaseline (selectedRequest : String) (request baseline : Original) (limits : Limits) where
  requestValue : Decoded decodeR03PreparedRequest request limits
  protocol : Decoded decodeProtocol baseline limits
  request_exact : request.measuredDigest = selectedRequest
  baseline_exact : requestValue.val.baselineProtocol = baseline.measuredDigest
  context_exact : requestValue.val.registered = protocol.val.registered ∧
    requestValue.val.model = protocol.val.inputs.model ∧ requestValue.val.mesh = protocol.val.inputs.mesh ∧
    requestValue.val.scope = protocol.val.context.scope

/-- Bind the prepared request to the measured original protocol before the
run and witness checks. Original digests come from the independent selector. -/
def bindR03PreparedBaseline? (selectedRequest : String) (request baseline : Original) (limits : Limits) :
    Option (R03PreparedBaseline selectedRequest request baseline limits) := do
  let req ← (readOriginal decodeR03PreparedRequest request limits .endpointRejected).toOption
  let protocol ← (readOriginal decodeProtocol baseline limits .protocolRejected).toOption
  if exactPins : request.measuredDigest = selectedRequest ∧ req.val.baselineProtocol = baseline.measuredDigest ∧
      req.val.registered = protocol.val.registered ∧ req.val.model = protocol.val.inputs.model ∧
      req.val.mesh = protocol.val.inputs.mesh ∧ req.val.scope = protocol.val.context.scope then
    some ⟨req, protocol, exactPins.1, exactPins.2.1, exactPins.2.2⟩
  else none

/-- The later checked run uses the same original protocol, model and
support as the prospective request. -/
theorem R03PreparedBaseline.applies_to_checked_run {selectedRequest request selected originals limits}
    (binding : R03PreparedBaseline selectedRequest request originals.protocol limits)
    (checked : Checked selected originals limits) :
    binding.requestValue.val.baselineProtocol = selected.protocol ∧
      binding.requestValue.val.registered = checked.protocol.val.registered ∧
      binding.requestValue.val.model = checked.endpoint.val.model ∧
      binding.requestValue.val.mesh = checked.endpoint.val.mesh ∧
      binding.requestValue.val.scope = checked.witness.val.scope := by
  have same := Option.some.inj (binding.protocol.property.symm.trans checked.protocol.property)
  have context := binding.context_exact
  rw [same] at context
  exact ⟨binding.baseline_exact.trans checked.exact_originals.1, context.1,
    context.2.1.trans checked.request_exact.1.symm,
    context.2.2.1.trans checked.request_exact.2.1.symm,
    context.2.2.2.trans ((congrArg Context.scope checked.request_exact.2.2.1).symm.trans
      checked.witness_exact.2.2.symm)⟩

#print axioms Decoded.original_bytes
#print axioms Checked.applies_to_endpoint
#print axioms Checked.observed_read_is_prospective
#print axioms R03PreparedBaseline.applies_to_checked_run

end GeoLean.Foundation.HydraulicWitnessApplicability
