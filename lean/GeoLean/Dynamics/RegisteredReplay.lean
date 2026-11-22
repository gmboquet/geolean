import GeoLean.Wire.Fields
import GeoLean.Dynamics.CoupledExchangeHistory
import GeoLean.Dynamics.ForcedMultirateContinuous
import GeoLean.Dynamics.VectorQuadraticTrajectory

/-! Common admission for the registered finite dynamics replays. -/
namespace GeoLean.Dynamics.RegisteredReplay

open GeoLean.Wire

abbrev Bytes := List UInt8

/-- Counts of the original data and the admitted mathematical work. -/
structure Workload where
  bytes : Nat
  stages : Nat
  updates : Nat
  observations : Nat
  seriesTerms : Nat
  deriving DecidableEq, Repr

structure Budget where
  wire : Limits
  maximum : Workload

def inputBytes (documents : List Bytes) : Nat :=
  (documents.map List.length).sum

def Budget.acceptsBytes (budget : Budget) (documents : List Bytes) : Bool :=
  decide (inputBytes documents ≤ budget.maximum.bytes)

theorem Budget.acceptsBytes_exact (budget : Budget) (documents : List Bytes) :
    budget.acceptsBytes documents = true ↔ inputBytes documents ≤ budget.maximum.bytes := by
  simp [Budget.acceptsBytes]

def Workload.Fits (work : Workload) (budget : Budget) : Prop :=
  work.bytes ≤ budget.maximum.bytes ∧ work.stages ≤ budget.maximum.stages ∧
    work.updates ≤ budget.maximum.updates ∧ work.observations ≤ budget.maximum.observations ∧
    work.seriesTerms ≤ budget.maximum.seriesTerms

instance (work : Workload) (budget : Budget) : Decidable (work.Fits budget) := by
  unfold Workload.Fits
  infer_instance

structure AdmittedWork (budget : Budget) (work : Workload) : Type where
  within_bounds : work.Fits budget

def Budget.admit (budget : Budget) (work : Workload) : Option (AdmittedWork budget work) :=
  if within : work.Fits budget then some ⟨within⟩ else none

theorem Budget.admit_exact (budget : Budget) (work : Workload) :
    (budget.admit work).isSome = true ↔ work.Fits budget := by
  by_cases within : work.Fits budget <;> simp [Budget.admit, within]

open GeoLean.General (SourceIndex)

private def sourceIndex? (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["digest", "bytes"] value
  let .string digest ← Fields.field? fields "digest" | none
  let .integer bytes ← Fields.field? fields "bytes" | none
  guard (!digest.isEmpty ∧ 0 ≤ bytes)
  return ⟨digest, bytes.toNat⟩

private def state? (bits : Nat) (value : Value) : Option CoupledExchangeHistory.State := do
  let .array [first, second] := value | none
  return ![← Fields.rational? bits first, ← Fields.rational? bits second]

private def recordedStage? (bits : Nat) (value : Value) :
    Option CoupledExchangeHistory.RecordedStage := do
  let fields ← Fields.object? ["model", "exchange", "start", "finish", "received", "after"] value
  let model ← sourceIndex? (← Fields.field? fields "model")
  let exchange ← sourceIndex? (← Fields.field? fields "exchange")
  let start ← Fields.rational? bits (← Fields.field? fields "start")
  let finish ← Fields.rational? bits (← Fields.field? fields "finish")
  let received ← state? bits (← Fields.field? fields "received")
  let after ← state? bits (← Fields.field? fields "after")
  return ⟨⟨model, exchange, start, finish⟩, ⟨received, after⟩⟩

private def channels? (bits : Nat) (value : Value) : Option CoupledExchangeHistory.Channels := do
  let fields ← Fields.object? ["initial", "solver", "interface"] value
  return ⟨← state? bits (← Fields.field? fields "initial"),
    ← state? bits (← Fields.field? fields "solver"),
    ← state? bits (← Fields.field? fields "interface")⟩

private def checkpoint? (bits : Nat) (value : Value) : Option CoupledExchangeHistory.Checkpoint := do
  let fields ← Fields.object? ["reference", "candidate", "channels"] value
  return ⟨← state? bits (← Fields.field? fields "reference"),
    ← state? bits (← Fields.field? fields "candidate"),
    ← channels? bits (← Fields.field? fields "channels")⟩

structure ExchangeInputs where
  observations : CoupledExchangeHistory.Originals
  reported : List CoupledExchangeHistory.Checkpoint

/-- Decode the original submitted observations and full report. The selected
scientific model and error limits are separate verifier inputs. -/
def decodeExchange (bits : Nat) (value : Value) : Option ExchangeInputs := do
  let fields ← Fields.object? ["format", "clock", "initial_source", "initial_field",
    "stages", "checkpoints"] value
  Fields.literal? "geolean-affine-coupled-exchange-originals/1" (← Fields.field? fields "format")
  let clock ← sourceIndex? (← Fields.field? fields "clock")
  let initialSource ← sourceIndex? (← Fields.field? fields "initial_source")
  let initialField ← state? bits (← Fields.field? fields "initial_field")
  let stages ← Fields.array? (recordedStage? bits) (← Fields.field? fields "stages")
  let reported ← Fields.array? (checkpoint? bits) (← Fields.field? fields "checkpoints")
  return ⟨⟨clock, initialSource, initialField, stages⟩, reported⟩

theorem decoded_exchange_original {bits : Nat} {packet : Bytes} {limits : Limits}
    {inputs : ExchangeInputs} (read : Fields.decodeBytes (decodeExchange bits) packet limits = some inputs) :
    ∃ original, Grammar.ByteDocument packet original ∧ Grammar.Admissible limits packet original ∧
      decodeExchange bits original = some inputs :=
  Fields.decodeBytes_sound read

inductive Failure where
  | inputByteLimit
  | workloadLimit
  | originalRejected
  | selectionMismatch
  | enclosureRejected
  | outputRadiusExceeded
  | nonlinear (reason : VectorQuadraticTrajectory.Failure)
  | exchange (reason : CoupledExchangeHistory.Failure)
  deriving DecidableEq, Repr

namespace ForcedODE

open GeoLean.Dynamics.ForcedMultirateHistory

structure StageDeclaration where
  start : ℚ
  finish : ℚ
  microsteps : Nat
  forcing : Forcing
  deriving DecidableEq

structure Declaration where
  model : Model
  initial : State
  finalTime : ℚ
  degree : Nat
  growthLimit : ℚ
  numericalLimit : ℚ
  slowForcing : Bool
  stages : List StageDeclaration
  observationTimes : List ℚ
  outputMaps : OutputMap × OutputMap
  deriving DecidableEq

def declaredBy (original : OriginalHistory) : Declaration :=
  let history := original.history
  ⟨history.model, history.initial, original.finalTime, history.degree, history.growthLimit,
    history.accuracy, history.slowForcing,
    history.stages.map (fun (stage, forcing) => ⟨stage.start, stage.finish, stage.ratio, forcing⟩),
    history.times, history.maps⟩

structure Selection where
  declaration : Declaration
  inputBits : Nat
  outputBits : Nat
  maximumRadius : ℚ

def workload (packet : Bytes) (history : History) : Workload :=
  ⟨inputBytes [packet], history.stages.length, (history.stages.map (fun (stage, _) => stage.ratio + 1)).sum,
    history.times.length, history.stages.length * (history.degree + 1)⟩

structure Certificate (budget : Budget) (selected : Selection) (packet : Bytes) where
  original : OriginalHistory
  original_decoded : Fields.decodeBytes (decodeOriginalHistory selected.inputBits selected.outputBits)
    packet budget.wire = some original
  model_selected : declaredBy original = selected.declaration
  resources : AdmittedWork budget (workload packet original.history)
  result : Result
  result_replayed : original.replayEnclosure = some result
  output_radius : result.maxRadius ≤ selected.maximumRadius

def replay (budget : Budget) (selected : Selection) (packet : Bytes) :
    Except Failure (Certificate budget selected packet) :=
  if budget.acceptsBytes [packet] then
    match read : Fields.decodeBytes (decodeOriginalHistory selected.inputBits selected.outputBits)
        packet budget.wire with
    | none => .error .originalRejected
    | some original =>
      if declaration : declaredBy original = selected.declaration then
        match budget.admit (workload packet original.history) with
        | none => .error .workloadLimit
        | some resources =>
          match replayed : original.replayEnclosure with
          | none => .error .enclosureRejected
          | some result =>
            if within : result.maxRadius ≤ selected.maximumRadius then
              .ok ⟨original, read, declaration, resources, result, replayed, within⟩
            else .error .outputRadiusExceeded
      else .error .selectionMismatch
  else .error .inputByteLimit

theorem Certificate.sound {budget selected packet} (certificate : Certificate budget selected packet) :
    (∃ value, Grammar.ByteDocument packet value ∧ Grammar.Admissible budget.wire packet value ∧
      decodeOriginalHistory selected.inputBits selected.outputBits value = some certificate.original) ∧
      declaredBy certificate.original = selected.declaration ∧
      certificate.original.history.ContinuousEnclosure certificate.result ∧
      certificate.result.maxRadius ≤ selected.maximumRadius :=
  ⟨Fields.decodeBytes_sound certificate.original_decoded, certificate.model_selected,
    History.checked_enclosure_sound (OriginalHistory.replayEnclosure_checked certificate.result_replayed),
    certificate.output_radius⟩

end ForcedODE

def quadraticWork (request packet : Bytes) : Workload :=
  ⟨inputBytes [request, packet], 2, 4, 1, 2 * 65⟩

structure QuadraticCertificate (budget : Budget) (request packet : Bytes) where
  resources : AdmittedWork budget (quadraticWork request packet)
  checked : VectorQuadraticTrajectory.OriginalReplay request packet budget.wire

private def checkQuadratic (budget : Budget) (request packet : Bytes) :
    Except Failure (QuadraticCertificate budget request packet) :=
  if budget.acceptsBytes [request, packet] then
    match budget.admit (quadraticWork request packet) with
    | none => .error .workloadLimit
    | some resources =>
      (VectorQuadraticTrajectory.replay request packet budget.wire).mapError .nonlinear
        |>.map (QuadraticCertificate.mk resources)
  else .error .inputByteLimit

def exchangeWork (packet : Bytes) (inputs : ExchangeInputs) : Workload :=
  let stages := inputs.observations.stages.length
  ⟨inputBytes [packet], stages, stages, inputs.reported.length, 0⟩

structure ExchangeCertificate (budget : Budget) (bits : Nat) (selected : CoupledExchangeHistory.Selection)
    (maximum : CoupledExchangeHistory.State) (packet : Bytes) where
  inputs : ExchangeInputs
  original_decoded : Fields.decodeBytes (decodeExchange bits) packet budget.wire = some inputs
  resources : AdmittedWork budget (exchangeWork packet inputs)
  checked : CoupledExchangeHistory.CheckedHistory selected inputs.observations maximum inputs.reported

theorem ExchangeCertificate.originals {budget bits selected maximum packet}
    (certificate : ExchangeCertificate budget bits selected maximum packet) :
    ∃ value, Grammar.ByteDocument packet value ∧ Grammar.Admissible budget.wire packet value ∧
      decodeExchange bits value = some certificate.inputs :=
  decoded_exchange_original certificate.original_decoded

private def checkExchange (budget : Budget) (bits : Nat) (selected : CoupledExchangeHistory.Selection)
    (maximum : CoupledExchangeHistory.State) (packet : Bytes) :
    Except Failure (ExchangeCertificate budget bits selected maximum packet) :=
  if budget.acceptsBytes [packet] then
    match read : Fields.decodeBytes (decodeExchange bits) packet budget.wire with
    | none => .error .originalRejected
    | some inputs =>
      match budget.admit (exchangeWork packet inputs) with
      | none => .error .workloadLimit
      | some resources =>
        (CoupledExchangeHistory.check selected inputs.observations maximum inputs.reported).mapError .exchange
          |>.map (ExchangeCertificate.mk inputs read resources)
  else .error .inputByteLimit

/-- The caller selects the verifier profile. A submitted format field can never
switch to a different mathematical method. -/
inductive Request where
  | quadratic (demand packet : Bytes)
  | forcedODE (selected : ForcedODE.Selection) (packet : Bytes)
  | affineExchange (bits : Nat) (selected : CoupledExchangeHistory.Selection)
      (maximum : CoupledExchangeHistory.State) (packet : Bytes)

def Certificate (budget : Budget) : Request → Type
  | .quadratic demand packet => QuadraticCertificate budget demand packet
  | .forcedODE selected packet => ForcedODE.Certificate budget selected packet
  | .affineExchange bits selected maximum packet => ExchangeCertificate budget bits selected maximum packet

def check (budget : Budget) (request : Request) : Except Failure (Certificate budget request) :=
  match request with
  | .quadratic demand packet => checkQuadratic budget demand packet
  | .forcedODE selected packet => ForcedODE.replay budget selected packet
  | .affineExchange bits selected maximum packet => checkExchange budget bits selected maximum packet

def Certificate.work {budget : Budget} : {request : Request} → Certificate budget request → Workload
  | .quadratic demand packet, _ => quadraticWork demand packet
  | .forcedODE _ packet, result => ForcedODE.workload packet (ForcedODE.Certificate.original result).history
  | .affineExchange _ _ _ packet, result => exchangeWork packet (ExchangeCertificate.inputs result)

theorem Certificate.work_fits {budget : Budget} {request : Request}
    (certificate : Certificate budget request) : certificate.work.Fits budget := by
  cases request with
  | quadratic => exact (QuadraticCertificate.resources certificate).within_bounds
  | forcedODE => exact (ForcedODE.Certificate.resources certificate).within_bounds
  | affineExchange => exact (ExchangeCertificate.resources certificate).within_bounds

#print axioms Budget.acceptsBytes_exact
#print axioms Budget.admit_exact
#print axioms decoded_exchange_original
#print axioms ForcedODE.Certificate.sound
#print axioms ExchangeCertificate.originals
#print axioms Certificate.work_fits

end GeoLean.Dynamics.RegisteredReplay
