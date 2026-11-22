import GeoLean.General.ScientificTypes
import GeoLean.Statistics.SequentialPredictable
import GeoLean.Statistics.SequentialSource
import Mathlib.Probability.Process.Stopping

/-! Original-law scope for predictable-variance all-times and stopped claims. -/
namespace GeoLean.Statistics.PredictableSequenceSource

open GeoLean.General (SourceIndex)
open GeoLean.Scientific.Measures (Value)
open MeasureTheory ProbabilityTheory
open scoped NNReal

inductive Goal where
  | allTimes
  | stopped (original : SourceIndex)
  | fixedTime (time : ℕ)
  deriving DecidableEq

def Goal.Admitted : Goal → Prop
  | .allTimes | .stopped _ => True
  | .fixedTime _ => False

instance (goal : Goal) : Decidable goal.Admitted := by
  cases goal <;> unfold Goal.Admitted <;> infer_instance

structure Scope where
  law : SourceIndex
  filtration : SourceIndex
  idealProcess : SourceIndex
  numericalProcess : SourceIndex
  deriving DecidableEq

structure Declaration where
  originals : Scope
  claim : SequentialPredictable.Claim
  goal : Goal
  deriving DecidableEq

structure Packet where
  declaration : Declaration
  globalRisk : ℚ

structure Certificate (selected : Declaration) (reported : Packet) : Type where
  scope_exact : reported.declaration = selected
  valid : SequentialPredictable.Valid selected.claim
  goal_admitted : selected.goal.Admitted
  risk_exact : reported.globalRisk = selected.claim.risk

inductive Failure where
  | requestRejected
  | packetRejected
  | scopeMismatch
  | unsupportedGoal
  | invalidSchedule
  | riskMismatch
  deriving DecidableEq, Repr

def check (selected : Declaration) (reported : Packet) : Except Failure (Certificate selected reported) :=
  if scope : reported.declaration = selected then
    if goal : selected.goal.Admitted then
      if valid : SequentialPredictable.Valid selected.claim then
        if risk : reported.globalRisk = selected.claim.risk then
          .ok ⟨scope, valid, goal, risk⟩
        else .error .riskMismatch
      else .error .invalidSchedule
    else .error .unsupportedGoal
  else .error .scopeMismatch

structure Interpretation {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (selected : Declaration) where
  originals : Scope
  exact_scope : originals = selected.originals
  law : Measure Ω
  probability : IsProbabilityMeasure law
  filtration : Filtration ℕ ‹MeasurableSpace Ω›
  ideal : ℕ → Ω → Value selected.claim.outputType ℝ
  numerical : ℕ → Ω → Value selected.claim.outputType ℝ
  mean : Value selected.claim.outputType ℝ
  proxies : ℕ → ℝ≥0
  exact_proxies : ∀ i, (proxies i : ℝ) = (selected.claim.proxy i : ℝ)
  adapted : Adapted filtration (fun i ω => (ideal i ω).value - mean.value)
  initial_moment : HasSubgaussianMGF (fun ω => (ideal 0 ω).value - mean.value) (proxies 0) law
  conditional_moments : ∀ i : ℕ, HasCondSubgaussianMGF (filtration i) (filtration.le i)
    (fun ω => (ideal (i + 1) ω).value - mean.value) (proxies (i + 1)) law
  numerical_error : ∀ i ω, |(numerical i ω).value - (ideal i ω).value| ≤ (selected.claim.numericalError : ℝ)

def Interpretation.misses {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {selected : Declaration}
    (interpretation : Interpretation (Ω := Ω) selected) (time : ℕ) (ω : Ω) : Prop :=
  ¬ ((selected.claim.estimate interpretation.numerical time ω).value - (selected.claim.radius time : ℝ) ≤
        interpretation.mean.value ∧
      interpretation.mean.value ≤
        (selected.claim.estimate interpretation.numerical time ω).value + (selected.claim.radius time : ℝ))

structure RegisteredStopping {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {selected : Declaration}
    (interpretation : Interpretation (Ω := Ω) selected) where
  original : SourceIndex
  exact_goal : selected.goal = .stopped original
  time : Ω → ℕ
  lawful : IsStoppingTime interpretation.filtration time

theorem Certificate.all_times {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {selected : Declaration} {reported : Packet} (proof : Certificate selected reported)
    (_goal : selected.goal = .allTimes) (interpretation : Interpretation (Ω := Ω) selected) :
    interpretation.law.real {ω | ∃ time, interpretation.misses time ω} ≤ (reported.globalRisk : ℝ) := by
  letI := interpretation.probability
  rw [proof.risk_exact]
  exact SequentialPredictable.coverage selected.claim proof.valid interpretation.law interpretation.filtration
    interpretation.ideal interpretation.numerical interpretation.mean interpretation.proxies
    interpretation.exact_proxies interpretation.adapted interpretation.initial_moment
    interpretation.conditional_moments interpretation.numerical_error

theorem Certificate.at_registered_stop {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {selected : Declaration} {reported : Packet} (proof : Certificate selected reported)
    (interpretation : Interpretation (Ω := Ω) selected) (stopping : RegisteredStopping interpretation) :
    interpretation.law.real {ω | interpretation.misses (stopping.time ω) ω} ≤ (reported.globalRisk : ℝ) := by
  letI := interpretation.probability
  rw [proof.risk_exact]
  exact SequentialPredictable.stopped_coverage selected.claim (SequentialPredictable.coverage selected.claim proof.valid)
    interpretation.law interpretation.filtration interpretation.ideal interpretation.numerical interpretation.mean
    interpretation.proxies stopping.time interpretation.exact_proxies interpretation.adapted
    interpretation.initial_moment interpretation.conditional_moments interpretation.numerical_error

open GeoLean.Wire

private def source? (value : GeoLean.Wire.Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let bytes ← Fields.natural? 9223372036854775807 (← Fields.field? fields "bytes")
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes⟩

private def scope? (value : GeoLean.Wire.Value) : Option Scope := do
  let fields ← Fields.object? ["law", "filtration", "ideal_process", "numerical_process"] value
  return ⟨← source? (← Fields.field? fields "law"), ← source? (← Fields.field? fields "filtration"),
    ← source? (← Fields.field? fields "ideal_process"), ← source? (← Fields.field? fields "numerical_process")⟩

private def goal? (value : GeoLean.Wire.Value) : Option Goal := do
  let .object fields := value | none
  match ← Fields.field? fields "kind" with
  | .string "all_times" =>
    let _ ← Fields.object? ["kind"] value
    return .allTimes
  | .string "stopped" =>
    let selected ← Fields.object? ["kind", "original"] value
    return .stopped (← source? (← Fields.field? selected "original"))
  | .string "fixed_time" =>
    let selected ← Fields.object? ["kind", "time"] value
    return .fixedTime (← Fields.natural? 2147483647 (← Fields.field? selected "time"))
  | _ => none

def decodeDeclaration (value : GeoLean.Wire.Value) : Option Declaration := do
  let fields ← Fields.object? ["originals", "claim", "goal"] value
  return ⟨← scope? (← Fields.field? fields "originals"),
    ← SequentialSource.predictableClaim? 256 (← Fields.field? fields "claim"),
    ← goal? (← Fields.field? fields "goal")⟩

def decodeRequest (value : GeoLean.Wire.Value) : Option Declaration := do
  let fields ← Fields.object? ["format", "declaration"] value
  Fields.literal? "geolean-predictable-sequence-request/1" (← Fields.field? fields "format")
  decodeDeclaration (← Fields.field? fields "declaration")

def decodePacket (value : GeoLean.Wire.Value) : Option Packet := do
  let fields ← Fields.object? ["format", "declaration", "global_risk"] value
  Fields.literal? "geolean-predictable-sequence-risk/1" (← Fields.field? fields "format")
  return ⟨← decodeDeclaration (← Fields.field? fields "declaration"),
    ← Fields.rational? 256 (← Fields.field? fields "global_risk")⟩

structure OriginalCertificate (requestBytes packetBytes : List UInt8) (limits : Limits) where
  selected : Declaration
  packet : Packet
  original_request : Fields.decodeBytes decodeRequest requestBytes limits = some selected
  original_packet : Fields.decodeBytes decodePacket packetBytes limits = some packet
  checked : Certificate selected packet

def replay (requestBytes packetBytes : List UInt8) (limits : Limits) :
    Except Failure (OriginalCertificate requestBytes packetBytes limits) :=
  match requestExact : Fields.decodeBytes decodeRequest requestBytes limits with
  | none => .error .requestRejected
  | some selected =>
    match packetExact : Fields.decodeBytes decodePacket packetBytes limits with
    | none => .error .packetRejected
    | some packet =>
      (check selected packet).map (fun checked => ⟨selected, packet, requestExact, packetExact, checked⟩)

theorem OriginalCertificate.original_documents {requestBytes packetBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes packetBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some certificate.selected) ∧
    (∃ value, Grammar.ByteDocument packetBytes value ∧ Grammar.Admissible limits packetBytes value ∧
      decodePacket value = some certificate.packet) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_packet⟩

#print axioms Certificate.all_times
#print axioms Certificate.at_registered_stop
#print axioms OriginalCertificate.original_documents

end GeoLean.Statistics.PredictableSequenceSource
