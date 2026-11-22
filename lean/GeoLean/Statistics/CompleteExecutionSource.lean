import GeoLean.Scientific.MeasureSource
import GeoLean.Statistics.CompleteExecution

/-! Original-byte admission for conditional coverage and observed executions. -/
namespace GeoLean.Statistics.CompleteExecutionSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.CompleteExecution
open GeoLean.Wire
open MeasureTheory

structure RiskReport where
  declaration : Declaration
  failureUpper : ℚ
  deriving DecidableEq

private abbrev rational? := Fields.rational? 256

private def source? (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let bytes ← Fields.natural? 9223372036854775807 (← Fields.field? fields "bytes")
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes⟩

private def scope? (value : Value) : Option Scope := do
  let fields ← Fields.object? ["parameter_space", "law_family", "target", "procedure", "execution_envelope"] value
  return ⟨← source? (← Fields.field? fields "parameter_space"), ← source? (← Fields.field? fields "law_family"),
    ← source? (← Fields.field? fields "target"), ← source? (← Fields.field? fields "procedure"),
    ← source? (← Fields.field? fields "execution_envelope")⟩

private def declaration? (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["originals", "output_type", "sampling_risk", "execution_risk"] value
  return ⟨← scope? (← Fields.field? fields "originals"),
    ← GeoLean.Scientific.MeasureSource.type? (← Fields.field? fields "output_type"),
    ← rational? (← Fields.field? fields "sampling_risk"), ← rational? (← Fields.field? fields "execution_risk")⟩

def decodeRiskRequest (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["format", "declaration"] value
  Fields.literal? "geolean-complete-execution-risk-request/1" (← Fields.field? fields "format")
  declaration? (← Fields.field? fields "declaration")

def decodeRiskReport (value : Value) : Option RiskReport := do
  let fields ← Fields.object? ["format", "declaration", "failure_upper"] value
  Fields.literal? "geolean-complete-execution-risk/1" (← Fields.field? fields "format")
  return ⟨← declaration? (← Fields.field? fields "declaration"), ← rational? (← Fields.field? fields "failure_upper")⟩

structure OriginalRiskCertificate (requestBytes reportBytes : List UInt8) (limits : Limits) where
  declaration : Declaration
  report : RiskReport
  exact_scope : report.declaration = declaration
  valid : declaration.Valid
  exact_limit : report.failureUpper = declaration.totalRisk
  original_request : Fields.decodeBytes decodeRiskRequest requestBytes limits = some declaration
  original_report : Fields.decodeBytes decodeRiskReport reportBytes limits = some report

inductive Failure where
  | requestRejected
  | reportRejected
  | scopeMismatch
  | invalidDeclaration
  | riskMismatch
  | reversedInterval
  deriving DecidableEq, Repr

def replayRisk (requestBytes reportBytes : List UInt8) (limits : Limits) :
    Except Failure (OriginalRiskCertificate requestBytes reportBytes limits) :=
  match requestExact : Fields.decodeBytes decodeRiskRequest requestBytes limits with
  | none => .error .requestRejected
  | some selected =>
    match reportExact : Fields.decodeBytes decodeRiskReport reportBytes limits with
    | none => .error .reportRejected
    | some report =>
      if scope : report.declaration = selected then
        if valid : selected.Valid then
          if risk : report.failureUpper = selected.totalRisk then
            .ok ⟨selected, report, scope, valid, risk, requestExact, reportExact⟩
          else .error .riskMismatch
        else .error .invalidDeclaration
      else .error .scopeMismatch

theorem OriginalRiskCertificate.original_documents {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalRiskCertificate requestBytes reportBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRiskRequest value = some certificate.declaration) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodeRiskReport value = some certificate.report) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_report⟩

theorem OriginalRiskCertificate.conditional_coverage {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalRiskCertificate requestBytes reportBytes limits)
    {Parameter Ω : Type*} [MeasurableSpace Ω]
    (meaning : Interpretation Parameter Ω certificate.declaration) (evidence : RiskEvidence meaning) :
    ∀ parameter, (meaning.law parameter).measure.real {ω | ∃ execution : Execution meaning parameter,
      ¬ (execution.outcome ω).contains (meaning.target parameter).value} ≤ (certificate.report.failureUpper : ℝ) := by
  rw [certificate.exact_limit]
  exact evidence.all_executions_failure_bound

structure Run where
  parameter : SourceIndex
  input : SourceIndex
  attempt : SourceIndex
  deriving DecidableEq

structure ObservedSelection where
  declaration : Declaration
  run : Run
  deriving DecidableEq

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

inductive ObservedOutcome where
  | reported (interval : Interval)
  | conservativeFallback (interval : Interval)
  | failed (reason : FailureReason)
  deriving DecidableEq

def ObservedOutcome.Valid : ObservedOutcome → Prop
  | .reported interval | .conservativeFallback interval => interval.lower ≤ interval.upper
  | .failed _ => True

instance (outcome : ObservedOutcome) : Decidable outcome.Valid := by
  cases outcome <;> unfold ObservedOutcome.Valid <;> infer_instance

private def Interval.realize (interval : Interval) (ordered : interval.lower ≤ interval.upper) : RealizedReport :=
  ⟨interval.lower, interval.upper, by exact_mod_cast ordered⟩

def ObservedOutcome.realize : (outcome : ObservedOutcome) → outcome.Valid → Outcome
  | .reported interval, valid => .reported (interval.realize valid)
  | .conservativeFallback interval, valid => .conservativeFallback (interval.realize valid)
  | .failed reason, _ => .failed reason

structure ObservedReport where
  selection : ObservedSelection
  outcome : ObservedOutcome
  deriving DecidableEq

private def run? (value : Value) : Option Run := do
  let fields ← Fields.object? ["parameter", "input", "attempt"] value
  return ⟨← source? (← Fields.field? fields "parameter"), ← source? (← Fields.field? fields "input"),
    ← source? (← Fields.field? fields "attempt")⟩

private def selection? (value : Value) : Option ObservedSelection := do
  let fields ← Fields.object? ["declaration", "run"] value
  return ⟨← declaration? (← Fields.field? fields "declaration"), ← run? (← Fields.field? fields "run")⟩

def decodeObservedRequest (value : Value) : Option ObservedSelection := do
  let fields ← Fields.object? ["format", "selection"] value
  Fields.literal? "geolean-complete-execution-observed-request/1" (← Fields.field? fields "format")
  selection? (← Fields.field? fields "selection")

private def interval? (value : Value) : Option Interval := do
  let fields ← Fields.object? ["lower", "upper"] value
  return ⟨← rational? (← Fields.field? fields "lower"), ← rational? (← Fields.field? fields "upper")⟩

private def reason? : Value → Option FailureReason
  | .string "numerical" => some .numerical
  | .string "interrupted" => some .interrupted
  | .string "exhausted" => some .exhausted
  | _ => none

private def outcome? (value : Value) : Option ObservedOutcome := do
  let .object fields := value | none
  match ← Fields.field? fields "kind" with
  | .string "reported" =>
    let original ← Fields.object? ["kind", "interval"] value
    return .reported (← interval? (← Fields.field? original "interval"))
  | .string "conservative_fallback" =>
    let original ← Fields.object? ["kind", "interval"] value
    return .conservativeFallback (← interval? (← Fields.field? original "interval"))
  | .string "failed" =>
    let original ← Fields.object? ["kind", "reason"] value
    return .failed (← reason? (← Fields.field? original "reason"))
  | _ => none

def decodeObservedReport (value : Value) : Option ObservedReport := do
  let fields ← Fields.object? ["format", "selection", "outcome"] value
  Fields.literal? "geolean-complete-execution-observed/1" (← Fields.field? fields "format")
  return ⟨← selection? (← Fields.field? fields "selection"), ← outcome? (← Fields.field? fields "outcome")⟩

structure OriginalObservedCertificate (requestBytes reportBytes : List UInt8) (limits : Limits) where
  selected : ObservedSelection
  report : ObservedReport
  exact_scope : report.selection = selected
  valid : selected.declaration.Valid
  outcome_ordered : report.outcome.Valid
  original_request : Fields.decodeBytes decodeObservedRequest requestBytes limits = some selected
  original_report : Fields.decodeBytes decodeObservedReport reportBytes limits = some report

def OriginalObservedCertificate.outcome {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalObservedCertificate requestBytes reportBytes limits) : Outcome :=
  certificate.report.outcome.realize certificate.outcome_ordered

def replayObserved (requestBytes reportBytes : List UInt8) (limits : Limits) :
    Except Failure (OriginalObservedCertificate requestBytes reportBytes limits) :=
  match requestExact : Fields.decodeBytes decodeObservedRequest requestBytes limits with
  | none => .error .requestRejected
  | some selected =>
    match reportExact : Fields.decodeBytes decodeObservedReport reportBytes limits with
    | none => .error .reportRejected
    | some report =>
      if scope : report.selection = selected then
        if valid : selected.declaration.Valid then
          if ordered : report.outcome.Valid then
            .ok ⟨selected, report, scope, valid, ordered, requestExact, reportExact⟩
          else .error .reversedInterval
        else .error .invalidDeclaration
      else .error .scopeMismatch

theorem OriginalObservedCertificate.original_documents {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalObservedCertificate requestBytes reportBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeObservedRequest value = some certificate.selected) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodeObservedReport value = some certificate.report) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_report⟩

#print axioms OriginalRiskCertificate.original_documents
#print axioms OriginalRiskCertificate.conditional_coverage
#print axioms OriginalObservedCertificate.original_documents

end GeoLean.Statistics.CompleteExecutionSource
