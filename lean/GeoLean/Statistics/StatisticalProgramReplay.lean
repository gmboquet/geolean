import GeoLean.Statistics.StatisticalProgramMeaning
import GeoLean.Scientific.MeasureSource

/-! Exact ingress for the selected statistical request, trace and summary. -/
namespace GeoLean.Statistics.StatisticalProgramReplay

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgram
open GeoLean.Statistics.JointProxyInference (Band)
open GeoLean.Wire
open MeasureTheory

structure Request where
  declaration : Declaration
  trace : SourceIndex
  risk : DependentRiskSource.Declaration
  deriving DecidableEq

structure Report where
  trace : SourceIndex
  band : Band
  retained : ℕ
  conditionalRiskUpper : ℚ
  deriving DecidableEq

private abbrev rational? := Fields.rational? 256
private abbrev count? := Fields.natural? 2147483647
private abbrev sequence? := Fields.natural? 9223372036854775807

private def optional? {α : Type} (decode : Value → Option α) : Value → Option (Option α)
  | .null => some none
  | value => (decode value).map some

def decodeSourceReference (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let bytes ← sequence? (← Fields.field? fields "bytes")
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes⟩

private def target? : Value → Option TargetKind
  | .string "ensemble_mean" => some .ensembleMean
  | .string "sequential_evaluation" => some .sequentialEvaluation
  | _ => none

private def scope? (value : Value) : Option Scope := do
  let fields ← Fields.object? ["program", "candidate", "law", "estimand", "method", "kind", "output_type"] value
  return ⟨← decodeSourceReference (← Fields.field? fields "program"), ← decodeSourceReference (← Fields.field? fields "candidate"),
    ← decodeSourceReference (← Fields.field? fields "law"), ← decodeSourceReference (← Fields.field? fields "estimand"),
    ← decodeSourceReference (← Fields.field? fields "method"), ← target? (← Fields.field? fields "kind"),
    ← GeoLean.Scientific.MeasureSource.type? (← Fields.field? fields "output_type")⟩

private def partitions? (value : Value) : Option Partitions := do
  let fields ← Fields.object? ["fitting", "calibration", "held_out"] value
  return ⟨← Fields.array? decodeSourceReference (← Fields.field? fields "fitting"),
    ← Fields.array? decodeSourceReference (← Fields.field? fields "calibration"),
    ← Fields.array? decodeSourceReference (← Fields.field? fields "held_out")⟩

private def dependence? (value : Value) : Option Dependence := do
  let fields ← Fields.object? ["kind", "warrant"] value
  let warrant ← decodeSourceReference (← Fields.field? fields "warrant")
  match ← Fields.field? fields "kind" with
  | .string "joint" => return .joint warrant
  | .string "independent" => return .independent warrant
  | _ => none

def decodeStopping (value : Value) : Option Stopping := do
  let .object fields := value | none
  match ← Fields.field? fields "kind" with
  | .string "fixed" =>
    let exact ← Fields.object? ["kind", "original"] value
    return .fixed (← decodeSourceReference (← Fields.field? exact "original"))
  | .string "registered" =>
    let exact ← Fields.object? ["kind", "filtration", "rule", "time_uniform_warrant"] value
    return .registered (← decodeSourceReference (← Fields.field? exact "filtration")) (← decodeSourceReference (← Fields.field? exact "rule"))
      (← decodeSourceReference (← Fields.field? exact "time_uniform_warrant"))
  | _ => none

private def stream? (value : Value) : Option Stream := do
  let fields ← Fields.object? ["original", "origin", "generator", "initial_state"] value
  return ⟨← decodeSourceReference (← Fields.field? fields "original"), ← decodeSourceReference (← Fields.field? fields "origin"),
    ← decodeSourceReference (← Fields.field? fields "generator"), ← decodeSourceReference (← Fields.field? fields "initial_state")⟩

def decodeBand (value : Value) : Option Band := do
  let fields ← Fields.object? ["lower", "upper"] value
  return ⟨← rational? (← Fields.field? fields "lower"), ← rational? (← Fields.field? fields "upper")⟩

private def slot? (value : Value) : Option Slot := do
  let fields ← Fields.object? ["original", "stream", "draw_ordinal", "input", "weight", "fallback"] value
  return ⟨← decodeSourceReference (← Fields.field? fields "original"), ← decodeSourceReference (← Fields.field? fields "stream"),
    ← count? (← Fields.field? fields "draw_ordinal"), ← decodeSourceReference (← Fields.field? fields "input"),
    ← rational? (← Fields.field? fields "weight"), ← decodeBand (← Fields.field? fields "fallback")⟩

private def declaration? (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["originals", "partitions", "dependence", "stopping", "frozen_at", "streams", "slots"] value
  return ⟨← scope? (← Fields.field? fields "originals"), ← partitions? (← Fields.field? fields "partitions"),
    ← dependence? (← Fields.field? fields "dependence"), ← decodeStopping (← Fields.field? fields "stopping"),
    ← sequence? (← Fields.field? fields "frozen_at"), ← Fields.array? stream? (← Fields.field? fields "streams"),
    ← Fields.array? slot? (← Fields.field? fields "slots")⟩

def decodeRequest (value : Value) : Option Request := do
  let fields ← Fields.object? ["format", "declaration", "trace", "risk"] value
  Fields.literal? "geolean-statistical-program-request/1" (← Fields.field? fields "format")
  return ⟨← declaration? (← Fields.field? fields "declaration"), ← decodeSourceReference (← Fields.field? fields "trace"),
    ← DependentRiskSource.decodeDeclaration (← Fields.field? fields "risk")⟩

private def capture? (value : Value) : Option Capture := do
  let fields ← Fields.object? ["original", "opened_at", "available_at", "before_state", "after_state", "draw"] value
  return ⟨← decodeSourceReference (← Fields.field? fields "original"), ← sequence? (← Fields.field? fields "opened_at"),
    ← sequence? (← Fields.field? fields "available_at"), ← decodeSourceReference (← Fields.field? fields "before_state"),
    ← optional? decodeSourceReference (← Fields.field? fields "after_state"), ← optional? decodeSourceReference (← Fields.field? fields "draw")⟩

private def reason? : Value → Option FailureReason
  | .string "numerical" => some .numerical
  | .string "timeout" => some .timeout
  | .string "unavailable_input" => some .unavailableInput
  | _ => none

private def outcome? (value : Value) : Option Outcome := do
  let .object fields := value | none
  match ← Fields.field? fields "kind" with
  | .string "completed" =>
    let exact ← Fields.object? ["kind", "capture", "band"] value
    return .completed (← capture? (← Fields.field? exact "capture")) (← decodeBand (← Fields.field? exact "band"))
  | .string "failed" =>
    let exact ← Fields.object? ["kind", "capture", "reason"] value
    return .failed (← capture? (← Fields.field? exact "capture")) (← reason? (← Fields.field? exact "reason"))
  | .string "pending" =>
    let _ ← Fields.object? ["kind"] value
    return .pending
  | _ => none

private def row? (value : Value) : Option Row := do
  let fields ← Fields.object? ["slot", "stream_origin", "generator", "outcome"] value
  return ⟨← slot? (← Fields.field? fields "slot"), ← decodeSourceReference (← Fields.field? fields "stream_origin"),
    ← decodeSourceReference (← Fields.field? fields "generator"), ← outcome? (← Fields.field? fields "outcome")⟩

def decodeTrace (value : Value) : Option Trace := do
  let fields ← Fields.object? ["format", "originals", "stopping", "attempted", "decision_at", "issued_slot", "rows"] value
  Fields.literal? "geolean-statistical-program-trace/1" (← Fields.field? fields "format")
  return ⟨← scope? (← Fields.field? fields "originals"), ← decodeStopping (← Fields.field? fields "stopping"),
    ← count? (← Fields.field? fields "attempted"), ← sequence? (← Fields.field? fields "decision_at"),
    ← optional? decodeSourceReference (← Fields.field? fields "issued_slot"), ← Fields.array? row? (← Fields.field? fields "rows")⟩

def decodeReport (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "trace", "band", "retained", "conditional_risk_upper"] value
  Fields.literal? "geolean-statistical-program-report/1" (← Fields.field? fields "format")
  return ⟨← decodeSourceReference (← Fields.field? fields "trace"), ← decodeBand (← Fields.field? fields "band"),
    ← count? (← Fields.field? fields "retained"), ← rational? (← Fields.field? fields "conditional_risk_upper")⟩

structure OriginalCertificate (requestBytes traceBytes reportBytes : List UInt8) (limits : Limits) where
  requested : Request
  trace : Trace
  report : Report
  original_request : Fields.decodeBytes decodeRequest requestBytes limits = some requested
  original_trace : Fields.decodeBytes decodeTrace traceBytes limits = some trace
  original_report : Fields.decodeBytes decodeReport reportBytes limits = some report
  trace_size : requested.trace.bytes = traceBytes.length
  trace_reference : report.trace = requested.trace
  declaration_valid : requested.declaration.Valid
  trace_valid : trace.Valid requested.declaration
  risk_valid : requested.risk.Valid
  same_law : requested.risk.law = requested.declaration.originals.law
  band_exact : report.band = trace.weightedBand
  retained_exact : report.retained = trace.rows.length
  risk_exact : report.conditionalRiskUpper = requested.risk.total

inductive Failure where
  | requestRejected
  | traceRejected
  | reportRejected
  | traceSizeMismatch
  | traceReferenceMismatch
  | invalidDeclaration
  | invalidTrace
  | invalidRisk
  | summaryMismatch
  deriving DecidableEq, Repr

def replay (requestBytes traceBytes reportBytes : List UInt8) (limits : Limits) :
    Except Failure (OriginalCertificate requestBytes traceBytes reportBytes limits) := do
  match requestExact : Fields.decodeBytes decodeRequest requestBytes limits with
  | none => .error .requestRejected
  | some requested =>
    if size : requested.trace.bytes = traceBytes.length then
      match traceExact : Fields.decodeBytes decodeTrace traceBytes limits with
      | none => .error .traceRejected
      | some trace =>
        match reportExact : Fields.decodeBytes decodeReport reportBytes limits with
        | none => .error .reportRejected
        | some report =>
          if reference : report.trace = requested.trace then
            if declaration : requested.declaration.Valid then
              if exactTrace : trace.Valid requested.declaration then
                if risk : requested.risk.Valid ∧ requested.risk.law = requested.declaration.originals.law then
                  if summary : report.band = trace.weightedBand ∧ report.retained = trace.rows.length ∧
                      report.conditionalRiskUpper = requested.risk.total then
                    .ok ⟨requested, trace, report, requestExact, traceExact, reportExact, size, reference,
                      declaration, exactTrace, risk.1, risk.2, summary.1, summary.2.1, summary.2.2⟩
                  else .error .summaryMismatch
                else .error .invalidRisk
              else .error .invalidTrace
            else .error .invalidDeclaration
          else .error .traceReferenceMismatch
    else .error .traceSizeMismatch

theorem OriginalCertificate.original_documents {requestBytes traceBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes traceBytes reportBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some certificate.requested) ∧
    (∃ value, Grammar.ByteDocument traceBytes value ∧ Grammar.Admissible limits traceBytes value ∧
      decodeTrace value = some certificate.trace) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodeReport value = some certificate.report) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_trace,
    Fields.decodeBytes_sound certificate.original_report⟩

theorem OriginalCertificate.conditional_failure {requestBytes traceBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes traceBytes reportBytes limits) {Ω : Type*} [MeasurableSpace Ω]
    (meaning : Interpretation Ω certificate.requested.declaration certificate.trace certificate.requested.risk) :
    Risk.Bound meaning.jointRisk.law {ω | ¬ certificate.report.band.Contains (meaning.estimand ω).value}
      (certificate.report.conditionalRiskUpper : ℝ) := by
  rw [certificate.band_exact, certificate.risk_exact]
  exact meaning.conditional_failure_bound certificate.declaration_valid certificate.trace_valid certificate.risk_valid

#print axioms OriginalCertificate.original_documents
#print axioms OriginalCertificate.conditional_failure

end GeoLean.Statistics.StatisticalProgramReplay
