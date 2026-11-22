import GeoLean.Statistics.AdaptiveRiskWarrants

/-! Strict original-byte replay for adaptive risk and ordered attempt accounting. -/
namespace GeoLean.Statistics.AdaptiveRiskUseSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.AdaptiveRiskUse
open GeoLean.Wire
open MeasureTheory

inductive Status where
  | completed
  | failed
  | withheld
  deriving DecidableEq

structure Receipt where
  attempt : SourceIndex
  outcomeOriginal : SourceIndex
  status : Status
  deriving DecidableEq

structure Report where
  declaration : Declaration
  failureUpper : ℚ
  receipts : List Receipt
  issued : Option SourceIndex
  deriving DecidableEq

def Report.Issuable (report : Report) : Prop :=
  match report.issued with
  | none => True
  | some attempt => ∃ receipt ∈ report.receipts, receipt.attempt = attempt ∧ receipt.status = .completed

instance (report : Report) : Decidable report.Issuable := by
  unfold Report.Issuable
  split <;> infer_instance

private def source? (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let bytes ← Fields.natural? 9223372036854775807 (← Fields.field? fields "bytes")
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes⟩

private def count? := Fields.natural? 2147483647

private def roles? (value : Value) : Option Partition := do
  let fields ← Fields.object? ["development", "protected_inputs"] value
  return ⟨← Fields.array? source? (← Fields.field? fields "development"),
    ← Fields.array? source? (← Fields.field? fields "protected_inputs")⟩

private def method? (value : Value) : Option Method := do
  let .object fields := value | none
  match ← Fields.field? fields "kind" with
  | .string "fixed" =>
    let exact ← Fields.object? ["kind", "count", "protocol"] value
    return .fixed (← count? (← Fields.field? exact "count")) (← source? (← Fields.field? exact "protocol"))
  | .string "registered_stop" =>
    let exact ← Fields.object? ["kind", "filtration", "stop_rule"] value
    return .registeredStop (← source? (← Fields.field? exact "filtration")) (← source? (← Fields.field? exact "stop_rule"))
  | .string "importance" =>
    let exact ← Fields.object? ["kind", "count", "target_law", "proposal_law", "target_event",
      "density_support", "second_moment", "enclosure"] value
    return .importance (← count? (← Fields.field? exact "count"))
      (← source? (← Fields.field? exact "target_law")) (← source? (← Fields.field? exact "proposal_law"))
      (← source? (← Fields.field? exact "target_event")) (← source? (← Fields.field? exact "density_support"))
      (← source? (← Fields.field? exact "second_moment")) (← source? (← Fields.field? exact "enclosure"))
  | _ => none

private def use? (value : Value) : Option Use := do
  let fields ← Fields.object? ["attempt", "inputs", "event", "warrant", "method"] value
  return ⟨← source? (← Fields.field? fields "attempt"), ← Fields.array? source? (← Fields.field? fields "inputs"),
    ← source? (← Fields.field? fields "event"), ← source? (← Fields.field? fields "warrant"),
    ← method? (← Fields.field? fields "method")⟩

private def ticket? (value : Value) : Option Ticket := do
  let fields ← Fields.object? ["event", "warrant", "risk", "method"] value
  return ⟨⟨← source? (← Fields.field? fields "event"), ← source? (← Fields.field? fields "warrant"),
    ← Fields.rational? 256 (← Fields.field? fields "risk")⟩, ← method? (← Fields.field? fields "method")⟩

private def declaration? (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["law", "protocol", "roles", "uses", "tickets", "maximum_risk"] value
  return ⟨← source? (← Fields.field? fields "law"), ← source? (← Fields.field? fields "protocol"),
    ← roles? (← Fields.field? fields "roles"), ← Fields.array? use? (← Fields.field? fields "uses"),
    ← Fields.array? ticket? (← Fields.field? fields "tickets"), ← Fields.rational? 256 (← Fields.field? fields "maximum_risk")⟩

def decodeRequest (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["format", "declaration"] value
  Fields.literal? "geolean-adaptive-risk-use-request/1" (← Fields.field? fields "format")
  declaration? (← Fields.field? fields "declaration")

private def status? : Value → Option Status
  | .string "completed" => some .completed
  | .string "failed" => some .failed
  | .string "withheld" => some .withheld
  | _ => none

private def receipt? (value : Value) : Option Receipt := do
  let fields ← Fields.object? ["attempt", "outcome_original", "status"] value
  return ⟨← source? (← Fields.field? fields "attempt"), ← source? (← Fields.field? fields "outcome_original"),
    ← status? (← Fields.field? fields "status")⟩

def decodeReport (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "declaration", "failure_upper", "attempts", "issued"] value
  Fields.literal? "geolean-adaptive-risk-use-report/1" (← Fields.field? fields "format")
  let issued ← match ← Fields.field? fields "issued" with
    | .null => some none
    | original => some (some (← source? original))
  return ⟨← declaration? (← Fields.field? fields "declaration"), ← Fields.rational? 256 (← Fields.field? fields "failure_upper"),
    ← Fields.array? receipt? (← Fields.field? fields "attempts"), issued⟩

structure OriginalCertificate (requestBytes reportBytes : List UInt8) (limits : Limits) where
  selected : Declaration
  report : Report
  original_request : Fields.decodeBytes decodeRequest requestBytes limits = some selected
  original_report : Fields.decodeBytes decodeReport reportBytes limits = some report
  exact_scope : report.declaration = selected
  valid : selected.Valid
  exact_risk : report.failureUpper = selected.riskPlan.total
  exact_attempts : report.receipts.map Receipt.attempt = selected.uses.map Use.attempt
  completed_issuance : report.Issuable

inductive Failure where
  | requestRejected
  | reportRejected
  | scopeMismatch
  | invalidPlan
  | riskMismatch
  | attemptsMismatch
  | issuanceMismatch
  deriving DecidableEq, Repr

def replay (requestBytes reportBytes : List UInt8) (limits : Limits) :
    Except Failure (OriginalCertificate requestBytes reportBytes limits) :=
  match requestExact : Fields.decodeBytes decodeRequest requestBytes limits with
  | none => .error .requestRejected
  | some selected =>
    match reportExact : Fields.decodeBytes decodeReport reportBytes limits with
    | none => .error .reportRejected
    | some report =>
      if scope : report.declaration = selected then
        if valid : selected.Valid then
          if risk : report.failureUpper = selected.riskPlan.total then
            if attempts : report.receipts.map Receipt.attempt = selected.uses.map Use.attempt then
              if issued : report.Issuable then
                .ok ⟨selected, report, requestExact, reportExact, scope, valid, risk, attempts, issued⟩
              else .error .issuanceMismatch
            else .error .attemptsMismatch
          else .error .riskMismatch
        else .error .invalidPlan
      else .error .scopeMismatch

theorem OriginalCertificate.original_documents {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes reportBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some certificate.selected) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodeReport value = some certificate.report) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_report⟩

theorem OriginalCertificate.conditional_issued_failure {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes reportBytes limits) {Ω : Type*} [MeasurableSpace Ω]
    (selector : Selector Ω certificate.selected)
    (meaning : DependentRiskSource.Interpretation (Ω := Ω) certificate.selected.riskPlan) :
    Risk.Bound meaning.law (selector.issuedFailure meaning.event) (certificate.report.failureUpper : ℝ) := by
  rw [certificate.exact_risk]
  exact selector.issued_failure_bound certificate.valid meaning

#print axioms OriginalCertificate.original_documents
#print axioms OriginalCertificate.conditional_issued_failure

end GeoLean.Statistics.AdaptiveRiskUseSource
