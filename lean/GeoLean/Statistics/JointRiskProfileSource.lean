import GeoLean.Statistics.JointRiskProfile

/-! Strict replay for selected original five-channel declarations and bounds. -/
namespace GeoLean.Statistics.JointRiskProfileSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.JointRiskProfile
open GeoLean.Wire
open MeasureTheory

structure Report where
  declaration : Declaration
  failureUpper : ℚ
  successLower : ℚ
  deriving DecidableEq

private abbrev rational? := Fields.rational? 256

private def source? (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let bytes ← Fields.natural? 9223372036854775807 (← Fields.field? fields "bytes")
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes⟩

private def scope? (value : Value) : Option Scope := do
  let fields ← Fields.object? ["candidate", "law", "procedure", "selector"] value
  return ⟨← source? (← Fields.field? fields "candidate"), ← source? (← Fields.field? fields "law"),
    ← source? (← Fields.field? fields "procedure"), ← source? (← Fields.field? fields "selector")⟩

private def direct? (value : Value) : Option Direct := do
  let fields ← Fields.object? ["event", "warrant", "risk"] value
  return ⟨← source? (← Fields.field? fields "event"), ← source? (← Fields.field? fields "warrant"),
    ← rational? (← Fields.field? fields "risk")⟩

private def calibration? (value : Value) : Option Calibration := do
  let fields ← Fields.object? ["branch", "event_family", "filtration", "stop_rule", "warrant", "risk"] value
  return ⟨← source? (← Fields.field? fields "branch"), ← source? (← Fields.field? fields "event_family"),
    ← source? (← Fields.field? fields "filtration"), ← source? (← Fields.field? fields "stop_rule"),
    ← source? (← Fields.field? fields "warrant"), ← rational? (← Fields.field? fields "risk")⟩

private def declaration? (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["originals", "numerical", "sampling", "execution", "selection", "calibration", "maximum_risk"]
    value
  return ⟨← scope? (← Fields.field? fields "originals"), ← direct? (← Fields.field? fields "numerical"),
    ← direct? (← Fields.field? fields "sampling"), ← direct? (← Fields.field? fields "execution"),
    ← direct? (← Fields.field? fields "selection"), ← Fields.array? calibration? (← Fields.field? fields "calibration"),
    ← rational? (← Fields.field? fields "maximum_risk")⟩

def decodeRequest (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["format", "declaration"] value
  Fields.literal? "geolean-joint-risk-profile-request/1" (← Fields.field? fields "format")
  declaration? (← Fields.field? fields "declaration")

def decodeReport (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "declaration", "failure_upper", "success_lower"] value
  Fields.literal? "geolean-joint-risk-profile-report/1" (← Fields.field? fields "format")
  return ⟨← declaration? (← Fields.field? fields "declaration"), ← rational? (← Fields.field? fields "failure_upper"),
    ← rational? (← Fields.field? fields "success_lower")⟩

structure OriginalCertificate (requestBytes reportBytes : List UInt8) (limits : Limits) where
  selected : Declaration
  report : Report
  original_request : Fields.decodeBytes decodeRequest requestBytes limits = some selected
  original_report : Fields.decodeBytes decodeReport reportBytes limits = some report
  exact_scope : report.declaration = selected
  valid : selected.Valid
  failure_exact : report.failureUpper = selected.totalRisk
  coverage_exact : report.successLower = 1 - selected.totalRisk

inductive Failure where
  | requestRejected
  | reportRejected
  | scopeMismatch
  | invalidPlan
  | failureMismatch
  | coverageMismatch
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
          if failure : report.failureUpper = selected.totalRisk then
            if coverage : report.successLower = 1 - selected.totalRisk then
              .ok ⟨selected, report, requestExact, reportExact, scope, valid, failure, coverage⟩
            else .error .coverageMismatch
          else .error .failureMismatch
        else .error .invalidPlan
      else .error .scopeMismatch

/-- Replay admits the original documents exactly when their selected scope
agrees and the report gives the declared risk and its complement. -/
theorem replay_admitted_iff {requestBytes reportBytes : List UInt8} {limits : Limits} :
    (replay requestBytes reportBytes limits).toOption.isSome = true ↔
      ∃ selected report,
        Fields.decodeBytes decodeRequest requestBytes limits = some selected ∧
        Fields.decodeBytes decodeReport reportBytes limits = some report ∧
        report.declaration = selected ∧ selected.Valid ∧
        report.failureUpper = selected.totalRisk ∧ report.successLower = 1 - selected.totalRisk := by
  unfold replay
  split
  · rename_i requestRead
    simp [requestRead, Except.toOption]
  · rename_i selected requestRead
    split
    · rename_i reportRead
      simp [requestRead, reportRead, Except.toOption]
    · rename_i report reportRead
      by_cases exactScope : report.declaration = selected
      · by_cases valid : selected.Valid
        · by_cases failure : report.failureUpper = selected.totalRisk
          · by_cases coverage : report.successLower = 1 - selected.totalRisk <;>
              simp [requestRead, reportRead, exactScope, valid, failure, coverage, Except.toOption]
          · simp [requestRead, reportRead, exactScope, valid, failure, Except.toOption]
        · simp [requestRead, reportRead, exactScope, valid, Except.toOption]
      · simp [requestRead, reportRead, exactScope, Except.toOption]

theorem OriginalCertificate.original_documents {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes reportBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some certificate.selected) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodeReport value = some certificate.report) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_report⟩

theorem OriginalCertificate.conditional_coverage {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes reportBytes limits) {Ω : Type*} [MeasurableSpace Ω]
    (meaning : Interpretation Ω certificate.selected) :
    meaning.law.measure.real meaning.plan.successᶜ ≤ (certificate.report.failureUpper : ℝ) ∧
      (certificate.report.successLower : ℝ) ≤ meaning.law.measure.real meaning.plan.success := by
  simpa only [certificate.failure_exact, certificate.coverage_exact, Rat.cast_sub, Rat.cast_one] using
    meaning.conditional_coverage

#print axioms replay_admitted_iff
#print axioms OriginalCertificate.original_documents
#print axioms OriginalCertificate.conditional_coverage

end GeoLean.Statistics.JointRiskProfileSource
