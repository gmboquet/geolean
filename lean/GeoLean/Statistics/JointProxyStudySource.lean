import GeoLean.Statistics.JointProxyStudy

/-! Bounded original requests and exact observed joint proxy projections. -/
namespace GeoLean.Statistics.JointProxyStudySource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.JointProxyInference
open GeoLean.Wire
open MeasureTheory

structure ResultRow where
  product : SourceIndex
  transfer : SourceIndex
  observation : SourceIndex
  projection : Projection
  deriving DecidableEq

def ResultRow.ofRow (row : Row) : ResultRow :=
  ⟨row.product.original, row.transferOriginal, row.observationOriginal, row.projection⟩

structure Report where
  declaration : Declaration
  projections : List ResultRow
  enrolledUnits : ℕ
  informativeUnits : ℕ
  conditionalRiskUpper : ℚ
  issued : Option SourceIndex
  deriving DecidableEq

def Report.Issuable (report : Report) : Prop :=
  match report.issued with
  | none => True
  | some attempt => ∃ use ∈ report.declaration.roster.uses, use.attempt = attempt ∧
      ∃ row ∈ report.declaration.rows, row.product.original = use.product ∧ row.projection ≠ .empty

instance (report : Report) : Decidable report.Issuable := by
  unfold Report.Issuable
  split <;> infer_instance

private abbrev rational? := Fields.rational? 256

private def source? (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let bytes ← Fields.natural? 9223372036854775807 (← Fields.field? fields "bytes")
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes⟩

private def scope? (value : Value) : Option Scope := do
  let fields ← Fields.object? ["study", "candidate", "law", "procedure", "selection_rule"] value
  return ⟨← source? (← Fields.field? fields "study"), ← source? (← Fields.field? fields "candidate"),
    ← source? (← Fields.field? fields "law"), ← source? (← Fields.field? fields "procedure"),
    ← source? (← Fields.field? fields "selection_rule")⟩

private def origin? (value : Value) : Option Origin := do
  let fields ← Fields.object? ["archive", "specimen", "site"] value
  return ⟨← source? (← Fields.field? fields "archive"), ← source? (← Fields.field? fields "specimen"),
    ← source? (← Fields.field? fields "site")⟩

private def lineage? (value : Value) : Option Lineage := do
  let fields ← Fields.object? ["origin", "proxy_family", "dating", "chronology", "calibration", "forcing", "model_ancestry"]
    value
  return ⟨← origin? (← Fields.field? fields "origin"), ← source? (← Fields.field? fields "proxy_family"),
    ← source? (← Fields.field? fields "dating"), ← source? (← Fields.field? fields "chronology"),
    ← source? (← Fields.field? fields "calibration"), ← source? (← Fields.field? fields "forcing"),
    ← source? (← Fields.field? fields "model_ancestry")⟩

private def product? (value : Value) : Option Product := do
  let fields ← Fields.object? ["original", "lineage", "unit"] value
  return ⟨← source? (← Fields.field? fields "original"), ← lineage? (← Fields.field? fields "lineage"),
    ← source? (← Fields.field? fields "unit")⟩

private def use? (value : Value) : Option Use := do
  let fields ← Fields.object? ["attempt", "product", "inference"] value
  return ⟨← source? (← Fields.field? fields "attempt"), ← source? (← Fields.field? fields "product"),
    ← source? (← Fields.field? fields "inference")⟩

private def band? (value : Value) : Option Band := do
  let fields ← Fields.object? ["lower", "upper"] value
  return ⟨← rational? (← Fields.field? fields "lower"), ← rational? (← Fields.field? fields "upper")⟩

private def transfer? (value : Value) : Option Transfer := do
  let fields ← Fields.object? ["window", "slope", "intercept", "calibration_error", "forcing_error",
    "ancestry_error", "instrument_error"] value
  return ⟨← band? (← Fields.field? fields "window"), ← rational? (← Fields.field? fields "slope"),
    ← rational? (← Fields.field? fields "intercept"), ← rational? (← Fields.field? fields "calibration_error"),
    ← rational? (← Fields.field? fields "forcing_error"), ← rational? (← Fields.field? fields "ancestry_error"),
    ← rational? (← Fields.field? fields "instrument_error")⟩

private def reading? (value : Value) : Option Reading := do
  let .object fields := value | none
  match ← Fields.field? fields "kind" with
  | .string "point" =>
    let exact ← Fields.object? ["kind", "value"] value
    return .point (← rational? (← Fields.field? exact "value"))
  | .string "range" =>
    let exact ← Fields.object? ["kind", "band"] value
    return .range (← band? (← Fields.field? exact "band"))
  | .string "at_most" =>
    let exact ← Fields.object? ["kind", "upper"] value
    return .atMost (← rational? (← Fields.field? exact "upper"))
  | .string "at_least" =>
    let exact ← Fields.object? ["kind", "lower"] value
    return .atLeast (← rational? (← Fields.field? exact "lower"))
  | .string "missing" =>
    let _ ← Fields.object? ["kind"] value
    return .missing
  | _ => none

private def row? (value : Value) : Option Row := do
  let fields ← Fields.object? ["product", "transfer_original", "observation_original", "instrument", "transfer",
    "reading", "failure_originals"] value
  return ⟨← product? (← Fields.field? fields "product"), ← source? (← Fields.field? fields "transfer_original"),
    ← source? (← Fields.field? fields "observation_original"), ← source? (← Fields.field? fields "instrument"),
    ← transfer? (← Fields.field? fields "transfer"), ← reading? (← Fields.field? fields "reading"),
    ← Fields.array? source? (← Fields.field? fields "failure_originals")⟩

def decodeDeclaration (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["originals", "development", "uses", "rows", "risk"] value
  let originals ← scope? (← Fields.field? fields "originals")
  let development ← Fields.array? origin? (← Fields.field? fields "development")
  let uses ← Fields.array? use? (← Fields.field? fields "uses")
  let rows ← Fields.array? row? (← Fields.field? fields "rows")
  let risk ← DependentRiskSource.decodeDeclaration (← Fields.field? fields "risk")
  return ⟨⟨originals, development, rows.map Row.product, uses⟩, rows, risk⟩

def decodeRequest (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["format", "declaration"] value
  Fields.literal? "geolean-joint-proxy-inference-request/1" (← Fields.field? fields "format")
  decodeDeclaration (← Fields.field? fields "declaration")

private def projection? : Value → Option Projection
  | .string "empty" => some .empty
  | value => (band? value).map .closed

private def result? (value : Value) : Option ResultRow := do
  let fields ← Fields.object? ["product", "transfer", "observation", "projection"] value
  return ⟨← source? (← Fields.field? fields "product"), ← source? (← Fields.field? fields "transfer"),
    ← source? (← Fields.field? fields "observation"), ← projection? (← Fields.field? fields "projection")⟩

def decodeReport (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "declaration", "projections", "enrolled_units", "informative_units",
    "conditional_risk_upper", "issued"] value
  Fields.literal? "geolean-joint-proxy-inference-report/1" (← Fields.field? fields "format")
  let issued ← match ← Fields.field? fields "issued" with
    | .null => some none
    | original => (source? original).map some
  return ⟨← decodeDeclaration (← Fields.field? fields "declaration"), ← Fields.array? result? (← Fields.field? fields "projections"),
    ← Fields.natural? 2147483647 (← Fields.field? fields "enrolled_units"),
    ← Fields.natural? 2147483647 (← Fields.field? fields "informative_units"),
    ← rational? (← Fields.field? fields "conditional_risk_upper"), issued⟩

structure OriginalCertificate (requestBytes reportBytes : List UInt8) (limits : Limits) where
  selected : Declaration
  report : Report
  original_request : Fields.decodeBytes decodeRequest requestBytes limits = some selected
  original_report : Fields.decodeBytes decodeReport reportBytes limits = some report
  exact_scope : report.declaration = selected
  valid : selected.Valid
  exact_projections : report.projections = selected.rows.map ResultRow.ofRow
  exact_units : report.enrolledUnits = selected.roster.effectiveUnits ∧ report.informativeUnits = selected.informativeUnits.length
  exact_risk : report.conditionalRiskUpper = selected.risk.total
  issued_covered : report.Issuable

inductive Failure where
  | requestRejected
  | reportRejected
  | scopeMismatch
  | invalidDeclaration
  | projectionsMismatch
  | unitsMismatch
  | riskMismatch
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
          if projections : report.projections = selected.rows.map ResultRow.ofRow then
            if units : report.enrolledUnits = selected.roster.effectiveUnits ∧
                report.informativeUnits = selected.informativeUnits.length then
              if risk : report.conditionalRiskUpper = selected.risk.total then
                if issued : report.Issuable then
                  .ok ⟨selected, report, requestExact, reportExact, scope, valid, projections, units, risk, issued⟩
                else .error .issuanceMismatch
              else .error .riskMismatch
            else .error .unitsMismatch
          else .error .projectionsMismatch
        else .error .invalidDeclaration
      else .error .scopeMismatch

theorem OriginalCertificate.original_documents {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes reportBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some certificate.selected) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodeReport value = some certificate.report) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_report⟩

theorem OriginalCertificate.conditional_selection_bound {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes reportBytes limits) {Ω : Type*} [MeasurableSpace Ω]
    (meaning : Interpretation Ω certificate.selected) (choice : Ω → Option (SelectedUse certificate.selected)) :
    Risk.Bound meaning.jointRisk.law (meaning.issuedFailure choice) (certificate.report.conditionalRiskUpper : ℝ) := by
  rw [certificate.exact_risk]
  exact meaning.issued_bound certificate.valid choice

#print axioms OriginalCertificate.original_documents
#print axioms OriginalCertificate.conditional_selection_bound

end GeoLean.Statistics.JointProxyStudySource
