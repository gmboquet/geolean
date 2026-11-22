import GeoLean.General.ScientificTypes
import GeoLean.Scientific.Measures
import GeoLean.Statistics.ImportanceMoment
import GeoLean.Wire.Fields

/-! Independently selected scope for the original moment-based rare-event method. -/
namespace GeoLean.Statistics.ImportanceMomentSource

open GeoLean.General (SourceIndex)
open MeasureTheory ImportanceMoment

structure Scope where
  targetLaw : SourceIndex
  proposalLaw : SourceIndex
  event : SourceIndex
  densityWarrant : SourceIndex
  momentWarrant : SourceIndex
  enclosureRule : SourceIndex
  deriving DecidableEq

structure Declaration where
  scope : Scope
  count : ℕ
  secondMoment : ℚ
  radius : ℚ
  maximumRisk : ℚ
  deriving DecidableEq

def Declaration.failureUpper (declared : Declaration) : ℚ :=
  declared.secondMoment / ((declared.count : ℚ) * declared.radius ^ 2)

def Declaration.Valid (declared : Declaration) : Prop :=
  0 < declared.count ∧ 0 ≤ declared.secondMoment ∧ 0 < declared.radius ∧
    0 ≤ declared.maximumRisk ∧ declared.failureUpper ≤ declared.maximumRisk ∧ declared.maximumRisk ≤ 1

instance (declared : Declaration) : Decidable declared.Valid := by
  unfold Declaration.Valid
  infer_instance

structure RiskReport where
  declared : Declaration
  failureUpper : ℚ

structure Certificate (selected : Declaration) (reported : RiskReport) : Type where
  original_scope : reported.declared = selected
  valid : selected.Valid
  original_bound : reported.failureUpper = selected.failureUpper

inductive Failure where
  | requestRejected
  | reportRejected
  | scopeMismatch
  | invalidPolicy
  | boundMismatch
  deriving DecidableEq, Repr

def check (selected : Declaration) (reported : RiskReport) : Except Failure (Certificate selected reported) :=
  if scope : reported.declared = selected then
    if valid : selected.Valid then
      if risk : reported.failureUpper = selected.failureUpper then
        .ok ⟨scope, valid, risk⟩
      else .error .boundMismatch
    else .error .invalidPolicy
  else .error .scopeMismatch

/-- All mathematical premises refer to the same original target, proposal,
event and numerical procedure. A producer or verifier must establish them. -/
structure Interpretation {Ω : Type*} [MeasurableSpace Ω] (selected : Declaration) where
  originals : Scope
  exact_scope : originals = selected.scope
  target : Measure Ω
  target_probability : IsProbabilityMeasure target
  proposal : Measure Ω
  proposal_probability : IsProbabilityMeasure proposal
  event : Set Ω
  density : EventDensity target proposal event
  square_integrable : MemLp density.weight 2 proposal
  second_moment : (∫ x, (density.weight x) ^ 2 ∂proposal) ≤ (selected.secondMoment : ℝ)
  lower : Fin selected.count → (Fin selected.count → Ω) → ℝ
  upper : Fin selected.count → (Fin selected.count → Ω) → ℝ
  enclosure : ∀ i sample, lower i sample ≤ density.draw i sample ∧ density.draw i sample ≤ upper i sample

def Interpretation.failure {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (interpretation : Interpretation (Ω := Ω) selected) : Set (Fin selected.count → Ω) :=
  {sample | ¬ (max 0 (numericalLower interpretation.lower selected.radius sample) ≤
      interpretation.target.real interpretation.event ∧ interpretation.target.real interpretation.event ≤
    min 1 (numericalUpper interpretation.upper selected.radius sample))}

theorem Certificate.conditional_coverage {Ω : Type*} [MeasurableSpace Ω]
    {selected : Declaration} {reported : RiskReport}
    (checked : Certificate selected reported) (interpretation : Interpretation (Ω := Ω) selected) :
    (Importance.samples interpretation.proposal selected.count).real interpretation.failure ≤
      (reported.failureUpper : ℝ) := by
  letI := interpretation.proposal_probability
  letI := interpretation.target_probability
  have positiveRadius : 0 < (selected.radius : ℝ) := by exact_mod_cast checked.valid.2.2.1
  have coverage := interpretation.density.enclosed_coverage interpretation.square_integrable
    checked.valid.1 positiveRadius interpretation.second_moment interpretation.lower interpretation.upper
    interpretation.enclosure
  simpa only [Interpretation.failure, checked.original_bound, Declaration.failureUpper, Rat.cast_div,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using coverage

theorem Certificate.within_risk_budget {selected : Declaration} {reported : RiskReport}
    (checked : Certificate selected reported) : reported.failureUpper ≤ selected.maximumRisk :=
  checked.original_bound ▸ checked.valid.2.2.2.2.1

open GeoLean.Wire

private def source? (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let bytes ← Fields.natural? 9223372036854775807 (← Fields.field? fields "bytes")
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes⟩

private def rational := Fields.rational? 256

private def scope? (value : Value) : Option Scope := do
  let fields ← Fields.object? ["target_law", "proposal_law", "event", "density", "moment", "enclosure"] value
  return ⟨← source? (← Fields.field? fields "target_law"), ← source? (← Fields.field? fields "proposal_law"),
    ← source? (← Fields.field? fields "event"), ← source? (← Fields.field? fields "density"),
    ← source? (← Fields.field? fields "moment"), ← source? (← Fields.field? fields "enclosure")⟩

def decodeDeclaration (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["scope", "count", "second_moment", "radius", "maximum_risk"] value
  return ⟨← scope? (← Fields.field? fields "scope"),
    ← Fields.natural? 65535 (← Fields.field? fields "count"),
    ← rational (← Fields.field? fields "second_moment"), ← rational (← Fields.field? fields "radius"),
    ← rational (← Fields.field? fields "maximum_risk")⟩

def decodeRequest (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["format", "declaration"] value
  Fields.literal? "geolean-importance-moment-request/1" (← Fields.field? fields "format")
  decodeDeclaration (← Fields.field? fields "declaration")

def decodeRiskReport (value : Value) : Option RiskReport := do
  let fields ← Fields.object? ["format", "declaration", "failure_upper"] value
  Fields.literal? "geolean-importance-moment-risk/1" (← Fields.field? fields "format")
  return ⟨← decodeDeclaration (← Fields.field? fields "declaration"),
    ← rational (← Fields.field? fields "failure_upper")⟩

structure OriginalCertificate (requestBytes reportBytes : List UInt8) (limits : Limits) where
  selected : Declaration
  reported : RiskReport
  original_request : Fields.decodeBytes decodeRequest requestBytes limits = some selected
  original_report : Fields.decodeBytes decodeRiskReport reportBytes limits = some reported
  checked : Certificate selected reported

def replay (requestBytes reportBytes : List UInt8) (limits : Limits) :
    Except Failure (OriginalCertificate requestBytes reportBytes limits) :=
  match requestExact : Fields.decodeBytes decodeRequest requestBytes limits with
  | none => .error .requestRejected
  | some selected =>
    match reportExact : Fields.decodeBytes decodeRiskReport reportBytes limits with
    | none => .error .reportRejected
    | some reported =>
      (check selected reported).map (fun checked => ⟨selected, reported, requestExact, reportExact, checked⟩)

theorem OriginalCertificate.original_documents {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes reportBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some certificate.selected) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodeRiskReport value = some certificate.reported) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_report⟩

theorem OriginalCertificate.conditional_coverage {Ω : Type*} [MeasurableSpace Ω]
    {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes reportBytes limits)
    (interpretation : Interpretation (Ω := Ω) certificate.selected) :
    (Importance.samples interpretation.proposal certificate.selected.count).real interpretation.failure ≤
      (certificate.reported.failureUpper : ℝ) :=
  certificate.checked.conditional_coverage interpretation

#print axioms Certificate.conditional_coverage
#print axioms Certificate.within_risk_budget
#print axioms OriginalCertificate.original_documents
#print axioms OriginalCertificate.conditional_coverage

end GeoLean.Statistics.ImportanceMomentSource
