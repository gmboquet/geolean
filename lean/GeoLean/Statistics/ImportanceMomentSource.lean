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

structure DrawBracket where
  ordinal : ℕ
  original : SourceIndex
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

inductive Interval where
  | empty
  | closed (lower upper : ℚ)
  deriving DecidableEq

def Interval.Contains : Interval → ℚ → Prop
  | .empty, _ => False
  | .closed lower upper, x => lower ≤ x ∧ x ≤ upper

def Interval.clip (lower upper : ℚ) : Interval :=
  if max 0 lower ≤ min 1 upper then .closed (max 0 lower) (min 1 upper) else .empty

theorem Interval.clip_contains (lower upper x : ℚ) :
    (Interval.clip lower upper).Contains x ↔ (max 0 lower ≤ x ∧ x ≤ min 1 upper) := by
  unfold Interval.clip
  split
  · rfl
  · rename_i disordered
    simp only [Interval.Contains, false_iff]
    exact fun ⟨first, last⟩ => disordered (first.trans last)

structure ObservedReport where
  declared : Declaration
  draws : List DrawBracket
  interval : Interval

def ObservedReport.Ordered (record : ObservedReport) (count : ℕ) : Prop :=
  record.draws.map DrawBracket.ordinal = List.range count ∧
  (record.draws.map DrawBracket.original).Nodup ∧
  ∀ draw ∈ record.draws, draw.lower ≤ draw.upper

instance (record : ObservedReport) (count : ℕ) : Decidable (record.Ordered count) := by
  unfold ObservedReport.Ordered
  infer_instance

def ObservedReport.lowerMean (record : ObservedReport) (count : ℕ) : ℚ :=
  (record.draws.map DrawBracket.lower).sum / (count : ℚ)

def ObservedReport.upperMean (record : ObservedReport) (count : ℕ) : ℚ :=
  (record.draws.map DrawBracket.upper).sum / (count : ℚ)

def ObservedReport.recompute (record : ObservedReport) (selected : Declaration) : Interval :=
  Interval.clip (record.lowerMean selected.count - selected.radius) (record.upperMean selected.count + selected.radius)

structure ObservedCertificate (selected : Declaration) (record : ObservedReport) : Type where
  exact_scope : record.declared = selected
  admitted : selected.Valid
  exact_draws : record.Ordered selected.count
  exact_interval : record.interval = record.recompute selected

theorem ObservedCertificate.realized_interval {selected : Declaration} {record : ObservedReport}
    (certificate : ObservedCertificate selected record) (value : ℚ) :
    record.interval.Contains value ↔
      max 0 (record.lowerMean selected.count - selected.radius) ≤ value ∧
        value ≤ min 1 (record.upperMean selected.count + selected.radius) := by
  rw [certificate.exact_interval, ObservedReport.recompute, Interval.clip_contains]

theorem ObservedCertificate.draw_count {selected : Declaration} {record : ObservedReport}
    (certificate : ObservedCertificate selected record) : record.draws.length = selected.count := by
  simpa only [List.length_map, List.length_range] using congrArg List.length certificate.exact_draws.1

inductive ObservedFailure where
  | requestRejected
  | reportRejected
  | scopeMismatch
  | invalidPolicy
  | drawMismatch
  | intervalMismatch
  deriving DecidableEq, Repr

def checkObserved (selected : Declaration) (record : ObservedReport) :
    Except ObservedFailure (ObservedCertificate selected record) :=
  if scope : record.declared = selected then
    if admitted : selected.Valid then
      if draws : record.Ordered selected.count then
        if interval : record.interval = record.recompute selected then
          .ok ⟨scope, admitted, draws, interval⟩
        else .error .intervalMismatch
      else .error .drawMismatch
    else .error .invalidPolicy
  else .error .scopeMismatch

private def draw? (value : Value) : Option DrawBracket := do
  let fields ← Fields.object? ["ordinal", "original", "lower", "upper"] value
  return ⟨← Fields.natural? 65535 (← Fields.field? fields "ordinal"),
    ← source? (← Fields.field? fields "original"),
    ← rational (← Fields.field? fields "lower"), ← rational (← Fields.field? fields "upper")⟩

private def interval? : Value → Option Interval
  | .string "empty" => some .empty
  | value => do
    let fields ← Fields.object? ["lower", "upper"] value
    return .closed (← rational (← Fields.field? fields "lower"))
      (← rational (← Fields.field? fields "upper"))

def decodeObservedReport (value : Value) : Option ObservedReport := do
  let fields ← Fields.object? ["format", "declaration", "draws", "interval"] value
  Fields.literal? "geolean-importance-moment-observed/1" (← Fields.field? fields "format")
  return ⟨← decodeDeclaration (← Fields.field? fields "declaration"),
    ← Fields.array? draw? (← Fields.field? fields "draws"),
    ← interval? (← Fields.field? fields "interval")⟩

structure OriginalObservedCertificate (requestBytes reportBytes : List UInt8) (limits : Limits) where
  selected : Declaration
  report : ObservedReport
  original_request : Fields.decodeBytes decodeRequest requestBytes limits = some selected
  original_report : Fields.decodeBytes decodeObservedReport reportBytes limits = some report
  checked : ObservedCertificate selected report

def replayObserved (requestBytes reportBytes : List UInt8) (limits : Limits) :
    Except ObservedFailure (OriginalObservedCertificate requestBytes reportBytes limits) :=
  match requestExact : Fields.decodeBytes decodeRequest requestBytes limits with
  | none => .error .requestRejected
  | some selected =>
    match reportExact : Fields.decodeBytes decodeObservedReport reportBytes limits with
    | none => .error .reportRejected
    | some report =>
      (checkObserved selected report).map (fun checked => ⟨selected, report, requestExact, reportExact, checked⟩)

theorem OriginalObservedCertificate.original_documents {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalObservedCertificate requestBytes reportBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some certificate.selected) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodeObservedReport value = some certificate.report) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_report⟩

#print axioms Certificate.conditional_coverage
#print axioms Certificate.within_risk_budget
#print axioms OriginalCertificate.original_documents
#print axioms OriginalCertificate.conditional_coverage
#print axioms Interval.clip_contains
#print axioms ObservedCertificate.realized_interval
#print axioms ObservedCertificate.draw_count
#print axioms OriginalObservedCertificate.original_documents

end GeoLean.Statistics.ImportanceMomentSource
