import GeoLean.Statistics.PilotEndpointPortfolio
import GeoLean.Statistics.CheckpointCampaignSource
import GeoLean.Scientific.MeasureSource

/-! Original cohort, endpoint and outcome replay on the selected pilot scope. -/
namespace GeoLean.Statistics.PilotEndpointSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.PilotEndpointRisk
open GeoLean.Statistics.JointProxyInference (Band)
open GeoLean.Wire
open MeasureTheory

structure Result where
  registration : SourceIndex
  criterion : SourceIndex
  observation : SourceIndex
  decision : Decision
  deriving DecidableEq

def Result.ofCase (entry : Case) : Result :=
  ⟨entry.criterion.registration.original, entry.criterion.original, entry.observation.original, entry.decision⟩

structure Report where
  declaration : Declaration
  endpoints : List Result
  overall : Decision
  conditionalRiskUpper : ℚ
  deriving DecidableEq

private abbrev rational? := Fields.rational? 256
private abbrev count? := Fields.natural? 2147483647
private abbrev sequence? := Fields.natural? 9223372036854775807

private def optional? {α : Type} (decode : Value → Option α) : Value → Option (Option α)
  | .null => some none
  | value => (decode value).map some

private def source? (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let bytes ← sequence? (← Fields.field? fields "bytes")
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes⟩

private def domain? : Value → Option Domain
  | .string "flooding" => some .flooding
  | .string "carbon" => some .carbon
  | .string "operations" => some .operations
  | .string "historical" => some .historical
  | .string "wildfire" => some .wildfire
  | .string "bloom" => some .bloom
  | .string "river_formation" => some .riverFormation
  | .string "petroleum_formation" => some .petroleumFormation
  | _ => none

private def endpoint? : Value → Option Endpoint
  | .string "hydrologic_extreme" => some .hydrologicExtreme
  | .string "closing_stock" => some .closingStock
  | .string "directed_flux" => some .directedFlux
  | .string "operating_risk" => some .operatingRisk
  | .string "historical_prediction" => some .historicalPrediction
  | .string "fire_occurrence" => some .fireOccurrence
  | .string "fire_no_event" => some .fireNoEvent
  | .string "fire_conditional_spread" => some .fireConditionalSpread
  | .string "bloom_species" => some .bloomSpecies
  | .string "bloom_toxin" => some .bloomToxin
  | .string "bloom_no_event" => some .bloomNoEvent
  | .string "river_pathway" => some .riverPathway
  | .string "river_timing" => some .riverTiming
  | .string "reservoir_charge" => some .reservoirCharge
  | .string "dry_hole" => some .dryHole
  | _ => none

private def regime? (value : Value) : Option Regime := do
  let fields ← Fields.object? ["domain", "original", "lead_hours"] value
  return ⟨← domain? (← Fields.field? fields "domain"), ← source? (← Fields.field? fields "original"),
    ← optional? count? (← Fields.field? fields "lead_hours")⟩

private def control? : Value → Option Control
  | .string "event" => some .event
  | .string "no_event" => some .noEvent
  | _ => none

private def heldOut? (physical : CheckpointCampaign.Roster) (value : Value) : Option HeldOut := do
  let fields ← Fields.object? ["block", "regime", "control"] value
  let reference ← source? (← Fields.field? fields "block")
  let block ← physical.protectedBlocks.find? (fun entry => entry.original == reference)
  return ⟨block, ← regime? (← Fields.field? fields "regime"), ← control? (← Fields.field? fields "control")⟩

private def registration? (value : Value) : Option Registration := do
  let fields ← Fields.object? ["original", "regime", "endpoint", "support"] value
  return ⟨← source? (← Fields.field? fields "original"), ← regime? (← Fields.field? fields "regime"),
    ← endpoint? (← Fields.field? fields "endpoint"), ← Fields.array? source? (← Fields.field? fields "support")⟩

private def direction? : Value → Option Direction
  | .string "at_least" => some .atLeast
  | .string "at_most" => some .atMost
  | _ => none

private def stopping? (value : Value) : Option Stopping := do
  let .object fields := value | none
  match ← Fields.field? fields "kind" with
  | .string "fixed" =>
    let exact ← Fields.object? ["kind", "count", "original"] value
    return .fixed (← count? (← Fields.field? exact "count")) (← source? (← Fields.field? exact "original"))
  | .string "registered" =>
    let exact ← Fields.object? ["kind", "rule", "time_uniform_warrant"] value
    return .registered (← source? (← Fields.field? exact "rule"))
      (← source? (← Fields.field? exact "time_uniform_warrant"))
  | _ => none

private def authority? (value : Value) : Option Authority := do
  let .object fields := value | none
  match ← Fields.field? fields "kind" with
  | .string "frequentist" =>
    let exact ← Fields.object? ["kind", "law", "procedure", "warrant"] value
    return .frequentist (← source? (← Fields.field? exact "law")) (← source? (← Fields.field? exact "procedure"))
      (← source? (← Fields.field? exact "warrant"))
  | .string "posterior" =>
    let exact ← Fields.object? ["kind", "law", "model"] value
    return .posterior (← source? (← Fields.field? exact "law")) (← source? (← Fields.field? exact "model"))
  | .string "descriptive" =>
    let _ ← Fields.object? ["kind"] value
    return .descriptive
  | _ => none

private abbrev metric? := GeoLean.Scientific.MeasureSource.type?

private def criterion? (value : Value) : Option Criterion := do
  let fields ← Fields.object? ["original", "registration", "metric", "direction", "threshold", "minimum_blocks",
    "power_original", "frozen_at", "stopping", "law", "procedure", "coverage_warrant"] value
  return ⟨← source? (← Fields.field? fields "original"), ← registration? (← Fields.field? fields "registration"),
    ← metric? (← Fields.field? fields "metric"), ← direction? (← Fields.field? fields "direction"),
    ← rational? (← Fields.field? fields "threshold"), ← count? (← Fields.field? fields "minimum_blocks"),
    ← source? (← Fields.field? fields "power_original"), ← sequence? (← Fields.field? fields "frozen_at"),
    ← stopping? (← Fields.field? fields "stopping"), ← source? (← Fields.field? fields "law"),
    ← source? (← Fields.field? fields "procedure"), ← source? (← Fields.field? fields "coverage_warrant")⟩

private def band? (value : Value) : Option Band := do
  let fields ← Fields.object? ["lower", "upper"] value
  return ⟨← rational? (← Fields.field? fields "lower"), ← rational? (← Fields.field? fields "upper")⟩

private def observation? (value : Value) : Option Observation := do
  let fields ← Fields.object? ["original", "criterion_original", "registration_original", "metric", "power_original",
    "first_exposure", "observed_at", "stopping", "observed_blocks", "authority", "estimate"] value
  return ⟨← source? (← Fields.field? fields "original"), ← source? (← Fields.field? fields "criterion_original"),
    ← source? (← Fields.field? fields "registration_original"), ← metric? (← Fields.field? fields "metric"),
    ← source? (← Fields.field? fields "power_original"), ← optional? sequence? (← Fields.field? fields "first_exposure"),
    ← sequence? (← Fields.field? fields "observed_at"), ← stopping? (← Fields.field? fields "stopping"),
    ← Fields.array? source? (← Fields.field? fields "observed_blocks"), ← authority? (← Fields.field? fields "authority"),
    ← optional? band? (← Fields.field? fields "estimate")⟩

private def threatKind? : Value → Option ThreatKind
  | .string "numerical" => some .numerical
  | .string "sampling" => some .sampling
  | .string "calibration" => some .calibration
  | .string "forcing" => some .forcing
  | .string "rare_event" => some .rareEvent
  | .string "execution" => some .execution
  | .string "selection" => some .selection
  | _ => none

private def threat? (value : Value) : Option Threat := do
  let fields ← Fields.object? ["kind", "original"] value
  return ⟨← threatKind? (← Fields.field? fields "kind"), ← source? (← Fields.field? fields "original")⟩

private def case? (value : Value) : Option Case := do
  let fields ← Fields.object? ["criterion", "observation", "threats"] value
  return ⟨← criterion? (← Fields.field? fields "criterion"), ← observation? (← Fields.field? fields "observation"),
    ← Fields.array? threat? (← Fields.field? fields "threats")⟩

private def scope? (value : Value) : Option Scope := do
  let fields ← Fields.object? ["study", "candidate", "law", "assessment_procedure"] value
  return ⟨← source? (← Fields.field? fields "study"), ← source? (← Fields.field? fields "candidate"),
    ← source? (← Fields.field? fields "law"), ← source? (← Fields.field? fields "assessment_procedure")⟩

def decodeDeclaration (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["originals", "cohort", "physical", "regimes", "held_out", "cases", "risk"] value
  let scope ← scope? (← Fields.field? fields "originals")
  let cohort ← source? (← Fields.field? fields "cohort")
  let physical ← CheckpointCampaignSource.decodeRoster (← Fields.field? fields "physical")
  let regimes ← Fields.array? regime? (← Fields.field? fields "regimes")
  let heldOut ← Fields.array? (heldOut? physical) (← Fields.field? fields "held_out")
  let endpoints ← Fields.array? case? (← Fields.field? fields "cases")
  let risk ← DependentRiskSource.decodeDeclaration (← Fields.field? fields "risk")
  return ⟨scope, ⟨cohort, physical, regimes, heldOut, endpoints.map (fun entry => entry.criterion.registration)⟩,
    endpoints, risk⟩

def decodeRequest (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["format", "declaration"] value
  Fields.literal? "geolean-pilot-endpoint-risk-request/1" (← Fields.field? fields "format")
  decodeDeclaration (← Fields.field? fields "declaration")

private def decision? : Value → Option Decision
  | .string "pass" => some .pass
  | .string "adverse" => some .adverse
  | .string "open" => some .unresolved
  | _ => none

private def result? (value : Value) : Option Result := do
  let fields ← Fields.object? ["registration", "criterion", "observation", "decision"] value
  return ⟨← source? (← Fields.field? fields "registration"), ← source? (← Fields.field? fields "criterion"),
    ← source? (← Fields.field? fields "observation"), ← decision? (← Fields.field? fields "decision")⟩

def decodeReport (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "declaration", "endpoint_decisions", "overall", "conditional_risk_upper"] value
  Fields.literal? "geolean-pilot-endpoint-risk-report/1" (← Fields.field? fields "format")
  return ⟨← decodeDeclaration (← Fields.field? fields "declaration"),
    ← Fields.array? result? (← Fields.field? fields "endpoint_decisions"), ← decision? (← Fields.field? fields "overall"),
    ← rational? (← Fields.field? fields "conditional_risk_upper")⟩

structure OriginalCertificate (requestBytes reportBytes : List UInt8) (limits : Limits) where
  selected : Declaration
  report : Report
  original_request : Fields.decodeBytes decodeRequest requestBytes limits = some selected
  original_report : Fields.decodeBytes decodeReport reportBytes limits = some report
  exact_scope : report.declaration = selected
  valid : selected.Valid
  exact_results : report.endpoints = selected.cases.map Result.ofCase
  exact_decision : report.overall = selected.decision
  exact_risk : report.conditionalRiskUpper = selected.risk.total

inductive Failure where
  | requestRejected
  | reportRejected
  | scopeMismatch
  | invalidDeclaration
  | endpointsMismatch
  | decisionMismatch
  | riskMismatch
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
          if endpoints : report.endpoints = selected.cases.map Result.ofCase then
            if decision : report.overall = selected.decision then
              if risk : report.conditionalRiskUpper = selected.risk.total then
                .ok ⟨selected, report, requestExact, reportExact, scope, valid, endpoints, decision, risk⟩
              else .error .riskMismatch
            else .error .decisionMismatch
          else .error .endpointsMismatch
        else .error .invalidDeclaration
      else .error .scopeMismatch

theorem OriginalCertificate.original_documents {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes reportBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some certificate.selected) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodeReport value = some certificate.report) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_report⟩

theorem OriginalCertificate.conditional_joint_failure {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes reportBytes limits) {Ω : Type*} [MeasurableSpace Ω]
    (meaning : Interpretation Ω certificate.selected) (passed : certificate.report.overall = .pass) :
    Risk.Bound meaning.jointRisk.law meaning.missedEndpoint (certificate.report.conditionalRiskUpper : ℝ) := by
  rw [certificate.exact_risk]
  exact meaning.joint_failure_upper certificate.valid (certificate.exact_decision.symm.trans passed)

#print axioms OriginalCertificate.original_documents
#print axioms OriginalCertificate.conditional_joint_failure

end GeoLean.Statistics.PilotEndpointSource
