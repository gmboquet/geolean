import GeoLean.Statistics.DiscoveryIdentification
import GeoLean.Statistics.StatisticalProgramReplay

/-! Original discovery request, realized search and distinct result projections. -/
namespace GeoLean.Statistics.DiscoverySignificanceSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.DiscoverySignificance
open GeoLean.Statistics.JointProxyInference (Band)
open GeoLean.Statistics.StatisticalProgramReplay (decodeBand decodeSourceReference)
open GeoLean.Wire
open MeasureTheory

structure ExpectedProjection where
  computation : SourceIndex
  estimate : ℚ
  numericError : ℚ
  band : Band
  deriving DecidableEq

inductive OriginProjection where
  | archive (archive : SourceIndex)
  | acquired (collector operator reviewer custody review measurement acquisition release : SourceIndex)
  deriving DecidableEq

structure ObservedProjection where
  analysis : SourceIndex
  origin : OriginProjection
  estimates : List TailEstimate
  allocation : DependentRiskSource.Declaration
  tailUpper : ℚ
  significant : Bool
  deriving DecidableEq

inductive Result where
  | expected (result : ExpectedProjection)
  | observed (result : ObservedProjection)
  | unresolved (reason : SourceIndex)
  deriving DecidableEq

structure EntityScope where
  selection : SourceIndex
  competingClass : SourceIndex
  adequacy : SourceIndex
  measurement : SourceIndex
  prediction : SourceIndex
  deriving DecidableEq

inductive EntityProjection where
  | identified (scope : EntityScope) (entity discrimination : SourceIndex)
  | ambiguous (scope : EntityScope) (first second rival : SourceIndex)
  deriving DecidableEq

structure Packet where
  run : Run
  result : Result
  entity : Option EntityProjection
  deriving DecidableEq

private abbrev rational? := Fields.rational? 256
private abbrev tick? := Fields.natural? 9223372036854775807

private def ref? (fields : List (String × Value)) (name : String) : Option SourceIndex := do
  decodeSourceReference (← Fields.field? fields name)

private def originals? (value : Value) : Option Originals := do
  let fields ← Fields.object? ["experiment", "candidate", "null", "alternative", "statistic", "nuisance_class",
    "dependence", "calibration"] value
  return ⟨← ref? fields "experiment", ← ref? fields "candidate", ← ref? fields "null", ← ref? fields "alternative",
    ← ref? fields "statistic", ← ref? fields "nuisance_class", ← ref? fields "dependence", ← ref? fields "calibration"⟩

private def direction? : Value → Option TailDirection
  | .string "upper" => some .upper
  | .string "lower" => some .lower
  | .string "two_sided" => some .twoSided
  | _ => none

private def cell? (value : Value) : Option Cell := do
  let fields ← Fields.object? ["original", "event", "test", "direction", "threshold"] value
  return ⟨← ref? fields "original", ← ref? fields "event", ← ref? fields "test",
    ← direction? (← Fields.field? fields "direction"), ← rational? (← Fields.field? fields "threshold")⟩

private def scope? (value : Value) : Option Scope := do
  let .object root := value | none
  match ← Fields.field? root "kind" with
  | .string "local" =>
    let fields ← Fields.object? ["kind", "cell"] value
    return .local (← ref? fields "cell")
  | .string "global" =>
    let _ ← Fields.object? ["kind"] value
    return .global
  | _ => none

private def mode? (value : Value) : Option Mode := do
  let .object root := value | none
  match ← Fields.field? root "kind" with
  | .string "expected" =>
    let fields ← Fields.object? ["kind", "design", "simulator", "alternative_law"] value
    return .expected (← ref? fields "design") (← ref? fields "simulator") (← ref? fields "alternative_law")
  | .string "observed" =>
    let fields ← Fields.object? ["kind", "measurement", "acquisition", "release", "released_at"] value
    return .observed (← ref? fields "measurement") (← ref? fields "acquisition") (← ref? fields "release")
      (← tick? (← Fields.field? fields "released_at"))
  | _ => none

def decodeDeclaration (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["format", "originals", "search_roster", "cells", "scope", "mode", "frozen_at", "alpha"] value
  Fields.literal? "geolean-discovery-request/1" (← Fields.field? fields "format")
  return ⟨← originals? (← Fields.field? fields "originals"), ← ref? fields "search_roster",
    ← Fields.array? cell? (← Fields.field? fields "cells"), ← scope? (← Fields.field? fields "scope"),
    ← mode? (← Fields.field? fields "mode"), ← tick? (← Fields.field? fields "frozen_at"),
    ← rational? (← Fields.field? fields "alpha")⟩

private def disposition? (value : Value) : Option Disposition := do
  let .object root := value | none
  match ← Fields.field? root "kind" with
  | .string "computed" =>
    let fields ← Fields.object? ["kind", "output", "statistic"] value
    return .computed (← ref? fields "output") (← rational? (← Fields.field? fields "statistic"))
  | .string "unavailable" =>
    let fields ← Fields.object? ["kind", "reason"] value
    return .unavailable (← ref? fields "reason")
  | _ => none

private def row? (value : Value) : Option Row := do
  let fields ← Fields.object? ["cell", "capture", "opened_at", "available_at", "disposition"] value
  return ⟨← cell? (← Fields.field? fields "cell"), ← ref? fields "capture",
    ← tick? (← Fields.field? fields "opened_at"), ← tick? (← Fields.field? fields "available_at"),
    ← disposition? (← Fields.field? fields "disposition")⟩

private def run? (value : Value) : Option Run := do
  let fields ← Fields.object? ["selected", "original", "exposed", "first_open", "finished", "rows"] value
  return ⟨← decodeDeclaration (← Fields.field? fields "selected"), ← ref? fields "original",
    ← mode? (← Fields.field? fields "exposed"), ← tick? (← Fields.field? fields "first_open"),
    ← tick? (← Fields.field? fields "finished"), ← Fields.array? row? (← Fields.field? fields "rows")⟩

private def origin? (value : Value) : Option OriginProjection := do
  let .object root := value | none
  match ← Fields.field? root "kind" with
  | .string "archive" =>
    let fields ← Fields.object? ["kind", "archive"] value
    return .archive (← ref? fields "archive")
  | .string "acquired" =>
    let fields ← Fields.object? ["kind", "collector", "operator", "reviewer", "custody", "review", "measurement",
      "acquisition", "release"] value
    return .acquired (← ref? fields "collector") (← ref? fields "operator") (← ref? fields "reviewer")
      (← ref? fields "custody") (← ref? fields "review") (← ref? fields "measurement")
      (← ref? fields "acquisition") (← ref? fields "release")
  | _ => none

private def tail? (value : Value) : Option TailEstimate := do
  let fields ← Fields.object? ["row", "computation", "estimate", "numeric_error"] value
  return ⟨← row? (← Fields.field? fields "row"), ← ref? fields "computation",
    ← rational? (← Fields.field? fields "estimate"), ← rational? (← Fields.field? fields "numeric_error")⟩

private def result? (value : Value) : Option Result := do
  let .object root := value | none
  match ← Fields.field? root "kind" with
  | .string "expected" =>
    let fields ← Fields.object? ["kind", "computation", "estimate", "numeric_error", "band"] value
    return .expected ⟨← ref? fields "computation", ← rational? (← Fields.field? fields "estimate"),
      ← rational? (← Fields.field? fields "numeric_error"), ← decodeBand (← Fields.field? fields "band")⟩
  | .string "observed" =>
    let fields ← Fields.object? ["kind", "analysis", "origin", "estimates", "allocation", "tail_upper", "significant"] value
    let .bool significant ← Fields.field? fields "significant" | none
    return .observed ⟨← ref? fields "analysis", ← origin? (← Fields.field? fields "origin"),
      ← Fields.array? tail? (← Fields.field? fields "estimates"),
      ← DependentRiskSource.decodeDeclaration (← Fields.field? fields "allocation"),
      ← rational? (← Fields.field? fields "tail_upper"), significant⟩
  | .string "unresolved" =>
    let fields ← Fields.object? ["kind", "reason"] value
    return .unresolved (← ref? fields "reason")
  | _ => none

private def entityScope? (value : Value) : Option EntityScope := do
  let fields ← Fields.object? ["selection", "competing_class", "adequacy", "measurement", "prediction"] value
  return ⟨← ref? fields "selection", ← ref? fields "competing_class", ← ref? fields "adequacy",
    ← ref? fields "measurement", ← ref? fields "prediction"⟩

private def entity? (value : Value) : Option (Option EntityProjection) :=
  match value with
  | .null => some none
  | .object root => do
    match ← Fields.field? root "kind" with
    | .string "identified" =>
      let fields ← Fields.object? ["kind", "scope", "entity", "discrimination"] value
      return some (.identified (← entityScope? (← Fields.field? fields "scope"))
        (← ref? fields "entity") (← ref? fields "discrimination"))
    | .string "ambiguous" =>
      let fields ← Fields.object? ["kind", "scope", "first", "second", "rival"] value
      return some (.ambiguous (← entityScope? (← Fields.field? fields "scope"))
        (← ref? fields "first") (← ref? fields "second") (← ref? fields "rival"))
    | _ => none
  | _ => none

def decodePacket (value : Value) : Option Packet := do
  let fields ← Fields.object? ["format", "run", "result", "entity"] value
  Fields.literal? "geolean-discovery-result/1" (← Fields.field? fields "format")
  return ⟨← run? (← Fields.field? fields "run"), ← result? (← Fields.field? fields "result"),
    ← entity? (← Fields.field? fields "entity")⟩

def OriginProjection.Matches (origin : OriginProjection) (mode : Mode) : Prop :=
  match origin, mode with
  | .archive _, .observed .. => True
  | .acquired collector operator reviewer _ _ measurement acquisition release,
      .observed selectedMeasurement selectedAcquisition selectedRelease _ =>
    collector ≠ operator ∧ reviewer ≠ collector ∧ reviewer ≠ operator ∧
    measurement = selectedMeasurement ∧ acquisition = selectedAcquisition ∧ release = selectedRelease
  | _, _ => False

instance (origin : OriginProjection) (mode : Mode) : Decidable (origin.Matches mode) := by
  unfold OriginProjection.Matches
  split <;> infer_instance

def selectedUpper (estimates : List TailEstimate) (risk : DependentRiskSource.Declaration) : Scope → ℚ
  | .local _ => ((estimates.head?).map (fun estimate => estimate.band.upper)).getD 1
  | .global => min 1 risk.total

def ObservedProjection.Valid (projection : ObservedProjection) (request : Declaration) (run : Run) : Prop :=
  projection.origin.Matches request.mode ∧
    projection.estimates.map TailEstimate.row = run.rows ∧
    (∀ estimate ∈ projection.estimates, estimate.row.Computed ∧ 0 ≤ estimate.numericError ∧ estimate.band.Ordered) ∧
    projection.allocation.Valid ∧ projection.allocation.law = request.originals.dependence ∧
    projection.allocation.uses = request.selectedCells.map Cell.event ∧
    projection.tailUpper = selectedUpper projection.estimates projection.allocation request.scope ∧
    projection.significant = decide (projection.tailUpper ≤ request.alpha ∧ ∃ row ∈ run.rows, row.Crossed)

instance (projection : ObservedProjection) (request : Declaration) (run : Run) :
    Decidable (projection.Valid request run) := by
  unfold ObservedProjection.Valid
  infer_instance

def Result.Valid (requested : Declaration) (run : Run) : Result → Prop
  | .expected result =>
    (match requested.mode with | .expected .. => True | _ => False) ∧
    0 ≤ result.numericError ∧ result.band.Ordered ∧ result.band = probabilityBand result.estimate result.numericError
  | .observed result => result.Valid requested run
  | .unresolved _ => True

instance (result : Result) (requested : Declaration) (run : Run) : Decidable (result.Valid requested run) := by
  cases result with
  | expected projection =>
    unfold Result.Valid
    cases requested.mode <;> infer_instance
  | observed projection => exact inferInstanceAs (Decidable (projection.Valid requested run))
  | unresolved reason => exact inferInstanceAs (Decidable True)

def EntityProjection.Valid (requested : Declaration) (observed : ObservedProjection) : EntityProjection → Prop
  | .identified scope _ discrimination =>
    (match requested.mode with | .observed measurement .. => scope.measurement = measurement | _ => False) ∧
      discrimination ≠ observed.analysis
  | .ambiguous scope first second _ =>
    (match requested.mode with | .observed measurement .. => scope.measurement = measurement | _ => False) ∧
      first ≠ second

instance (entity : EntityProjection) (requested : Declaration) (observed : ObservedProjection) :
    Decidable (entity.Valid requested observed) := by
  cases entity <;> unfold EntityProjection.Valid <;> cases requested.mode <;> infer_instance

def Packet.ValidEntity (packet : Packet) (requested : Declaration) : Prop :=
  match packet.entity, packet.result with
  | none, _ => True
  | some entity, .observed description => entity.Valid requested description
  | _, _ => False

instance (packet : Packet) (requested : Declaration) : Decidable (packet.ValidEntity requested) := by
  unfold Packet.ValidEntity
  split <;> infer_instance

structure Certificate (requestBytes packetBytes : List UInt8) (limits : Limits) where
  selected : Declaration
  packet : Packet
  request_exact : Fields.decodeBytes decodeDeclaration requestBytes limits = some selected
  packet_exact : Fields.decodeBytes decodePacket packetBytes limits = some packet
  valid_request : selected.Valid
  valid_run : packet.run.Valid selected
  valid_result : packet.result.Valid selected packet.run
  valid_entity : packet.ValidEntity selected

inductive Failure where
  | requestRejected
  | packetRejected
  | invalidRequest
  | invalidRun
  | invalidResult
  | invalidEntity
  | nativeResultMismatch
  | nativeEntityMismatch
  deriving DecidableEq, Repr

def replay (requestBytes packetBytes : List UInt8) (limits : Limits) :
    Except Failure (Certificate requestBytes packetBytes limits) :=
  match requestExact : Fields.decodeBytes decodeDeclaration requestBytes limits with
  | none => .error .requestRejected
  | some selected =>
    if requestValid : selected.Valid then
      match packetExact : Fields.decodeBytes decodePacket packetBytes limits with
      | none => .error .packetRejected
      | some packet =>
        if runValid : packet.run.Valid selected then
          if resultValid : packet.result.Valid selected packet.run then
            if entityValid : packet.ValidEntity selected then
              .ok ⟨selected, packet, requestExact, packetExact, requestValid, runValid, resultValid, entityValid⟩
            else .error .invalidEntity
          else .error .invalidResult
        else .error .invalidRun
    else .error .invalidRequest

/-- Accept the reported projections of an independently selected native calculation. -/
def Certificate.bindNative {requestBytes packetBytes : List UInt8} {limits : Limits}
    (certificate : Certificate requestBytes packetBytes limits)
    (result : Result) (entity : Option EntityProjection) :
    Except Failure {verified : Certificate requestBytes packetBytes limits //
      verified.packet.result = result ∧ verified.packet.entity = entity} :=
  if sameResult : certificate.packet.result = result then
    if sameEntity : certificate.packet.entity = entity then .ok ⟨certificate, sameResult, sameEntity⟩
    else .error .nativeEntityMismatch
  else .error .nativeResultMismatch

theorem Certificate.original_documents {requestBytes packetBytes : List UInt8} {limits : Limits}
    (certificate : Certificate requestBytes packetBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeDeclaration value = some certificate.selected) ∧
    (∃ value, Grammar.ByteDocument packetBytes value ∧ Grammar.Admissible limits packetBytes value ∧
      decodePacket value = some certificate.packet) :=
  ⟨Fields.decodeBytes_sound certificate.request_exact, Fields.decodeBytes_sound certificate.packet_exact⟩

variable {requestBytes packetBytes : List UInt8} {limits : Limits}
variable {Ω Nuisance : Type*} [MeasurableSpace Ω]

def ExpectedProjection.fromPerformance {request : Declaration} {run : Run}
    (meaning : ExpectedPerformance Ω request run) : ExpectedProjection :=
  ⟨meaning.computation, meaning.estimate, meaning.numericError, probabilityBand meaning.estimate meaning.numericError⟩

theorem Certificate.expected_detection
    (certificate : Certificate requestBytes packetBytes limits)
    (meaning : ExpectedPerformance Ω certificate.selected certificate.packet.run)
    {result : ExpectedProjection} (decoded : certificate.packet.result = .expected result)
    (projection : result = ExpectedProjection.fromPerformance meaning) :
    certificate.packet.result = .expected result ∧ result.band.Contains (meaning.law.real meaning.detects) := by
  refine ⟨decoded, ?_⟩
  rw [projection]
  exact meaning.anticipated_detection

def OriginProjection.fromEvidence {measurement acquisition release : SourceIndex} :
    ObservationOrigin measurement acquisition release → OriginProjection
  | .publishedModelReplay archiveOriginal => .archive archiveOriginal
  | .independentlyAcquired witness =>
    .acquired witness.collector witness.analysisOperator witness.reviewer witness.custodyOriginal witness.reviewOriginal
      witness.measuredOriginal witness.acquisitionOriginal witness.releaseOriginal

def ObservedProjection.fromTail {request : Declaration} {run : Run} (observed : ObservedEvidence request run)
    (tail : TailReport request run) : ObservedProjection :=
  let upper := selectedUpper tail.estimates tail.allocation request.scope
  ⟨observed.analysis, OriginProjection.fromEvidence observed.origin, tail.estimates, tail.allocation, upper,
    decide (upper ≤ request.alpha ∧ ∃ row ∈ run.rows, row.Crossed)⟩

theorem Certificate.conditional_observed_significance
    (certificate : Certificate requestBytes packetBytes limits)
    {observed : ObservedEvidence certificate.selected certificate.packet.run}
    {tail : TailReport certificate.selected certificate.packet.run}
    (claim : ObservedSignificance observed tail) (meaning : NullMeaning Nuisance Ω tail)
    {result : ObservedProjection} (decoded : certificate.packet.result = .observed result)
    (projection : result = ObservedProjection.fromTail observed tail) (issued : result.significant = true)
    (nuisance : meaning.nuisances) :
    certificate.packet.result = .observed result ∧
    result.origin = OriginProjection.fromEvidence observed.origin ∧ result.significant = true ∧
    Risk.Bound (meaning.hypothesisLaw nuisance).law (claim.referenceEvent meaning nuisance)
      (certificate.selected.alpha : ℝ) := by
  refine ⟨decoded, ?_, issued, claim.conditional_null_bound meaning nuisance⟩
  rw [projection]
  rfl

variable {Model Reading : Type*}
variable {request : Declaration} {run : Run} {observed : ObservedEvidence request run}

def EntityScope.fromProblem (problem : EntityProblem Model Reading observed) : EntityScope :=
  ⟨problem.selectionOriginal, problem.competingClass, problem.adequacyReview, problem.observationOriginal,
    problem.predictionRule⟩

theorem Certificate.identified_scope
    (certificate : Certificate requestBytes packetBytes limits)
    {observed : ObservedEvidence certificate.selected certificate.packet.run}
    {problem : EntityProblem Model Reading observed} {entity : SourceIndex}
    (witness : Identification problem entity)
    (selected : certificate.packet.entity =
      some (.identified (EntityScope.fromProblem problem) entity witness.discriminationOriginal)) :
    certificate.packet.entity =
      some (.identified (EntityScope.fromProblem problem) entity witness.discriminationOriginal) ∧
    problem.possibleIdentities = {entity} :=
  ⟨selected, witness.exact_singleton⟩

theorem Certificate.ambiguous_scope
    (certificate : Certificate requestBytes packetBytes limits)
    {observed : ObservedEvidence certificate.selected certificate.packet.run}
    {problem : EntityProblem Model Reading observed} (witness : Ambiguity problem)
    (selected : certificate.packet.entity = some (.ambiguous (EntityScope.fromProblem problem)
      (problem.entity witness.first) (problem.entity witness.second) witness.rivalOriginal)) :
    certificate.packet.entity = some (.ambiguous (EntityScope.fromProblem problem)
      (problem.entity witness.first) (problem.entity witness.second) witness.rivalOriginal) ∧
    ∀ entity, ¬ Nonempty (Identification problem entity) :=
  ⟨selected, witness.refutes_identification⟩

#print axioms Certificate.original_documents
#print axioms Certificate.expected_detection
#print axioms Certificate.conditional_observed_significance
#print axioms Certificate.identified_scope
#print axioms Certificate.ambiguous_scope

end GeoLean.Statistics.DiscoverySignificanceSource
