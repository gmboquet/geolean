import GeoLean.Statistics.InferenceTargetSource
import GeoLean.Statistics.ObservationalLearnedTarget
import GeoLean.Statistics.MetaAnalysisTarget
import GeoLean.Statistics.EquivalenceTarget

/-! Original result correspondence for observed, learned, pooled and tested targets. -/
namespace GeoLean.Statistics.InferenceEvidenceSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget (Request)
open GeoLean.Statistics.InferenceTargetSource
open GeoLean.Statistics.JointProxyInference (Band)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference decodeBand)
open GeoLean.Wire
open MeasureTheory

structure Observed where
  population : SourceIndex
  support : SourceIndex
  band : Band
  deriving DecidableEq

structure Predicted where
  population : SourceIndex
  predictor : SourceIndex
  loss : SourceIndex
  observedRows : List SourceIndex
  band : Band
  deriving DecidableEq

structure StudyReference where
  study : SourceIndex
  genealogy : SourceIndex
  finding : Option SourceIndex
  event : Option SourceIndex
  deriving DecidableEq

def StudyReference.fromRow (row : MetaAnalysisTarget.Row) : StudyReference :=
  let finding := match row.finding with
    | .observed original _ _ => some original
    | .missing => none
  ⟨row.study.original, row.study.genealogy, finding, row.threat⟩

structure Pooled where
  roster : SourceIndex
  law : SourceIndex
  rows : List StudyReference
  band : Band
  conditionalRisk : ℚ
  deriving DecidableEq

structure Tested where
  registration : SourceIndex
  coverage : SourceIndex
  band : Band
  verdict : EquivalenceTarget.Verdict
  risk : ℚ
  deriving DecidableEq

inductive Profile where
  | observed (value : Observed)
  | predicted (value : Predicted)
  | pooled (value : Pooled)
  | tested (value : Tested)
  deriving DecidableEq

private def reference? (fields : List (String × Value)) (name : String) : Option SourceIndex := do
  decodeSourceReference (← Fields.field? fields name)

private def optionalReference? : Value → Option (Option SourceIndex)
  | .null => some none
  | value => (decodeSourceReference value).map some

private def orderedBand? (fields : List (String × Value)) : Option Band := do
  let band ← decodeBand (← Fields.field? fields "band")
  guard band.Ordered
  return band

private def risk? (fields : List (String × Value)) (name : String) : Option ℚ := do
  let value ← Fields.rational? 256 (← Fields.field? fields name)
  guard (0 ≤ value ∧ value ≤ 1)
  return value

private def study? (value : Value) : Option StudyReference := do
  let fields ← Fields.object? ["study", "genealogy", "finding", "event"] value
  let finding ← optionalReference? (← Fields.field? fields "finding")
  let event ← optionalReference? (← Fields.field? fields "event")
  guard (finding.isSome = event.isSome)
  return ⟨← reference? fields "study", ← reference? fields "genealogy", finding, event⟩

private def verdict? : Value → Option EquivalenceTarget.Verdict
  | .string "null_rejected" => some .nullRejected
  | .string "null_unresolved" => some .nullUnresolved
  | .string "equivalent" => some .equivalent
  | .string "outside_equivalence" => some .outsideEquivalence
  | .string "equivalence_unresolved" => some .equivalenceUnresolved
  | _ => none

def decodeProfile (value : Value) : Option Profile := do
  let .object root := value | none
  match ← Fields.field? root "kind" with
  | .string "observed" =>
    let fields ← Fields.object? ["kind", "population", "support", "band"] value
    return .observed ⟨← reference? fields "population", ← reference? fields "support", ← orderedBand? fields⟩
  | .string "predicted" =>
    let fields ← Fields.object? ["kind", "population", "predictor", "loss", "observed_rows", "band"] value
    return .predicted ⟨← reference? fields "population", ← reference? fields "predictor",
      ← reference? fields "loss", ← Fields.array? decodeSourceReference (← Fields.field? fields "observed_rows"),
      ← orderedBand? fields⟩
  | .string "pooled" =>
    let fields ← Fields.object? ["kind", "roster", "law", "rows", "band", "conditional_risk"] value
    return .pooled ⟨← reference? fields "roster", ← reference? fields "law",
      ← Fields.array? study? (← Fields.field? fields "rows"), ← orderedBand? fields,
      ← risk? fields "conditional_risk"⟩
  | .string "tested" =>
    let fields ← Fields.object? ["kind", "registration", "coverage", "band", "verdict", "risk"] value
    return .tested ⟨← reference? fields "registration", ← reference? fields "coverage", ← orderedBand? fields,
      ← verdict? (← Fields.field? fields "verdict"), ← risk? fields "risk"⟩
  | _ => none

def Profile.Matches (profile : Profile) (selected : Request) : Prop :=
  match profile, selected.target with
  | .observed result, .observational _ population support =>
    result.population = population ∧ result.support = support
  | .predicted result, .learned _ predictor population loss =>
    result.population = population ∧ result.predictor = predictor ∧ result.loss = loss ∧ result.observedRows.Nodup
  | .pooled result, .metaAnalysis roster law _ =>
    result.roster = roster ∧ result.law = law ∧ result.rows ≠ [] ∧ (result.rows.map StudyReference.study).Nodup
  | .tested result, .hypothesis _ _ registration comparison =>
    result.registration = registration ∧ result.verdict = EquivalenceTarget.decideInterval result.band comparison
  | _, _ => False

instance (profile : Profile) (selected : Request) : Decidable (profile.Matches selected) := by
  unfold Profile.Matches
  split <;> infer_instance

def decodePacket : Value → Option (ResultPacket Profile) :=
  decodeResultPacket "geolean-inference-evidence-result/1" decodeProfile

variable {requestBytes resultBytes : List UInt8} {limits : Limits}
variable {request : RequestCertificate requestBytes limits}

def replay (request : RequestCertificate requestBytes limits) (resultBytes : List UInt8) :
    Except Failure (ResultCertificate decodePacket Profile.Matches request resultBytes) :=
  replayResult decodePacket Profile.Matches request resultBytes

theorem replayed_observational_estimate {Record : Type*} [MeasurableSpace Record]
    (certificate : ResultCertificate decodePacket Profile.Matches request resultBytes)
    {profile : Observed} (decoded : certificate.packet.profile = .observed profile)
    (meaning : ObservationalLearnedTarget.Observational Record request.selected)
    (enclosure : ∀ record ∈ meaning.population.support, profile.band.Contains (meaning.reading record)) :
    certificate.packet.profile = .observed profile ∧ profile.band.Contains meaning.target :=
  ⟨decoded, meaning.enclosed_at_selected_support profile.band enclosure⟩

theorem replayed_predictive_risk {Record Feature Response Prediction : Type*} [MeasurableSpace Record]
    (certificate : ResultCertificate decodePacket Profile.Matches request resultBytes)
    {profile : Predicted} (decoded : certificate.packet.profile = .predicted profile)
    (meaning : ObservationalLearnedTarget.Learned Record Feature Response Prediction request.selected)
    (roles : profile.observedRows = meaning.observed)
    (enclosure : ∀ record ∈ meaning.population.support, profile.band.Contains (meaning.score record)) :
    certificate.packet.profile = .predicted profile ∧ profile.band.Contains meaning.risk ∧
      ∀ original ∈ profile.observedRows, original ∈ meaning.partitions.heldOut ∧
        original ∉ meaning.partitions.fitting ++ meaning.partitions.calibration := by
  refine ⟨decoded, meaning.risk_enclosed_on_evaluation_population profile.band enclosure, ?_⟩
  intro original observed
  rw [roles] at observed
  exact meaning.observed_is_protected observed

theorem replayed_pooled_risk {Ω : Type*} [MeasurableSpace Ω]
    (certificate : ResultCertificate decodePacket Profile.Matches request resultBytes)
    {profile : Pooled} (decoded : certificate.packet.profile = .pooled profile)
    {plan : MetaAnalysisTarget.Plan request.selected} (report : MetaAnalysisTarget.Report plan)
    {risk : DependentRiskSource.Declaration} (meaning : MetaAnalysisTarget.Interpretation Ω report risk)
    (validRisk : risk.Valid)
    (rows : profile.rows = report.rows.map StudyReference.fromRow)
    (band : profile.band = report.pooledBand) (budget : profile.conditionalRisk = risk.total) :
    certificate.packet.profile = .pooled profile ∧ profile.rows = report.rows.map StudyReference.fromRow ∧
      Risk.Bound meaning.law.law {world | ¬ profile.band.Contains (meaning.target world)} (profile.conditionalRisk : ℝ) := by
  refine ⟨decoded, rows, ?_⟩
  rw [band, budget]
  exact meaning.conditional_pooled_failure validRisk

theorem replayed_hypothesis_assertion {Ω : Type*} [MeasurableSpace Ω]
    (certificate : ResultCertificate decodePacket Profile.Matches request resultBytes)
    {profile : Tested} (decoded : certificate.packet.profile = .tested profile)
    (experiment : EquivalenceTarget.Experiment Ω request.selected) (observedWorld : Ω)
    (band : profile.band = experiment.interval observedWorld)
    (warrant : profile.coverage = experiment.coverageWarrant)
    (risk : profile.risk = experiment.risk) :
    certificate.packet.profile = .tested profile ∧ profile.coverage = experiment.coverageWarrant ∧
      profile.verdict = experiment.verdict observedWorld ∧
      Risk.Bound experiment.law
        {world | ¬ EquivalenceTarget.Asserts experiment.effect experiment.comparison (experiment.verdict world)}
        (profile.risk : ℝ) := by
  have corresponds := certificate.same_profile
  rw [decoded] at corresponds
  unfold Profile.Matches at corresponds
  rw [experiment.exact_target] at corresponds
  change profile.registration = experiment.registration ∧
    profile.verdict = EquivalenceTarget.decideInterval profile.band experiment.comparison at corresponds
  refine ⟨decoded, warrant, ?_, ?_⟩
  · rw [band] at corresponds
    exact corresponds.2
  · rw [risk]
    exact experiment.conditional_assertion_failure

#print axioms replayed_observational_estimate
#print axioms replayed_predictive_risk
#print axioms replayed_pooled_risk
#print axioms replayed_hypothesis_assertion

end GeoLean.Statistics.InferenceEvidenceSource
