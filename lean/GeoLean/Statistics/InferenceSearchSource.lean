import GeoLean.Statistics.InferenceTargetSource
import GeoLean.Statistics.OptimizationTarget
import GeoLean.Statistics.StreamingTarget

/-! Original optimization and streaming output linked to checked native evidence. -/
namespace GeoLean.Statistics.InferenceSearchSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget (Request)
open GeoLean.Statistics.InferenceTargetSource
open GeoLean.Statistics.JointProxyInference (Band)
open GeoLean.Statistics.StatisticalProgram (Stopping)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference decodeBand decodeStopping)
open GeoLean.Wire
open MeasureTheory

structure NumericEstimate where
  original : SourceIndex
  computed : ℚ
  errorBound : ℚ
  deriving DecidableEq

structure SearchEstimate where
  original : SourceIndex
  lowerEstimate : ℚ
  searchError : ℚ
  deriving DecidableEq

inductive SearchVerdict where
  | met
  | adverse
  | unresolved
  deriving DecidableEq, Repr

structure SearchResult where
  termination : SourceIndex
  candidate : NumericEstimate
  global : Option SearchEstimate
  peer : Option NumericEstimate
  verdict : SearchVerdict
  deriving DecidableEq

def SearchResult.expectedVerdict (result : SearchResult) (requested : ℚ) : SearchVerdict :=
  if result.global.any (fun bound =>
      decide (result.candidate.computed + result.candidate.errorBound -
        (bound.lowerEstimate - bound.searchError) ≤ requested)) then .met
  else if result.peer.any (fun peer =>
      decide (requested < result.candidate.computed - result.candidate.errorBound -
        (peer.computed + peer.errorBound))) then .adverse
  else .unresolved

structure WindowResult where
  window : SourceIndex
  clock : SourceIndex
  cutoff : ℕ
  attempted : ℕ
  retained : ℕ
  trace : SourceIndex
  stopping : Stopping
  band : Band
  issuedSlot : Option SourceIndex
  conditionalRisk : ℚ
  deriving DecidableEq

inductive Profile where
  | search (value : SearchResult)
  | stream (value : WindowResult)
  deriving DecidableEq

private def reference? (fields : List (String × Value)) (name : String) : Option SourceIndex := do
  decodeSourceReference (← Fields.field? fields name)

private def optional? {α : Type} (decode : Value → Option α) : Value → Option (Option α)
  | .null => some none
  | value => (decode value).map some

private def rational? (fields : List (String × Value)) (name : String) : Option ℚ := do
  Fields.rational? 256 (← Fields.field? fields name)

private def numeric? (value : Value) : Option NumericEstimate := do
  let fields ← Fields.object? ["original", "computed", "error"] value
  let errorBound ← rational? fields "error"
  guard (0 ≤ errorBound)
  return ⟨← reference? fields "original", ← rational? fields "computed", errorBound⟩

private def global? (value : Value) : Option SearchEstimate := do
  let fields ← Fields.object? ["original", "lower_estimate", "search_error"] value
  let errorBound ← rational? fields "search_error"
  guard (0 ≤ errorBound)
  return ⟨← reference? fields "original", ← rational? fields "lower_estimate", errorBound⟩

private def verdict? : Value → Option SearchVerdict
  | .string "met" => some .met
  | .string "adverse" => some .adverse
  | .string "unresolved" => some .unresolved
  | _ => none

def decodeProfile (value : Value) : Option Profile := do
  let .object fields := value | none
  match ← Fields.field? fields "kind" with
  | .string "search" =>
    let fields ← Fields.object? ["kind", "termination", "candidate", "global", "peer", "verdict"] value
    return .search ⟨← reference? fields "termination", ← numeric? (← Fields.field? fields "candidate"),
      ← optional? global? (← Fields.field? fields "global"), ← optional? numeric? (← Fields.field? fields "peer"),
      ← verdict? (← Fields.field? fields "verdict")⟩
  | .string "stream" =>
    let fields ← Fields.object? ["kind", "window", "clock", "cutoff", "attempted", "retained", "trace", "stopping",
      "band", "issued_slot", "conditional_risk"] value
    let attempted ← Fields.natural? 2147483647 (← Fields.field? fields "attempted")
    let retained ← Fields.natural? 2147483647 (← Fields.field? fields "retained")
    let issued ← optional? decodeSourceReference (← Fields.field? fields "issued_slot")
    let band ← decodeBand (← Fields.field? fields "band")
    let risk ← rational? fields "conditional_risk"
    guard (attempted ≤ retained ∧ (issued.isSome = true → 0 < attempted) ∧ band.Ordered ∧ 0 ≤ risk ∧ risk ≤ 1)
    return .stream ⟨← reference? fields "window", ← reference? fields "clock",
      ← Fields.natural? 9223372036854775807 (← Fields.field? fields "cutoff"), attempted, retained,
      ← reference? fields "trace", ← decodeStopping (← Fields.field? fields "stopping"), band, issued, risk⟩
  | _ => none

def Profile.Matches (profile : Profile) (selected : Request) : Prop :=
  match profile, selected.target with
  | .search result, .optimization _ _ _ requestedGap => result.verdict = result.expectedVerdict requestedGap
  | .stream result, .streaming _ window _ stopping => result.window = window ∧ result.stopping = stopping
  | _, _ => False

instance (profile : Profile) (selected : Request) : Decidable (profile.Matches selected) := by
  unfold Profile.Matches
  split <;> infer_instance

def decodePacket : Value → Option (ResultPacket Profile) :=
  decodeResultPacket "geolean-inference-search-result/1" decodeProfile

variable {requestBytes resultBytes : List UInt8} {limits : Limits}
variable {request : RequestCertificate requestBytes limits}

def replay (request : RequestCertificate requestBytes limits) (resultBytes : List UInt8) :
    Except Failure (ResultCertificate decodePacket Profile.Matches request resultBytes) :=
  replayResult decodePacket Profile.Matches request resultBytes

section Optimization

variable {Domain : Type*} {selected : Request} {plan : OptimizationTarget.Plan Domain selected}

def NumericEstimate.fromEvaluation (evaluation : OptimizationTarget.Evaluation plan) : NumericEstimate :=
  ⟨evaluation.numericalWarrant, evaluation.computed, evaluation.numericalError⟩

def SearchEstimate.fromBound (bound : OptimizationTarget.GlobalBound plan) : SearchEstimate :=
  ⟨bound.original, bound.lowerEstimate, bound.searchError⟩

def SearchVerdict.fromAssessment {report : OptimizationTarget.Report plan} :
    OptimizationTarget.Assessment report → SearchVerdict
  | .met _ => .met
  | .adverse _ => .adverse
  | .unresolved => .unresolved

def SearchResult.fromReport (report : OptimizationTarget.Report plan) : SearchResult :=
  ⟨report.termination, NumericEstimate.fromEvaluation report.candidate,
    report.global.map SearchEstimate.fromBound, report.peer.map NumericEstimate.fromEvaluation,
    SearchVerdict.fromAssessment (OptimizationTarget.assess report)⟩

def SearchVerdict.Holds (report : OptimizationTarget.Report plan) : SearchVerdict → Prop
  | .met => ∀ point ∈ plan.feasible,
      plan.score report.candidate.point - plan.score point ≤ (plan.requestedGap : ℝ)
  | .adverse => ∃ peer ∈ plan.feasible,
      (plan.requestedGap : ℝ) < plan.score report.candidate.point - plan.score peer
  | .unresolved => True

theorem SearchVerdict.from_assessment_sound {report : OptimizationTarget.Report plan}
    (assessment : OptimizationTarget.Assessment report) : (fromAssessment assessment).Holds report := by
  cases assessment with
  | met proof => exact proof
  | adverse proof => exact proof
  | unresolved => trivial

theorem replayed_optimization {plan : OptimizationTarget.Plan Domain request.selected}
    (certificate : ResultCertificate decodePacket Profile.Matches request resultBytes)
    {profile : SearchResult} (decoded : certificate.packet.profile = .search profile)
    (report : OptimizationTarget.Report plan) (same : profile = SearchResult.fromReport report) :
    certificate.packet.profile = .search profile ∧ profile.verdict.Holds report := by
  refine ⟨decoded, ?_⟩
  rw [same]
  exact SearchVerdict.from_assessment_sound (OptimizationTarget.assess report)

end Optimization

def WindowResult.fromRun {selected : Request} (run : StreamingTarget.Run selected) : WindowResult :=
  ⟨run.window.original, run.window.clock, run.original.trace.decisionAt, run.original.trace.attempted,
    run.original.report.retained, run.original.requested.trace, run.original.trace.stopping,
    run.original.report.band, run.original.trace.issuedSlot, run.original.report.conditionalRiskUpper⟩

theorem replayed_streaming_fixed {Ω : Type*} [MeasurableSpace Ω]
    (certificate : ResultCertificate decodePacket Profile.Matches request resultBytes)
    {profile : WindowResult} (decoded : certificate.packet.profile = .stream profile)
    {run : StreamingTarget.Run request.selected} (same : profile = WindowResult.fromRun run)
    {process : StreamingTarget.Process Ω run} (fixed : StreamingTarget.Fixed process) :
    certificate.packet.profile = .stream profile ∧
      profile.cutoff = run.original.trace.decisionAt ∧
      Risk.Bound process.law {world | process.misses fixed.time world} (profile.conditionalRisk : ℝ) := by
  refine ⟨decoded, ?_, ?_⟩
  · rw [same]
    rfl
  · rw [same]
    exact fixed.coverage

theorem replayed_streaming_stopped {Ω : Type*} [MeasurableSpace Ω]
    (certificate : ResultCertificate decodePacket Profile.Matches request resultBytes)
    {profile : WindowResult} (decoded : certificate.packet.profile = .stream profile)
    {run : StreamingTarget.Run request.selected} (same : profile = WindowResult.fromRun run)
    {process : StreamingTarget.Process Ω run} (registered : StreamingTarget.Registered process) :
    certificate.packet.profile = .stream profile ∧
      profile.attempted = registered.time registered.observedWorld + 1 ∧
      Risk.Bound process.law {world | process.misses (registered.time world) world} (profile.conditionalRisk : ℝ) := by
  refine ⟨decoded, ?_, ?_⟩
  · rw [same]
    exact registered.observation.exact_attempt.symm
  · rw [same]
    exact registered.failure_at_selected_stop

theorem replayed_stream_without_issuance
    (certificate : ResultCertificate decodePacket Profile.Matches request resultBytes)
    {profile : WindowResult} (decoded : certificate.packet.profile = .stream profile)
    {run : StreamingTarget.Run request.selected} (same : profile = WindowResult.fromRun run)
    (noIssue : profile.issuedSlot = none) :
    certificate.packet.profile = .stream profile ∧ run.original.trace.issuedSlot = none := by
  rw [same] at noIssue
  exact ⟨decoded, noIssue⟩

#print axioms SearchVerdict.from_assessment_sound
#print axioms replayed_optimization
#print axioms replayed_streaming_fixed
#print axioms replayed_streaming_stopped
#print axioms replayed_stream_without_issuance

end GeoLean.Statistics.InferenceSearchSource
