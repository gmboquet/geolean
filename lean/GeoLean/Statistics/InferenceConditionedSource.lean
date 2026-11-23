import GeoLean.Statistics.InferenceTargetSource
import GeoLean.Statistics.FiniteConditioningProposal
import GeoLean.Statistics.IdentifiedSetTarget

/-! Original conditioned-result profiles tied to their specific native meanings. -/
namespace GeoLean.Statistics.InferenceConditionedSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget (Request Conditioning BoundClaim)
open GeoLean.Statistics.InferenceTargetSource
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire

inductive Computation where
  | exact
  | proposal (proposal run finiteError numericalError : SourceIndex)
  deriving DecidableEq

structure Bayesian where
  query : SourceIndex
  estimate : ℚ
  numericalRadius : ℚ
  computation : Computation
  deriving DecidableEq

inductive InverseStatus where
  | feasible
  | infeasible
  deriving DecidableEq

structure Inversion where
  solutions : SourceIndex
  status : InverseStatus
  deriving DecidableEq

structure Identified where
  lower : ℚ
  upper : ℚ
  lowerKind : BoundClaim
  upperKind : BoundClaim
  deriving DecidableEq

inductive Profile where
  | bayesian (value : Bayesian)
  | inverse (value : Inversion)
  | identified (value : Identified)
  deriving DecidableEq

private def reference? (fields : List (String × Value)) (name : String) : Option SourceIndex := do
  decodeSourceReference (← Fields.field? fields name)

private abbrev rational? := Fields.rational? 256

private def computation? (value : Value) : Option Computation := do
  let .object fields := value | none
  match ← Fields.field? fields "kind" with
  | .string "exact" =>
    let _ ← Fields.object? ["kind"] value
    return .exact
  | .string "proposal" =>
    let fields ← Fields.object? ["kind", "proposal", "run", "finite_error", "numerical_error"] value
    return .proposal (← reference? fields "proposal") (← reference? fields "run")
      (← reference? fields "finite_error") (← reference? fields "numerical_error")
  | _ => none

private def inverseStatus? : Value → Option InverseStatus
  | .string "feasible" => some .feasible
  | .string "infeasible" => some .infeasible
  | _ => none

private def boundClaim? : Value → Option BoundClaim
  | .string "outer" => some .outer
  | .string "sharp" => some .sharp
  | .string "attained" => some .attained
  | _ => none

def decodeProfile (value : Value) : Option Profile := do
  let .object fields := value | none
  match ← Fields.field? fields "kind" with
  | .string "bayesian" =>
    let fields ← Fields.object? ["kind", "query", "estimate", "numeric_radius", "computation"] value
    let estimate ← rational? (← Fields.field? fields "estimate")
    let radius ← rational? (← Fields.field? fields "numeric_radius")
    guard (0 ≤ radius)
    return .bayesian ⟨← reference? fields "query", estimate, radius, ← computation? (← Fields.field? fields "computation")⟩
  | .string "inverse" =>
    let fields ← Fields.object? ["kind", "solutions", "status"] value
    return .inverse ⟨← reference? fields "solutions", ← inverseStatus? (← Fields.field? fields "status")⟩
  | .string "identified" =>
    let fields ← Fields.object? ["kind", "lower", "upper", "lower_kind", "upper_kind"] value
    let lower ← rational? (← Fields.field? fields "lower")
    let upper ← rational? (← Fields.field? fields "upper")
    guard (lower ≤ upper)
    return .identified ⟨lower, upper, ← boundClaim? (← Fields.field? fields "lower_kind"),
      ← boundClaim? (← Fields.field? fields "upper_kind")⟩
  | _ => none

private def Bayesian.Valid (bayesian : Bayesian) : Prop :=
  match bayesian.computation with
  | .exact => 0 ≤ bayesian.estimate ∧ bayesian.estimate ≤ 1 ∧ bayesian.numericalRadius = 0
  | .proposal .. => 0 ≤ bayesian.numericalRadius

instance (bayesian : Bayesian) : Decidable bayesian.Valid := by
  unfold Bayesian.Valid
  split <;> infer_instance

def Profile.Matches (profile : Profile) (selected : Request) : Prop :=
  match profile, selected.target with
  | .bayesian result, .posterior .. => result.query = selected.estimand ∧ result.Valid
  | .inverse _, .deterministicInverse .. => True
  | .identified result, .causal _ _ _ lower upper => result.lowerKind = lower ∧ result.upperKind = upper
  | _, _ => False

instance (profile : Profile) (selected : Request) : Decidable (profile.Matches selected) := by
  unfold Profile.Matches
  split <;> infer_instance

def decodePacket : Value → Option (ResultPacket Profile) :=
  decodeResultPacket "geolean-inference-conditioned-result/1" decodeProfile

def replay {requestBytes : List UInt8} {limits : Limits}
    (request : RequestCertificate requestBytes limits) (resultBytes : List UInt8) :
    Except Failure (ResultCertificate decodePacket Profile.Matches request resultBytes) :=
  replayResult decodePacket Profile.Matches request resultBytes

open FiniteConditioning

inductive RuleMeaning {Observation Summary : Type*} : Conditioning → Selection Observation Summary → Type _
  | full (original : SourceIndex) (observation : Observation) : RuleMeaning (.full original) (.full observation)
  | summary (mapOriginal summaryOriginal : SourceIndex) (map : Observation → Summary) (observed : Summary) :
      RuleMeaning (.summary mapOriginal summaryOriginal) (.summary map observed)
  | approximate (mapOriginal summaryOriginal discrepancyOriginal : SourceIndex) (map : Observation → Summary)
      (observed : Summary) (discrepancy : Summary → Summary → ℚ) (tolerance : ℚ) :
      RuleMeaning (.approximate mapOriginal summaryOriginal discrepancyOriginal tolerance)
        (.approximate map observed discrepancy tolerance)

section PosteriorMeaning

variable {Parameter Observation Summary : Type*} [Fintype Parameter] [Fintype Observation]
  [DecidableEq Observation] [DecidableEq Summary]
variable {joint : Joint Parameter Observation} {rule : Selection Observation Summary}

inductive Calculation (profile : Bayesian) (posterior : Posterior joint rule)
    (query : Finset Parameter) where
  | exact (mode : profile.computation = .exact)
      (estimate : profile.estimate = posterior.query query) (radius : profile.numericalRadius = 0)
  | proposal (run : RunEstimate posterior query)
      (mode : profile.computation =
        .proposal run.proposalOriginal run.runOriginal run.finiteErrorWarrant run.numericalWarrant)
      (estimate : profile.estimate = run.reported) (radius : profile.numericalRadius = run.totalError)

theorem Calculation.encloses {profile : Bayesian} {posterior : Posterior joint rule} {query : Finset Parameter}
    (calculation : Calculation profile posterior query) :
    |posterior.query query - profile.estimate| ≤ profile.numericalRadius := by
  cases calculation with
  | exact mode estimate radius => simp [estimate, radius]
  | proposal run mode estimate radius => simpa only [estimate, radius] using run.covers

structure BayesianMeaning (selected : Request) (profile : Bayesian) (joint : Joint Parameter Observation)
    (rule : Selection Observation Summary) where
  law : SourceIndex
  simulator : SourceIndex
  prior : SourceIndex
  conditioning : Conditioning
  exact_target : selected.target = .posterior law simulator prior conditioning
  exact_rule : RuleMeaning conditioning rule
  exact_query : profile.query = selected.estimand
  query : Finset Parameter
  posterior : Posterior joint rule
  calculation : Calculation profile posterior query

theorem replayed_bayesian_encloses {requestBytes resultBytes : List UInt8} {limits : Limits}
    {request : RequestCertificate requestBytes limits} (result : ResultCertificate decodePacket Profile.Matches request resultBytes)
    {profile : Bayesian} (decoded : result.packet.profile = .bayesian profile)
    (meaning : BayesianMeaning request.selected profile joint rule) :
    result.packet.profile = .bayesian profile ∧
      |meaning.posterior.query meaning.query - profile.estimate| ≤ profile.numericalRadius :=
  ⟨decoded, meaning.calculation.encloses⟩

end PosteriorMeaning

open IdentifiedSetTarget

def InverseStatus.Holds {Model : Type*} (solutions : Set Model) : InverseStatus → Prop
  | .feasible => solutions.Nonempty
  | .infeasible => solutions = ∅

structure InverseMeaning {Model Reading : Type*} (selected : Request)
    (profile : Inversion) (analysis : Inverse Model Reading) where
  forward : SourceIndex
  compatibleClass : SourceIndex
  measurements : SourceIndex
  exact_target : selected.target = .deterministicInverse forward compatibleClass measurements
  solutionsOriginal : SourceIndex
  exact_original : profile.solutions = solutionsOriginal
  reported : Set Model
  exact_solutions : reported = analysis.solutions
  status : profile.status.Holds reported

theorem replayed_deterministic_inverse {Model Reading : Type*} {requestBytes resultBytes : List UInt8}
    {limits : Limits} {request : RequestCertificate requestBytes limits}
    (result : ResultCertificate decodePacket Profile.Matches request resultBytes) {profile : Inversion}
    (decoded : result.packet.profile = .inverse profile) {analysis : Inverse Model Reading}
    (meaning : InverseMeaning request.selected profile analysis) :
    result.packet.profile = .inverse profile ∧
      (∀ model, model ∈ meaning.reported ↔ model ∈ analysis.admissible ∧ analysis.forward model ∈ analysis.measurements) ∧
      profile.status.Holds analysis.solutions := by
  refine ⟨decoded, ?_, ?_⟩
  · intro model
    rw [meaning.exact_solutions, analysis.solution_iff]
  · rw [← meaning.exact_solutions]
    exact meaning.status

structure IdentifiedMeaning {Model ObservedLaw : Type*} (selected : Request)
    (profile : Identified) (analysis : Causal Model ObservedLaw) where
  compatibleClass : SourceIndex
  observedLaw : SourceIndex
  intervention : SourceIndex
  exact_target : selected.target =
    .causal compatibleClass observedLaw intervention profile.lowerKind profile.upperKind
  nonempty : analysis.compatible.Nonempty
  lower : LowerConclusion analysis.identified (profile.lower : ℝ) profile.lowerKind
  upper : UpperConclusion analysis.identified (profile.upper : ℝ) profile.upperKind

theorem replayed_identified_scope {Model ObservedLaw : Type*} {requestBytes resultBytes : List UInt8}
    {limits : Limits} {request : RequestCertificate requestBytes limits}
    (result : ResultCertificate decodePacket Profile.Matches request resultBytes) {profile : Identified}
    (decoded : result.packet.profile = .identified profile) {analysis : Causal Model ObservedLaw}
    (meaning : IdentifiedMeaning request.selected profile analysis) :
    result.packet.profile = .identified profile ∧
      LowerConclusion analysis.identified (profile.lower : ℝ) profile.lowerKind ∧
      UpperConclusion analysis.identified (profile.upper : ℝ) profile.upperKind ∧
      ∀ model ∈ analysis.compatible, analysis.effect model ∈ Set.Icc (profile.lower : ℝ) (profile.upper : ℝ) :=
  ⟨decoded, meaning.lower, meaning.upper,
    fun _ compatible => Causal.effect_enclosed meaning.lower meaning.upper compatible⟩

#print axioms Calculation.encloses
#print axioms replayed_bayesian_encloses
#print axioms replayed_deterministic_inverse
#print axioms replayed_identified_scope

end GeoLean.Statistics.InferenceConditionedSource
