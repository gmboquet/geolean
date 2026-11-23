import GeoLean.Statistics.FrontierInference
import GeoLean.Statistics.FrontierDerivative
import GeoLean.Statistics.FrontierModelRelation
import GeoLean.Statistics.FrontierHorizon
import GeoLean.Statistics.FrontierSchedule
import GeoLean.Statistics.InferenceConditionedSource

namespace GeoLean.FrontierClaimFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics
open GeoLean.Wire
open MeasureTheory
open scoped BigOperators MeasureTheory

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

private structure Inputs where
  selection : String
  request : String
  report : String
  referenceRequest : String
  referenceReport : String

private def Inputs.review (inputs : Inputs) := (FrontierClaim.replay (raw inputs.selection) limits).toOption

private def derivative (inputs : Inputs) : Option Unit := do
  let review ← inputs.review
  let primary ← (GeoLean.Dynamics.DerivativeMeaning.replay (raw inputs.request) (raw inputs.report) limits).toOption
  let reference ← (GeoLean.Dynamics.DerivativeMeaning.replay (raw inputs.referenceRequest) (raw inputs.referenceReport)
    limits).toOption
  let chosen := review.review
  let _ ← (FrontierDerivative.bind review primary reference chosen.scope.candidate chosen.scope.candidate
    chosen.primary chosen.reference).toOption
  guard (reference.packet.report.forwardError = 1 / 100 ∧ reference.packet.report.derivativeError = 1 / 5)

private def relation (inputs : Inputs) (expected : GeoLean.Dynamics.ModelRelationLimits.Report) : Option Unit := do
  let review ← inputs.review
  let primary ← (GeoLean.Dynamics.ModelRelationLimits.replay (raw inputs.request) (raw inputs.report) limits).toOption
  let reference ← (GeoLean.Dynamics.ModelRelationLimits.replay (raw inputs.referenceRequest) (raw inputs.referenceReport)
    limits).toOption
  let chosen := review.review
  let _ ← (FrontierModelRelation.bind review primary reference chosen.scope.candidate chosen.scope.candidate
    chosen.primary chosen.reference).toOption
  guard (reference.packet.report = expected)

private def horizon (inputs : Inputs) (expected : GeoLean.Dynamics.DoublingHorizon.Report) : Option Unit := do
  let review ← inputs.review
  let primary ← (GeoLean.Dynamics.DoublingHorizon.replay (raw inputs.request) (raw inputs.report) limits 32).toOption
  let reference ← (GeoLean.Dynamics.DoublingHorizon.replay (raw inputs.referenceRequest) (raw inputs.referenceReport)
    limits 32).toOption
  let chosen := review.review
  let _ ← (FrontierHorizon.bind review primary reference chosen.scope.candidate chosen.scope.candidate
    chosen.primary chosen.reference).toOption
  guard (reference.packet.report = expected)

private inductive ScheduledOutcome where
  | staticFeasible
  | staticInfeasible
  | temporalBounded (lower upper : ℚ)
  | temporalIncomplete

private def schedule (inputs : Inputs) (expected : ScheduledOutcome) : Option Unit := do
  let review ← inputs.review
  let primary ← (GeoLean.Dynamics.ScientificSchedule.Source.replay (raw inputs.request) (raw inputs.report) limits 256).toOption
  let reference ← (GeoLean.Dynamics.ScientificSchedule.Source.replay (raw inputs.referenceRequest) (raw inputs.referenceReport)
    limits 256).toOption
  let chosen := review.review
  let _ ← (FrontierSchedule.bind review primary reference chosen.scope.candidate chosen.scope.candidate
    chosen.primary chosen.reference).toOption
  match reference.report, expected with
  | .static _ _ (.solution left right), .staticFeasible => guard (left = 1 / 2 ∧ right = 1 / 2)
  | .static _ _ .infeasible, .staticInfeasible => return ()
  | .temporal report, .temporalBounded lower upper =>
    match report.summary with
    | .bounded actualLower actualUpper =>
      guard (actualLower = lower ∧ actualUpper = upper ∧ report.attempts.attempts.length = 2)
    | .incomplete => none
  | .temporal report, .temporalIncomplete =>
    match report.summary with
    | .incomplete => guard (report.attempts.attempts.length = 2)
    | .bounded .. => none
  | _, _ => none

open InferenceTargetSource InferenceConditionedSource FiniteConditioning

private def joint : Joint Bool Bool where
  mass parameter observed := if parameter = observed then 3 / 8 else 1 / 8
  nonnegative := by intro parameter observed; cases parameter <;> cases observed <;> norm_num
  normalized := by norm_num [Fintype.sum_bool]

private def conditioned : Posterior joint (Selection.full (Summary := Bool) true) := ⟨by decide +kernel⟩

theorem exact_full_data_probability : conditioned.query {true} = 3 / 4 := by decide +kernel

private def fullTarget : InferenceTarget.Target :=
  .posterior ⟨"sha256:02ffa7029c235852dadfa1138ec64d2e44f86460f0324dae3910b0dd8bafce71", 331⟩
    ⟨"sha256:5933bb2748e57efc387e7d76b45f347bdf1c8964a40da07b47328a734e60815f", 86⟩ ⟨"sha256:bb83ceab93b73fe47e78c4d2f14d9a2e7089fa1ea06be6ba7a0d316161632d4f", 71⟩
    (.full ⟨"sha256:60c837e7bc71712b5aa97019ba8d627535c522fc73ab150f383a02ac6f7ce17c", 150⟩)

private def FullMeaning (profile : Profile) (request : InferenceTarget.Request) : Prop :=
  request.target = fullTarget ∧ profile = .bayesian ⟨request.estimand, conditioned.query {true}, 0, .exact⟩

private instance (profile : Profile) (request : InferenceTarget.Request) : Decidable (FullMeaning profile request) := by
  unfold FullMeaning
  infer_instance

private def loadFinding {requestBytes reportBytes : List UInt8} (request : RequestCertificate requestBytes limits)
    (diagnostic : Bool) : Option (FrontierInference.Finding Profile FullMeaning request reportBytes) := do
  if diagnostic then
    let result ← (replayDiagnostic request reportBytes).toOption
    return .diagnostic result
  else
    let result ← (InferenceConditionedSource.replay request reportBytes).toOption
    if exact : FullMeaning result.packet.profile request.selected then return .analytical result exact else none

private def inference (inputs : Inputs) (diagnostic : Bool) : Option Unit := do
  let review ← inputs.review
  let primaryRequest ← (replayRequest (raw inputs.request) limits).toOption
  let referenceRequest ← (replayRequest (raw inputs.referenceRequest) limits).toOption
  let primary ← loadFinding (reportBytes := raw inputs.report) primaryRequest diagnostic
  let reference ← loadFinding (reportBytes := raw inputs.referenceReport) referenceRequest diagnostic
  let chosen := review.review
  let checked ← (FrontierInference.bind review primary reference chosen.primary chosen.reference
    chosen.scope.outputMeaning).toOption
  guard (checked.val.review.authority = if diagnostic then .descriptive else .conditionalMathematics)

private def derivativeInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/derivative/review.json"),
    (include_str "../../fixtures/frontier_claims/derivative/request.json"),
    (include_str "../../fixtures/frontier_claims/derivative/report.json"),
    (include_str "../../fixtures/frontier_claims/derivative/request.json"),
    (include_str "../../fixtures/frontier_claims/derivative/reference.json")⟩
#guard (derivative derivativeInput ).isSome

private def relation_finiteInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/relation-finite/review.json"),
    (include_str "../../fixtures/model_relation_limits/finite-request.json"),
    (include_str "../../fixtures/model_relation_limits/finite-packet.json"),
    (include_str "../../fixtures/model_relation_limits/finite-request.json"),
    (include_str "../../fixtures/frontier_claims/relation-finite/reference.json")⟩
#guard (relation relation_finiteInput (.evaluation (1 / 2))).isSome

private def relation_regulator_firstInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/relation-regulator-first/review.json"),
    (include_str "../../fixtures/model_relation_limits/regulator-first-request.json"),
    (include_str "../../fixtures/model_relation_limits/regulator-first-packet.json"),
    (include_str "../../fixtures/model_relation_limits/regulator-first-request.json"),
    (include_str "../../fixtures/frontier_claims/relation-regulator-first/reference.json")⟩
#guard (relation relation_regulator_firstInput (.limit (0 / 1))).isSome

private def relation_cutoff_firstInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/relation-cutoff-first/review.json"),
    (include_str "../../fixtures/model_relation_limits/cutoff-first-request.json"),
    (include_str "../../fixtures/model_relation_limits/cutoff-first-packet.json"),
    (include_str "../../fixtures/model_relation_limits/cutoff-first-request.json"),
    (include_str "../../fixtures/frontier_claims/relation-cutoff-first/reference.json")⟩
#guard (relation relation_cutoff_firstInput (.limit (1 / 1))).isSome

private def relation_static_feasibleInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/relation-static-feasible/review.json"),
    (include_str "../../fixtures/model_relation_limits/static-feasible-request.json"),
    (include_str "../../fixtures/model_relation_limits/static-feasible-packet.json"),
    (include_str "../../fixtures/model_relation_limits/static-feasible-request.json"),
    (include_str "../../fixtures/frontier_claims/relation-static-feasible/reference.json")⟩
#guard (relation relation_static_feasibleInput (.constraint (.solution (1 / 2) (1 / 2)))).isSome

private def relation_static_infeasibleInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/relation-static-infeasible/review.json"),
    (include_str "../../fixtures/model_relation_limits/static-infeasible-request.json"),
    (include_str "../../fixtures/model_relation_limits/static-infeasible-packet.json"),
    (include_str "../../fixtures/model_relation_limits/static-infeasible-request.json"),
    (include_str "../../fixtures/frontier_claims/relation-static-infeasible/reference.json")⟩
#guard (relation relation_static_infeasibleInput (.constraint .infeasible)).isSome

private def horizon_zero_orbitInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/horizon-zero-orbit/review.json"),
    (include_str "../../fixtures/doubling_horizon/zero-orbit-request.json"),
    (include_str "../../fixtures/doubling_horizon/zero-orbit-packet.json"),
    (include_str "../../fixtures/doubling_horizon/zero-orbit-request.json"),
    (include_str "../../fixtures/frontier_claims/horizon-zero-orbit/reference.json")⟩
#guard (horizon horizon_zero_orbitInput (.constantOrbit (0 / 1))).isSome

private def horizon_uniform_meanInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/horizon-uniform-mean/review.json"),
    (include_str "../../fixtures/doubling_horizon/uniform-mean-request.json"),
    (include_str "../../fixtures/doubling_horizon/uniform-mean-packet.json"),
    (include_str "../../fixtures/doubling_horizon/uniform-mean-request.json"),
    (include_str "../../fixtures/frontier_claims/horizon-uniform-mean/reference.json")⟩
#guard (horizon horizon_uniform_meanInput (.angularMean (1 / 2))).isSome

private def horizon_quarter_historyInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/horizon-quarter-history/review.json"),
    (include_str "../../fixtures/doubling_horizon/quarter-history-request.json"),
    (include_str "../../fixtures/doubling_horizon/quarter-history-packet.json"),
    (include_str "../../fixtures/doubling_horizon/quarter-history-request.json"),
    (include_str "../../fixtures/frontier_claims/horizon-quarter-history/reference.json")⟩
#guard (horizon horizon_quarter_historyInput (.history [(1 / 4), (1 / 2), (0 / 1)])).isSome

private def horizon_first_crossingInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/horizon-first-crossing/review.json"),
    (include_str "../../fixtures/doubling_horizon/first-crossing-request.json"),
    (include_str "../../fixtures/doubling_horizon/first-crossing-packet.json"),
    (include_str "../../fixtures/doubling_horizon/first-crossing-request.json"),
    (include_str "../../fixtures/frontier_claims/horizon-first-crossing/reference.json")⟩
#guard (horizon horizon_first_crossingInput (.firstHit (some 1))).isSome

private def horizon_trimmed_no_hitInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/horizon-trimmed-no-hit/review.json"),
    (include_str "../../fixtures/doubling_horizon/trimmed-no-hit-request.json"),
    (include_str "../../fixtures/doubling_horizon/trimmed-no-hit-packet.json"),
    (include_str "../../fixtures/doubling_horizon/trimmed-no-hit-request.json"),
    (include_str "../../fixtures/frontier_claims/horizon-trimmed-no-hit/reference.json")⟩
#guard (horizon horizon_trimmed_no_hitInput (.firstHit none)).isSome

private def schedule_static_feasibleInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/schedule-static-feasible/review.json"),
    (include_str "../../fixtures/scientific_schedule/static-feasible-selection.json"),
    (include_str "../../fixtures/scientific_schedule/static-feasible-report.json"),
    (include_str "../../fixtures/scientific_schedule/static-feasible-selection.json"),
    (include_str "../../fixtures/frontier_claims/schedule-static-feasible/reference.json")⟩
#guard (schedule schedule_static_feasibleInput .staticFeasible).isSome

private def schedule_static_infeasibleInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/schedule-static-infeasible/review.json"),
    (include_str "../../fixtures/scientific_schedule/static-infeasible-selection.json"),
    (include_str "../../fixtures/scientific_schedule/static-infeasible-report.json"),
    (include_str "../../fixtures/scientific_schedule/static-infeasible-selection.json"),
    (include_str "../../fixtures/frontier_claims/schedule-static-infeasible/reference.json")⟩
#guard (schedule schedule_static_infeasibleInput .staticInfeasible).isSome

private def schedule_temporal_fallbackInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/schedule-temporal-fallback/review.json"),
    (include_str "../../fixtures/scientific_schedule/temporal-selection.json"),
    (include_str "../../fixtures/scientific_schedule/temporal-fallback-report.json"),
    (include_str "../../fixtures/scientific_schedule/temporal-selection.json"),
    (include_str "../../fixtures/frontier_claims/schedule-temporal-fallback/reference.json")⟩
#guard (schedule schedule_temporal_fallbackInput (.temporalBounded (-21 / 32) (45 / 32))).isSome

private def schedule_temporal_incompleteInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/schedule-temporal-incomplete/review.json"),
    (include_str "../../fixtures/scientific_schedule/temporal-selection.json"),
    (include_str "../../fixtures/scientific_schedule/temporal-incomplete-report.json"),
    (include_str "../../fixtures/scientific_schedule/temporal-selection.json"),
    (include_str "../../fixtures/frontier_claims/schedule-temporal-incomplete/reference.json")⟩
#guard (schedule schedule_temporal_incompleteInput .temporalIncomplete).isSome

private def inferenceInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/inference/review.json"),
    (include_str "../../fixtures/inference_conditioned/full-request.json"),
    (include_str "../../fixtures/inference_conditioned/full-result.json"),
    (include_str "../../fixtures/frontier_claims/inference/reference-request.json"),
    (include_str "../../fixtures/frontier_claims/inference/reference.json")⟩
#guard (inference inferenceInput false).isSome

private def diagnosticInput : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/diagnostic/review.json"),
    (include_str "../../fixtures/inference_conditioned/full-request.json"),
    (include_str "../../fixtures/inference_conditioned/full-diagnostic.json"),
    (include_str "../../fixtures/frontier_claims/inference/reference-request.json"),
    (include_str "../../fixtures/frontier_claims/diagnostic/reference.json")⟩
#guard (inference diagnosticInput true).isSome

theorem invariant_mean_does_not_equal_the_initial_zero_orbit (step : ℕ) :
    GeoLean.Dynamics.DoublingHorizon.angle ((GeoLean.Dynamics.DoublingHorizon.advance)^[step] (0 : UnitAddCircle)) ≠
      (∫ point, GeoLean.Dynamics.DoublingHorizon.angle point ∂GeoLean.Dynamics.DoublingHorizon.uniform) := by
  rw [GeoLean.Dynamics.DoublingHorizon.zero_trajectory, GeoLean.Dynamics.DoublingHorizon.uniform_angular_mean]
  norm_num

#print axioms exact_full_data_probability
#print axioms invariant_mean_does_not_equal_the_initial_zero_orbit

end GeoLean.FrontierClaimFixture
