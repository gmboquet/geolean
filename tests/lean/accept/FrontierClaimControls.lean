import GeoLean.Statistics.FrontierInference
import GeoLean.Statistics.FrontierDerivative
import GeoLean.Statistics.FrontierModelRelation
import GeoLean.Statistics.FrontierHorizon
import GeoLean.Statistics.FrontierSchedule
import GeoLean.Statistics.FrontierQubitSource

namespace GeoLean.FrontierClaimControlFixture

open GeoLean.Statistics
open GeoLean.Wire

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

private def refusal : Except ε α → Option ε
  | .ok _ => none
  | .error error => some error

private def review (text : String) (expected : FrontierClaim.Failure) : Bool :=
  decide (refusal (FrontierClaim.replay (raw text) limits) = some expected)

private structure InputPair where
  reviewText : String
  request : String
  report : String
  referenceRequest : String
  referenceReport : String

private def InputPair.review (input : InputPair) := (FrontierClaim.replay (raw input.reviewText) limits).toOption

private def inference (input : InputPair) (expected : FrontierInference.Failure) : Option Unit := do
  let checked ← input.review
  let primaryRequest ← (InferenceTargetSource.replayRequest (raw input.request) limits).toOption
  let referenceRequest ← (InferenceTargetSource.replayRequest (raw input.referenceRequest) limits).toOption
  let primaryReport ← (InferenceTargetSource.replayDiagnostic primaryRequest (raw input.report)).toOption
  let referenceReport ← (InferenceTargetSource.replayDiagnostic referenceRequest (raw input.referenceReport)).toOption
  let primary : FrontierInference.Finding Unit (fun _ _ => False) primaryRequest (raw input.report) :=
    .diagnostic primaryReport
  let reference : FrontierInference.Finding Unit (fun _ _ => False) referenceRequest (raw input.referenceReport) :=
    .diagnostic referenceReport
  let selected := checked.review
  guard (refusal (FrontierInference.bind checked primary reference selected.primary selected.reference
    selected.scope.outputMeaning) = some expected)

private def derivative (input : InputPair) (expected : FrontierDerivative.Failure) : Option Unit := do
  let checked ← input.review
  let primary ← (GeoLean.Dynamics.DerivativeMeaning.replay (raw input.request) (raw input.report) limits).toOption
  let reference ← (GeoLean.Dynamics.DerivativeMeaning.replay (raw input.referenceRequest) (raw input.referenceReport)
    limits).toOption
  let selected := checked.review
  guard (refusal (FrontierDerivative.bind checked primary reference selected.scope.candidate selected.scope.candidate
    selected.primary selected.reference) = some expected)

private def relation (input : InputPair) (expected : FrontierModelRelation.Failure) : Option Unit := do
  let checked ← input.review
  let primary ← (GeoLean.Dynamics.ModelRelationLimits.replay (raw input.request) (raw input.report) limits).toOption
  let reference ← (GeoLean.Dynamics.ModelRelationLimits.replay (raw input.referenceRequest) (raw input.referenceReport)
    limits).toOption
  let selected := checked.review
  guard (refusal (FrontierModelRelation.bind checked primary reference selected.scope.candidate selected.scope.candidate
    selected.primary selected.reference) = some expected)

private def horizon (input : InputPair) (expected : FrontierHorizon.Failure) : Option Unit := do
  let checked ← input.review
  let primary ← (GeoLean.Dynamics.DoublingHorizon.replay (raw input.request) (raw input.report) limits 32).toOption
  let reference ← (GeoLean.Dynamics.DoublingHorizon.replay (raw input.referenceRequest) (raw input.referenceReport)
    limits 32).toOption
  let selected := checked.review
  guard (refusal (FrontierHorizon.bind checked primary reference selected.scope.candidate selected.scope.candidate
    selected.primary selected.reference) = some expected)

private def schedule (input : InputPair) (expected : FrontierSchedule.Failure) : Option Unit := do
  let checked ← input.review
  let primary ← (GeoLean.Dynamics.ScientificSchedule.Source.replay (raw input.request) (raw input.report) limits 256).toOption
  let reference ← (GeoLean.Dynamics.ScientificSchedule.Source.replay (raw input.referenceRequest)
    (raw input.referenceReport) limits 256).toOption
  let selected := checked.review
  guard (refusal (FrontierSchedule.bind checked primary reference selected.scope.candidate selected.scope.candidate
    selected.primary selected.reference) = some expected)

private def derivativeNative (request report : String) (expected : GeoLean.Dynamics.DerivativeMeaning.Failure) : Bool :=
  decide (refusal (GeoLean.Dynamics.DerivativeMeaning.replay (raw request) (raw report) limits) = some expected)

private def relationNative (request report : String) (expected : GeoLean.Dynamics.ModelRelationLimits.Failure) : Bool :=
  decide (refusal (GeoLean.Dynamics.ModelRelationLimits.replay (raw request) (raw report) limits) = some expected)

private def horizonNative (request report : String) (expected : GeoLean.Dynamics.DoublingHorizon.Failure) : Bool :=
  decide (refusal (GeoLean.Dynamics.DoublingHorizon.replay (raw request) (raw report) limits 32) = some expected)

private def scheduleNative (request report : String) (expected : GeoLean.Dynamics.ScientificSchedule.Source.Failure) : Bool :=
  decide (refusal (GeoLean.Dynamics.ScientificSchedule.Source.replay (raw request) (raw report) limits 256) = some expected)

private def qubit (input : InputPair) (claim referenceClaim : String) (expected : FrontierQubitSource.Failure) : Option Unit := do
  let checked ← input.review
  let primary ← (FrontierQubitSource.replay (raw input.request) (raw claim) (raw input.report) limits).toOption
  let reference ← (FrontierQubitSource.replay (raw input.referenceRequest) (raw referenceClaim)
    (raw input.referenceReport) limits).toOption
  let selected := checked.review
  guard (refusal (FrontierQubitSource.bind checked primary reference selected.primary selected.reference) = some expected)

private def qubitNative (request claim report : String) (expected : FrontierQubitSource.Failure) : Bool :=
  decide (refusal (FrontierQubitSource.replay (raw request) (raw claim) (raw report) limits) = some expected)

private def diagnostic_promoted : Bool :=
  review (include_str "../../fixtures/frontier_claims/controls/diagnostic-promoted.json") .invalidAuthorityOrReview

#guard diagnostic_promoted

private def device_promoted : Bool :=
  review (include_str "../../fixtures/frontier_claims/controls/device-promoted.json") .invalidAuthorityOrReview

#guard device_promoted

private def unknown_review_route : Bool :=
  review (include_str "../../fixtures/frontier_claims/controls/unknown-review-route.json") .originalRejected

#guard unknown_review_route

private def shared_method : Bool :=
  review (include_str "../../fixtures/frontier_claims/controls/shared-method.json") .invalidAuthorityOrReview

#guard shared_method

private def same_observer : Bool :=
  review (include_str "../../fixtures/frontier_claims/controls/same-observer.json") .invalidAuthorityOrReview

#guard same_observer

private def reviewer_is_observer : Bool :=
  review (include_str "../../fixtures/frontier_claims/controls/reviewer-is-observer.json") .invalidAuthorityOrReview

#guard reviewer_is_observer

private def same_report_digest_with_changed_size : Bool :=
  review (include_str "../../fixtures/frontier_claims/controls/same-report-digest-with-changed-size.json") .invalidAuthorityOrReview

#guard same_report_digest_with_changed_size

private def summary_for_full : Bool :=
  (inference ⟨(include_str "../../fixtures/frontier_claims/controls/summary-for-full-review.json"),
      (include_str "../../fixtures/inference_conditioned/full-request.json"),
      (include_str "../../fixtures/inference_conditioned/full-diagnostic.json"),
      (include_str "../../fixtures/frontier_claims/controls/summary-for-full-request.json"),
      (include_str "../../fixtures/frontier_claims/controls/summary-for-full-report.json")⟩
    .changedConditioningOrTarget).isSome

#guard summary_for_full

private def swapped_inferential_law : Bool :=
  (inference ⟨(include_str "../../fixtures/frontier_claims/controls/swapped-inferential-law-review.json"),
      (include_str "../../fixtures/inference_conditioned/full-request.json"),
      (include_str "../../fixtures/inference_conditioned/full-diagnostic.json"),
      (include_str "../../fixtures/frontier_claims/controls/swapped-inferential-law-request.json"),
      (include_str "../../fixtures/frontier_claims/controls/swapped-inferential-law-report.json")⟩
    .changedConditioningOrTarget).isSome

#guard swapped_inferential_law

private def changed_output_dimension : Bool :=
  (inference ⟨(include_str "../../fixtures/frontier_claims/controls/changed-output-dimension-review.json"),
      (include_str "../../fixtures/inference_conditioned/full-request.json"),
      (include_str "../../fixtures/inference_conditioned/full-diagnostic.json"),
      (include_str "../../fixtures/frontier_claims/controls/changed-output-dimension-request.json"),
      (include_str "../../fixtures/frontier_claims/controls/changed-output-dimension-report.json")⟩
    .changedOutputType).isSome

#guard changed_output_dimension

private def changed_diagnostic_purpose : Bool :=
  (inference ⟨(include_str "../../fixtures/frontier_claims/controls/changed-diagnostic-purpose-review.json"),
      (include_str "../../fixtures/inference_conditioned/full-request.json"),
      (include_str "../../fixtures/inference_conditioned/full-diagnostic.json"),
      (include_str "../../fixtures/frontier_claims/inference/reference-request.json"),
      (include_str "../../fixtures/frontier_claims/controls/changed-diagnostic-purpose.json")⟩
    .changedDiagnosticScope).isSome

#guard changed_diagnostic_purpose

private def different_derivative_domain : Bool :=
  (derivative ⟨(include_str "../../fixtures/frontier_claims/controls/different-derivative-domain-review.json"),
      (include_str "../../fixtures/frontier_claims/derivative/request.json"),
      (include_str "../../fixtures/frontier_claims/derivative/report.json"),
      (include_str "../../fixtures/frontier_claims/controls/small-derivative-request.json"),
      (include_str "../../fixtures/frontier_claims/controls/small-derivative-report.json")⟩
    .changedDerivativeDeclaration).isSome

#guard different_derivative_domain

private def forward_bound_as_derivative : Bool :=
  derivativeNative (include_str "../../fixtures/frontier_claims/controls/forward-bound-as-derivative.json")
    (include_str "../../fixtures/frontier_claims/derivative/report.json")
    .derivativeErrorExceeded

#guard forward_bound_as_derivative

private def swapped_limit_order : Bool :=
  (relation ⟨(include_str "../../fixtures/frontier_claims/controls/swapped-limit-order-review.json"),
      (include_str "../../fixtures/model_relation_limits/regulator-first-request.json"),
      (include_str "../../fixtures/model_relation_limits/regulator-first-packet.json"),
      (include_str "../../fixtures/frontier_claims/controls/swapped-limit-request.json"),
      (include_str "../../fixtures/frontier_claims/controls/swapped-limit-report.json")⟩
    .changedRelationOrRegime).isSome

#guard swapped_limit_order

private def unassessed_remainder_as_exact : Bool :=
  relationNative (include_str "../../fixtures/frontier_claims/controls/unassessed-remainder-request.json")
    (include_str "../../fixtures/frontier_claims/controls/unassessed-remainder-report.json")
    .unsupportedRemainder

#guard unassessed_remainder_as_exact

private def changed_horizon_window : Bool :=
  (horizon ⟨(include_str "../../fixtures/frontier_claims/controls/changed-horizon-window-review.json"),
      (include_str "../../fixtures/doubling_horizon/quarter-history-request.json"),
      (include_str "../../fixtures/doubling_horizon/quarter-history-packet.json"),
      (include_str "../../fixtures/frontier_claims/controls/changed-horizon-request.json"),
      (include_str "../../fixtures/frontier_claims/controls/changed-horizon-report.json")⟩
    .changedTargetWindowOrLaw).isSome

#guard changed_horizon_window

private def invariant_mean_for_zero_orbit : Bool :=
  (horizon ⟨(include_str "../../fixtures/frontier_claims/controls/invariant-mean-for-zero-orbit-review.json"),
      (include_str "../../fixtures/doubling_horizon/zero-orbit-request.json"),
      (include_str "../../fixtures/doubling_horizon/zero-orbit-packet.json"),
      (include_str "../../fixtures/doubling_horizon/uniform-mean-request.json"),
      (include_str "../../fixtures/frontier_claims/horizon-uniform-mean/reference.json")⟩
    ( .source .referenceScopeMismatch )).isSome

#guard invariant_mean_for_zero_orbit

private def stationarity_for_finite_history : Bool :=
  horizonNative (include_str "../../fixtures/frontier_claims/controls/stationarity-for-finite-history-request.json")
    (include_str "../../fixtures/frontier_claims/controls/stationarity-for-finite-history-report.json")
    .lawMismatch

#guard stationarity_for_finite_history

private def changed_schedule_work_ceiling : Bool :=
  (schedule ⟨(include_str "../../fixtures/frontier_claims/controls/changed-schedule-work-ceiling-review.json"),
      (include_str "../../fixtures/scientific_schedule/temporal-selection.json"),
      (include_str "../../fixtures/scientific_schedule/temporal-fallback-report.json"),
      (include_str "../../fixtures/frontier_claims/controls/changed-schedule-limit.json"),
      (include_str "../../fixtures/frontier_claims/schedule-temporal-fallback/reference.json")⟩
    .changedScheduleOrProcedure).isSome

#guard changed_schedule_work_ceiling

private def incomplete_draw_claimed_as_bounded : Bool :=
  scheduleNative (include_str "../../fixtures/scientific_schedule/temporal-selection.json")
    (include_str "../../fixtures/frontier_claims/controls/incomplete-draw-claimed-as-bounded.json")
    (.temporal .incompleteSummaryMismatch)

#guard incomplete_draw_claimed_as_bounded

private def negative_density_state : Bool :=
  qubitNative (include_str "../../fixtures/frontier_claims/controls/negative-density-state-request.json")
    (include_str "../../fixtures/frontier_claims/controls/negative-density-state.scl")
    (include_str "../../fixtures/frontier_claims/controls/negative-density-state-report.json")
    .invalidIdealClaim

#guard negative_density_state

private def improper_reflection : Bool :=
  qubitNative (include_str "../../fixtures/frontier_claims/controls/improper-reflection-request.json")
    (include_str "../../fixtures/frontier_claims/controls/improper-reflection.scl")
    (include_str "../../fixtures/frontier_claims/controls/improper-reflection-report.json")
    .invalidIdealClaim

#guard improper_reflection

private def omit_noncommuting_operation : Bool :=
  qubitNative (include_str "../../fixtures/frontier_claims/controls/omit-noncommuting-operation-request.json")
    (include_str "../../fixtures/frontier_claims/controls/omit-noncommuting-operation.scl")
    (include_str "../../fixtures/frontier_claims/controls/omit-noncommuting-operation-report.json")
    .invalidIdealClaim

#guard omit_noncommuting_operation

private def condition_on_impossible_event : Bool :=
  qubitNative (include_str "../../fixtures/frontier_claims/controls/condition-on-impossible-event-request.json")
    (include_str "../../fixtures/frontier_claims/controls/condition-on-impossible-event.scl")
    (include_str "../../fixtures/frontier_claims/controls/condition-on-impossible-event-report.json")
    .invalidIdealClaim

#guard condition_on_impossible_event

private def drop_rejected_shot : Bool :=
  qubitNative (include_str "../../fixtures/frontier_claims/controls/drop-rejected-shot-request.json")
    (include_str "../../fixtures/frontier_claims/qubit-conditional/primary.scl")
    (include_str "../../fixtures/frontier_claims/controls/drop-rejected-shot-report.json")
    .shotMismatch

#guard drop_rejected_shot

private def hide_rejected_shot_count : Bool :=
  qubitNative (include_str "../../fixtures/frontier_claims/controls/hide-rejected-shot-count-request.json")
    (include_str "../../fixtures/frontier_claims/qubit-conditional/primary.scl")
    (include_str "../../fixtures/frontier_claims/controls/hide-rejected-shot-count-report.json")
    .countsMismatch

#guard hide_rejected_shot_count

private def conditional_rate_claimed_as_joint : Bool :=
  qubitNative (include_str "../../fixtures/frontier_claims/controls/conditional-rate-claimed-as-joint-request.json")
    (include_str "../../fixtures/frontier_claims/qubit-joint/primary.scl")
    (include_str "../../fixtures/frontier_claims/controls/conditional-rate-claimed-as-joint-report.json")
    .ratesMismatch

#guard conditional_rate_claimed_as_joint

private def empty_conditional_claimed_as_zero : Bool :=
  qubitNative (include_str "../../fixtures/frontier_claims/controls/empty-conditional-claimed-as-zero-request.json")
    (include_str "../../fixtures/frontier_claims/qubit-no-selected-shots/primary.scl")
    (include_str "../../fixtures/frontier_claims/controls/empty-conditional-claimed-as-zero-report.json")
    .ratesMismatch

#guard empty_conditional_claimed_as_zero

private def duplicate_fresh_preparation : Bool :=
  qubitNative (include_str "../../fixtures/frontier_claims/controls/duplicate-fresh-preparation-request.json")
    (include_str "../../fixtures/frontier_claims/qubit-repeated-z/primary.scl")
    (include_str "../../fixtures/frontier_claims/controls/duplicate-fresh-preparation-report.json")
    .invalidPreparationPlan

#guard duplicate_fresh_preparation

private def shared_fresh_preparation_across_pair : Bool :=
  (qubit ⟨(include_str "../../fixtures/frontier_claims/controls/shared-fresh-preparation-across-pair-review.json"),
      (include_str "../../fixtures/frontier_claims/qubit-repeated-z/primary-request.json"),
      (include_str "../../fixtures/frontier_claims/qubit-repeated-z/primary-report.json"),
      (include_str "../../fixtures/frontier_claims/controls/shared-fresh-preparation-across-pair-request.json"),
      (include_str "../../fixtures/frontier_claims/controls/shared-fresh-preparation-across-pair-report.json")⟩ (include_str "../../fixtures/frontier_claims/qubit-repeated-z/primary.scl")
    (include_str "../../fixtures/frontier_claims/qubit-repeated-z/reference.scl")
    .freshPreparationReused).isSome

#guard shared_fresh_preparation_across_pair

private def changed_instrument_with_same_probability : Bool :=
  (qubit ⟨(include_str "../../fixtures/frontier_claims/controls/changed-instrument-with-same-probability-review.json"),
      (include_str "../../fixtures/frontier_claims/qubit-conditional/primary-request.json"),
      (include_str "../../fixtures/frontier_claims/qubit-conditional/primary-report.json"),
      (include_str "../../fixtures/frontier_claims/controls/changed-instrument-with-same-probability-request.json"),
      (include_str "../../fixtures/frontier_claims/controls/changed-instrument-with-same-probability-report.json")⟩ (include_str "../../fixtures/frontier_claims/qubit-conditional/primary.scl")
    (include_str "../../fixtures/frontier_claims/controls/changed-instrument-with-same-probability.scl")
    .referenceSubjectMismatch).isSome

#guard changed_instrument_with_same_probability

private def foreign_canonical_claim : Bool :=
  qubitNative (include_str "../../fixtures/frontier_claims/qubit-conditional/primary-request.json")
    (include_str "../../fixtures/frontier_claims/controls/foreign-canonical-claim.scl")
    (include_str "../../fixtures/frontier_claims/qubit-conditional/primary-report.json")
    .invalidIdealClaim

#guard foreign_canonical_claim

private def wrong_canonical_size : Bool :=
  qubitNative (include_str "../../fixtures/frontier_claims/qubit-conditional/primary-request.json")
    (include_str "../../fixtures/frontier_claims/controls/wrong-canonical-size.scl")
    (include_str "../../fixtures/frontier_claims/qubit-conditional/primary-report.json")
    .originalClaimMismatch

#guard wrong_canonical_size

theorem diagnostics_have_no_ideal_device_authority (checked : FrontierClaim.Certificate original limits)
    (diagnostic : checked.review.scope.route = .diagnostic) : checked.review.authority ≠ .idealInstrument := by
  rw [checked.observational_output_is_descriptive (Or.inl diagnostic)]
  decide

open GeoLean.Qubit GeoLean.Language.V1.QubitClaims

theorem unsupported_postselection_has_no_transition (result : Run) :
    ¬ (Run.mk zAxis 1 false).Step (.select false zAxis) result := by
  intro step
  cases step
  simp_all [impossible_z_minus]

#print axioms diagnostics_have_no_ideal_device_authority
#print axioms unsupported_postselection_has_no_transition

end GeoLean.FrontierClaimControlFixture
