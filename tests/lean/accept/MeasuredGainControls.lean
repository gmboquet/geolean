import GeoLean.Statistics.MeasuredGainSource

namespace GeoLean.MeasuredGainControlFixture

open GeoLean.Statistics MeasuredGain MeasuredGainSource
open GeoLean.Wire

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

private def refuses (request report : String) (expected : Failure) : Bool :=
  match replay (raw request) (raw report) limits with
  | .error actual => decide (actual = expected)
  | .ok _ => false

private def nativeRefuses (request baseline report : String) : Bool :=
  match replay (raw request) (raw baseline) limits, replay (raw request) (raw report) limits with
  | .ok native, .ok original =>
    match original.bindNative native.packet with
    | .error .nativeMismatch => true
    | _ => false
  | _, _ => false

private def renormalized_roster := refuses (include_str "../../fixtures/measured_gain/controls/renormalized-roster.json")
  (include_str "../../fixtures/measured_gain/authorized-result.json") .invalidSelection

#guard renormalized_roster

private def changed_approved_policy := refuses (include_str "../../fixtures/measured_gain/controls/changed-approved-policy.json")
  (include_str "../../fixtures/measured_gain/authorized-result.json") .selectionMismatch

#guard changed_approved_policy

private def changed_baseline_checkpoint := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/changed-baseline-checkpoint.json") .discoveryMismatch

#guard changed_baseline_checkpoint

private def changed_candidate_checkpoint := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/changed-candidate-checkpoint.json") .discoveryMismatch

#guard changed_candidate_checkpoint

private def changed_evaluator := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/changed-evaluator.json") .discoveryMismatch

#guard changed_evaluator

private def changed_platform := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/changed-platform.json") .discoveryMismatch

#guard changed_platform

private def changed_resource_ceiling := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/changed-resource-ceiling.json") .discoveryMismatch

#guard changed_resource_ceiling

private def actual_cpu_overrun := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/actual-cpu-overrun.json") .discoveryMismatch

#guard actual_cpu_overrun

private def protected_read_replaced := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/protected-read-replaced.json") .discoveryMismatch

#guard protected_read_replaced

private def removed_whole_block := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/removed-whole-block.json") .discoveryMismatch

#guard removed_whole_block

private def removed_registered_regression := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/removed-registered-regression.json") .discoveryMismatch

#guard removed_registered_regression

private def candidate_score_foreign_output := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/candidate-score-foreign-output.json") .discoveryMismatch

#guard candidate_score_foreign_output

private def forged_primary_lower_end := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/forged-primary-lower-end.json") .discoveryMismatch

#guard forged_primary_lower_end

private def early_exposure := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/early-exposure.json") .discoveryMismatch

#guard early_exposure

private def dropped_whole_capture_member := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/dropped-whole-capture-member.json") .discoveryMismatch

#guard dropped_whole_capture_member

private def reused_discovery_reviewer := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/reused-discovery-reviewer.json") .confirmationMismatch

#guard reused_discovery_reviewer

private def backdated_discovery_release := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/backdated-discovery-release.json") .confirmationMismatch

#guard backdated_discovery_release

private def late_release_after_exposure := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/late-release-after-exposure.json") .confirmationMismatch

#guard late_release_after_exposure

private def changed_fixed_size := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/changed-fixed-size.json") .confirmationMismatch

#guard changed_fixed_size

private def unbounded_family_risk := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/unbounded-family-risk.json") .confirmationMismatch

#guard unbounded_family_risk

private def reused_physical_unit := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/reused-physical-unit.json") .confirmationMismatch

#guard reused_physical_unit

private def aliased_physical_support := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/aliased-physical-support.json") .confirmationMismatch

#guard aliased_physical_support

private def wrong_validity_scope := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/wrong-validity-scope.json") .validityMismatch

#guard wrong_validity_scope

private def wrong_reward_policy := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/wrong-reward-policy.json") .rewardMismatch

#guard wrong_reward_policy

private def borrowed_validity_receipt := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/borrowed-validity-receipt.json") .rewardMismatch

#guard borrowed_validity_receipt

private def credit_with_refused_validity := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/credit-with-refused-validity.json") .rewardMismatch

#guard credit_with_refused_validity

private def adverse_promoted_to_gain := refuses (include_str "../../fixtures/measured_gain/adverse-request.json")
  (include_str "../../fixtures/measured_gain/controls/adverse-promoted-to-gain.json") .gainMismatch

#guard adverse_promoted_to_gain

private def omitted_confirmation_still_claimed := refuses (include_str "../../fixtures/measured_gain/no-confirmation-request.json")
  (include_str "../../fixtures/measured_gain/controls/omitted-confirmation-still-claimed.json") .gainMismatch

#guard omitted_confirmation_still_claimed

private def wrong_active_predecessor := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/wrong-active-predecessor.json") .updateMismatch

#guard wrong_active_predecessor

private def wrong_approved_rollback := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/wrong-approved-rollback.json") .updateMismatch

#guard wrong_approved_rollback

private def wrong_transition_policy := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/wrong-transition-policy.json") .updateMismatch

#guard wrong_transition_policy

private def promoted_before_approval := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/promoted-before-approval.json") .updateMismatch

#guard promoted_before_approval

private def promotion_without_credit := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/promotion-without-credit.json") .updateMismatch

#guard promotion_without_credit

private def failed_arm_fabricated_score := refuses (include_str "../../fixtures/measured_gain/incomplete-request.json")
  (include_str "../../fixtures/measured_gain/controls/failed-arm-fabricated-score.json") .discoveryMismatch

#guard failed_arm_fabricated_score

private def unlaunched_with_capture := refuses (include_str "../../fixtures/measured_gain/incomplete-request.json")
  (include_str "../../fixtures/measured_gain/controls/unlaunched-with-capture.json") .packetRejected

#guard unlaunched_with_capture

private def foreign_journal_identity := nativeRefuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/authorized-result.json")
  (include_str "../../fixtures/measured_gain/controls/foreign-journal-identity.json")

#guard foreign_journal_identity

private def foreign_active_receipt := nativeRefuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/authorized-result.json")
  (include_str "../../fixtures/measured_gain/controls/foreign-active-receipt.json")

#guard foreign_active_receipt

private def changed_in_range_family_limit := nativeRefuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/authorized-result.json")
  (include_str "../../fixtures/measured_gain/controls/changed-in-range-family-limit.json")

#guard changed_in_range_family_limit

private def missing_required_wire_member := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/missing-required-wire-member.json") .packetRejected

#guard missing_required_wire_member

private def duplicate_wire_member := refuses (include_str "../../fixtures/measured_gain/authorized-request.json")
  (include_str "../../fixtures/measured_gain/controls/duplicate-wire-member.json") .packetRejected

#guard duplicate_wire_member

theorem unlaunched_candidate_cannot_supply_a_score (row : ScoreRow) (axis : Axis)
    (valid : row.Valid axis) {reason : GeoLean.General.SourceIndex}
    (notLaunched : row.attempt.candidate = .unlaunched reason) :
    row.candidate = none ∧ scoreBand row.candidate = ⟨0, 1⟩ :=
  row.unavailable_candidate_uses_fallback axis valid (by simp [notLaunched, ArmAttempt.completedOutput])

theorem interrupted_candidate_cannot_supply_a_score (row : ScoreRow) (axis : Axis)
    (valid : row.Valid axis) {capture : BlockCapture} {record : GeoLean.General.SourceIndex}
    (interrupted : row.attempt.candidate = .interrupted capture record) :
    row.candidate = none ∧ scoreBand row.candidate = ⟨0, 1⟩ :=
  row.unavailable_candidate_uses_fallback axis valid (by simp [interrupted, ArmAttempt.completedOutput])

#print axioms unlaunched_candidate_cannot_supply_a_score
#print axioms interrupted_candidate_cannot_supply_a_score

end GeoLean.MeasuredGainControlFixture
