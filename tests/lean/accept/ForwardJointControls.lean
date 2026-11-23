import GeoLean.UQ.ForwardJointSource

namespace GeoLean.ForwardJointControlFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics DependentRiskSource
open GeoLean.UQ ForwardJointSource
open GeoLean.Wire (Limits)

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}
private def sourceBytes := raw (include_str "../../fixtures/forward_joint_execution/forward-source.json")
private def forwardRequest := raw (include_str "../../fixtures/forward_joint_execution/forward-request.json")
private def inputLaw := raw (include_str "../../fixtures/forward_joint_execution/input-law.json")
private def pushforward := raw (include_str "../../fixtures/forward_joint_execution/pushforward.json")
private def riskRequestText := (include_str "../../fixtures/forward_joint_execution/risk-request.json")
private def riskReportText := (include_str "../../fixtures/forward_joint_execution/risk-result.json")
private def sourcePin : SourceIndex := ⟨"sha256:bde123a2bf5edfd33d8c9c90540c2a18dad7c36463612f6cfda98b130d5f7bb4", 1261⟩
private def forwardRequestPin : SourceIndex := ⟨"sha256:9e6b1ed7ac6449019cfe75df9962cd7f335340de9e91fb00c768869e54ea08e7", 287⟩
private def inputPin : SourceIndex := ⟨"sha256:9d8048f70b2083873bffbb445bd1ddf6473c4942adff17c371e12425a855c53f", 252⟩
private def pushPin : SourceIndex := ⟨"sha256:3fab3ae475d0bf1d7803a58734d4c99cde71e1d85aa3f3966532058208e79d35", 438⟩
private def candidatePin : SourceIndex := ⟨"sha256:dc2f9c48dbdbd8a949ef2a6b9cee027df0cd15f79146363a8146ceecfcb5cbfb", 125⟩
private def riskRequestPin : SourceIndex := ⟨"sha256:7e8beca58226f6e19698ea5f5dacf9f2051ec6b125664a3c2bfef136446f064e", 1571⟩
private def riskReportPin : SourceIndex := ⟨"sha256:7a628ef3e0f1d45ec2899de60a0fa39f68e8f0dbcb101d0a33dd08cf9d50f6a6", 1627⟩

private def refusal : Except ε α → Option ε
  | .ok _ => none
  | .error error => some error

private def riskRefuses (request report : String) (expected : DependentRiskSource.Failure) : Bool :=
  decide (refusal (DependentRiskSource.replay (raw request) (raw report) limits) = some expected)

private def jointRefuses (input result riskRequest riskReport : String) (selectedRisk selectedReport : SourceIndex)
    (expected : ForwardJointSource.Failure) : Bool :=
  match ForwardSource.replay sourceBytes forwardRequest inputLaw pushforward limits 256 sourcePin.digest
      inputPin.digest pushPin.digest, DependentRiskSource.replay (raw riskRequest) (raw riskReport) limits with
  | some forward, .ok risk =>
    let pins : Pins := ⟨candidatePin, forwardRequestPin, selectedRisk, selectedReport⟩
    decide (refusal (ForwardJointSource.replay (raw input) (raw result) pins forward risk) = some expected)
  | _, _ => false

private def unknown_original_candidate : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/controls/unknown-original-candidate-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/unknown-original-candidate-result.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .forwardOriginalMismatch

#guard unknown_original_candidate

private def swapped_original_input_law : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/controls/swapped-original-input-law-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/swapped-original-input-law-result.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .forwardOriginalMismatch

#guard swapped_original_input_law

private def wrong_pushforward_original : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/controls/wrong-pushforward-original-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/wrong-pushforward-original-result.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .forwardOriginalMismatch

#guard wrong_pushforward_original

private def foreign_forward_request : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/controls/foreign-forward-request-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/foreign-forward-request-result.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .forwardOriginalMismatch

#guard foreign_forward_request

private def marginal_for_joint_law : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/controls/marginal-for-joint-law-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/marginal-for-joint-law-result.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .riskOriginalMismatch

#guard marginal_for_joint_law

private def foreign_risk_report : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/controls/foreign-risk-report-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/foreign-risk-report-result.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .riskOriginalMismatch

#guard foreign_risk_report

private def tighter_companion_ceiling : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/controls/tighter-companion-ceiling-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/tighter-companion-ceiling-result.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .riskCeilingMismatch

#guard tighter_companion_ceiling

private def missing_surrogate_role : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/controls/missing-surrogate-role-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/missing-surrogate-role-result.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .requestRejected

#guard missing_surrogate_role

private def swapped_solver_role : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/controls/swapped-solver-role-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/swapped-solver-role-result.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .eventRolesMismatch

#guard swapped_solver_role

private def retargeted_result_selection : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/joint-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/retargeted-result-selection.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .selectionMismatch

#guard retargeted_result_selection

private def incomplete_result : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/joint-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/incomplete-result.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .reportRejected

#guard incomplete_result

private def invented_product_coverage : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/joint-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/invented-product-coverage.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .projectionMismatch

#guard invented_product_coverage

private def repeated_event_charged_in_result : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/joint-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/repeated-event-charged-in-result.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .projectionMismatch

#guard repeated_event_charged_in_result

private def omitted_certified_expansion : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/joint-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/omitted-certified-expansion.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .projectionMismatch

#guard omitted_certified_expansion

private def changed_requested_interval : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/joint-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/changed-requested-interval.json")
    riskRequestText riskReportText riskRequestPin riskReportPin .projectionMismatch

#guard changed_requested_interval

private def changed_original_risk_warrant : Bool :=
  riskRefuses (include_str "../../fixtures/forward_joint_execution/risk-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/changed-original-risk-warrant.json") .scopeMismatch

#guard changed_original_risk_warrant

private def second_charge_same_event : Bool :=
  riskRefuses (include_str "../../fixtures/forward_joint_execution/controls/second-charge-same-event-risk-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/second-charge-same-event-risk-result.json") .invalidRiskPlan

#guard second_charge_same_event

private def exceeds_original_forward_ceiling : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/controls/exceeds-original-forward-ceiling-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/exceeds-original-forward-ceiling-result.json")
    (include_str "../../fixtures/forward_joint_execution/controls/excess-risk-risk-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/excess-risk-risk-result.json")
    ⟨"sha256:4b61f77a1bdf135f561408fb720cf874a871138494422f5b3a80dfac12f2ca08", 1570⟩
    ⟨"sha256:2dda555672e1be4defddf07c7198ee5ac17c7ebc17b8da68c503e7a1ea94661a", 1626⟩
    .riskCeilingMismatch

#guard exceeds_original_forward_ceiling

private def same_event_digest_twice : Bool :=
  jointRefuses (include_str "../../fixtures/forward_joint_execution/controls/same-event-digest-twice-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/same-event-digest-twice-result.json")
    (include_str "../../fixtures/forward_joint_execution/controls/aliased-digest-risk-request.json")
    (include_str "../../fixtures/forward_joint_execution/controls/aliased-digest-risk-result.json")
    ⟨"sha256:2b031cc4b127b1789d837c8791fe790e86cafa7e80695fd4429a5c07c133955a", 1798⟩
    ⟨"sha256:6389892f3f5dedcb191720074036bd3f3d56fcafe51efbbb0587f27cf9846ccf", 1854⟩
    .eventRolesMismatch

#guard same_event_digest_twice

theorem original_ceiling_is_binding
    (checked : ForwardJointSource.Certificate requestBytes reportBytes pins forward risk) :
    risk.selected.maximumRisk ≤ forward.claim.totalRiskUpper :=
  checked.exact_budget.1.trans_le checked.exact_budget.2

theorem original_output_interval_is_binding
    (checked : ForwardJointSource.Certificate requestBytes reportBytes pins forward risk) :
    checked.packet.result.requested.lower = -forward.claim.endToEndUpper ∧
      checked.packet.result.requested.upper = forward.claim.endToEndUpper := by
  rw [checked.exact_result]
  exact ⟨rfl, rfl⟩

#print axioms original_ceiling_is_binding
#print axioms original_output_interval_is_binding

end GeoLean.ForwardJointControlFixture
