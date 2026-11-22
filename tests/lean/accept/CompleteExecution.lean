import GeoLean.Statistics.CompleteExecutionSource
import GeoLean.Statistics.ContinuousCompleteExecution

namespace GeoLean.CompleteExecutionFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics
open CompleteExecution CompleteExecutionSource
open GeoLean.Wire MeasureTheory
open scoped unitInterval

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private def riskRequest := include_str "../../fixtures/complete_execution/risk-request.json"
private def riskReport := include_str "../../fixtures/complete_execution/risk-report.json"
private def reportedRequest := include_str "../../fixtures/complete_execution/reported-request.json"
private def reportedReport := include_str "../../fixtures/complete_execution/reported-report.json"
private def fallbackRequest := include_str "../../fixtures/complete_execution/fallback-request.json"
private def fallbackReport := include_str "../../fixtures/complete_execution/fallback-report.json"
private def interruptedRequest := include_str "../../fixtures/complete_execution/interrupted-request.json"
private def interruptedReport := include_str "../../fixtures/complete_execution/interrupted-report.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}

private def parameterSpace : SourceIndex :=
  ⟨"sha256:6dabcc6b959b4d89e6ffa7353f1b2ff3e5955c9307f58563b7051b3ded6cdb59", 72⟩
private def lawFamily : SourceIndex :=
  ⟨"sha256:855aedbf32d0ce44b5a37af1772ca06abf93e07bd38d5058400be3e70d0d61ee", 108⟩
private def fixedTarget : SourceIndex :=
  ⟨"sha256:0cf912adb471bdc6e735395de3e095d04c5cf4b3312a02fc2975a2ba2cb96163", 50⟩
private def procedure : SourceIndex :=
  ⟨"sha256:c6dd8331e7ab4c53d16cd08d8bfe8e9e304356894e286edaea7b1f088cf6853a", 117⟩
private def envelope : SourceIndex :=
  ⟨"sha256:e3e8f0f0fa8e8dbd728e1698cb2a1d3395872ea852cadfe6b77b8b3da7f3938e", 61⟩
private def midpointParameter : SourceIndex :=
  ⟨"sha256:e9f88d576b877c1406e6d5c5ac6108459fe01e4dece096250198b5477a0f2ba2", 45⟩
private def zeroParameter : SourceIndex :=
  ⟨"sha256:8b1674fb4dc1f7fe23c281e3d4c6bcabe316d65428e3c06972a080a776d5fe2d", 45⟩
private def lateInput : SourceIndex :=
  ⟨"sha256:f8f95fb01b4507cd617d8dc921f65f8099117fb7311d06ff8532ca6ce572bce7", 71⟩
private def earlyInput : SourceIndex :=
  ⟨"sha256:247cc8c3a274ef784f045265f645547ab15d73ff8e6bcb15b2e1d36c46a931ee", 70⟩
private def reportedAttempt : SourceIndex :=
  ⟨"sha256:fead8395a1bd0f2b815d82b2c9f18be3c5923aaf7818814c7dd67777cd49bbf7", 60⟩
private def fallbackAttempt : SourceIndex :=
  ⟨"sha256:1e21edab312de21eeeaa20e454e6a99db65e87cd7366299a0069b7c677fb4fa5", 60⟩
private def interruptedAttempt : SourceIndex :=
  ⟨"sha256:f2a3fca3cd0cc5a986b48ecd710b7d0a5cce3d8a90c8470d847ab142f29ff8f3", 63⟩

private def declared : Declaration :=
  ⟨⟨parameterSpace, lawFamily, fixedTarget, procedure, envelope⟩, .difference {}, 1 / 4, 1 / 4⟩

private def declaredReported : ObservedSelection := ⟨declared, ⟨midpointParameter, lateInput, reportedAttempt⟩⟩
private def declaredFallback : ObservedSelection := ⟨declared, ⟨zeroParameter, earlyInput, fallbackAttempt⟩⟩
private def declaredInterrupted : ObservedSelection := ⟨declared, ⟨zeroParameter, earlyInput, interruptedAttempt⟩⟩

private def observedReported : ObservedReport := ⟨declaredReported, .reported ⟨5 / 8, 11 / 8⟩⟩
private def observedFallback : ObservedReport := ⟨declaredFallback, .conservativeFallback ⟨-7 / 8, 9 / 8⟩⟩
private def observedInterrupted : ObservedReport := ⟨declaredInterrupted, .failed .interrupted⟩

private def conditionalCertificate : OriginalRiskCertificate (raw riskRequest) (raw riskReport) limits :=
  ⟨declared, ⟨declared, 1 / 2⟩, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def reportedCertificate : OriginalObservedCertificate (raw reportedRequest) (raw reportedReport) limits :=
  ⟨declaredReported, observedReported, rfl, conditionalCertificate.valid, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

private def fallbackCertificate : OriginalObservedCertificate (raw fallbackRequest) (raw fallbackReport) limits :=
  ⟨declaredFallback, observedFallback, rfl, conditionalCertificate.valid, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

private def interruptedCertificate :
    OriginalObservedCertificate (raw interruptedRequest) (raw interruptedReport) limits :=
  ⟨declaredInterrupted, observedInterrupted, rfl, conditionalCertificate.valid, trivial, by decide +kernel,
    by decide +kernel⟩

private def acceptsRisk (request report : String) : Bool :=
  match replayRisk (raw request) (raw report) limits with
  | .ok checked => decide (checked.declaration = declared ∧ checked.report.failureUpper = 1 / 2)
  | .error _ => false

private def acceptsObserved (request report : String) (expected : ObservedReport) : Bool :=
  match replayObserved (raw request) (raw report) limits with
  | .ok checked => decide (checked.selected = expected.selection ∧ checked.report = expected)
  | .error _ => false

#guard acceptsRisk riskRequest riskReport
#guard acceptsObserved reportedRequest reportedReport observedReported
#guard acceptsObserved fallbackRequest fallbackReport observedFallback
#guard acceptsObserved interruptedRequest interruptedReport observedInterrupted

noncomputable def reference := ContinuousCompleteExecution.interpretation declared

theorem original_all_parameters_and_executions (parameter : I) :
    (reference.law parameter).measure.real {observation | ∃ execution : Execution reference parameter,
      ¬ (execution.outcome observation).contains (reference.target parameter).value} ≤ (1 / 2 : ℝ) := by
  have coverage := conditionalCertificate.conditional_coverage reference
    (ContinuousCompleteExecution.evidence declared (by decide +kernel) (by decide +kernel)) parameter
  simpa only [conditionalCertificate, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using coverage

theorem original_report_excludes_target : ¬ reportedCertificate.outcome.contains (1 / 2 : ℝ) := by
  change ¬ (((5 / 8 : ℚ) : ℝ) ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ ((11 / 8 : ℚ) : ℝ))
  norm_num

theorem original_report_has_no_fixed_target_witness (interval : RealizedReport)
    (report : reportedCertificate.outcome = .reported interval) :
    ¬ Nonempty (FixedTargetEvidence (1 / 2 : ℝ) interval) := by
  intro certified
  apply original_report_excludes_target
  rw [report]
  exact fixed_target_evidence_iff.mp certified

theorem original_fallback_contains_zero : fallbackCertificate.outcome.contains (0 : ℝ) := by
  change ((-7 / 8 : ℚ) : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ ((9 / 8 : ℚ) : ℝ)
  norm_num

theorem original_interruption_is_retained :
    interruptedCertificate.outcome = .failed .interrupted := rfl

theorem interrupted_input_is_in_declared_envelope :
    (1 / 8 : ℝ) ∈ (reference.completed (0 : I)).bad := by
  apply (ContinuousCompleteExecution.interruptedExecution declared (0 : I)).failed_in_envelope
  change (if (1 / 8 : ℝ) < 1 / 4 then Outcome.failed .interrupted
      else Outcome.reported (ContinuousCompleteExecution.ideal (1 / 8))) = .failed .interrupted
  norm_num

private def riskRefusal (request report : String) : Option Failure :=
  match replayRisk (raw request) (raw report) limits with
  | .ok _ => none
  | .error error => some error

private def observedRefusal (request report : String) : Option Failure :=
  match replayObserved (raw request) (raw report) limits with
  | .ok _ => none
  | .error error => some error

private def originalJson (source : SourceIndex) : String :=
  "{\"bytes\":" ++ toString source.bytes ++ ",\"sha256\":\"" ++ source.digest ++ "\"}"

private def changeRiskSelection (original replacement : String) : Option Failure :=
  riskRefusal (riskRequest.replace original replacement) (riskReport.replace original replacement)

#guard riskRefusal riskRequest (riskReport.replace (originalJson lawFamily) (originalJson fixedTarget)) ==
  some .scopeMismatch
#guard riskRefusal riskRequest (riskReport.replace (originalJson envelope) (originalJson procedure)) ==
  some .scopeMismatch
#guard riskRefusal riskRequest (riskReport.replace r#""failure_upper":"1/2""# r#""failure_upper":"1/4""#) ==
  some .riskMismatch
#guard changeRiskSelection r#""execution_risk":"1/4""# r#""execution_risk":"-1/4""# == some .invalidDeclaration
#guard changeRiskSelection r#""sampling_risk":"1/4""# r#""sampling_risk":"4/5""# == some .invalidDeclaration
#guard riskRefusal riskRequest (riskReport.replace r#""execution_risk":"1/4","# "") == some .reportRejected
#guard riskRefusal riskRequest (riskReport.replace r#""failure_upper":"# r#""realized_target_member":true,"failure_upper":"#) ==
  some .reportRejected
#guard riskRefusal riskRequest reportedReport == some .reportRejected
#guard riskRefusal reportedRequest riskReport == some .requestRejected

#guard observedRefusal reportedRequest
  (reportedReport.replace (originalJson midpointParameter) (originalJson zeroParameter)) == some .scopeMismatch
#guard observedRefusal reportedRequest (reportedReport.replace (originalJson lateInput) (originalJson earlyInput)) ==
  some .scopeMismatch
#guard observedRefusal fallbackRequest interruptedReport == some .scopeMismatch
#guard observedRefusal reportedRequest (reportedReport.replace r#""dimension":[0,0,0,0,0,0,0]"#
  r#""dimension":[0,1,0,0,0,0,0]"#) == some .scopeMismatch
#guard observedRefusal reportedRequest (reportedReport.replace r#""lower":"5/8""# r#""lower":"3/2""#) ==
  some .reversedInterval
#guard observedRefusal fallbackRequest (fallbackReport.replace r#""upper":"9/8""# r#""upper":"-9/8""#) ==
  some .reversedInterval
#guard observedRefusal interruptedRequest (interruptedReport.replace r#","reason":"interrupted""# "") ==
  some .reportRejected
#guard observedRefusal interruptedRequest (interruptedReport.replace r#""reason":"interrupted""# r#""reason":"unknown""#) ==
  some .reportRejected
#guard observedRefusal interruptedRequest (interruptedReport.replace r#""reason":"interrupted""#
  r#""reason":"interrupted","interval":{"lower":"0/1","upper":"1/1"}"#) == some .reportRejected
#guard observedRefusal reportedRequest (reportedReport.replace r#""outcome":"# r#""realized_target_member":true,"outcome":"#) ==
  some .reportRejected
#guard observedRefusal fallbackRequest (fallbackReport.replace r#""outcome":"# r#""failure_upper":"1/2","outcome":"#) ==
  some .reportRejected
#guard observedRefusal reportedRequest riskReport == some .reportRejected
#guard observedRefusal riskRequest reportedReport == some .requestRejected

#print axioms original_all_parameters_and_executions
#print axioms original_report_excludes_target
#print axioms original_report_has_no_fixed_target_witness
#print axioms original_fallback_contains_zero
#print axioms original_interruption_is_retained
#print axioms interrupted_input_is_in_declared_envelope

end GeoLean.CompleteExecutionFixture
