import GeoLean.Statistics.CompleteExecutionSource

namespace GeoLean.CompleteExecutionMembershipNegativeFixture

open GeoLean.Statistics.CompleteExecutionSource
open GeoLean.Wire

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private def requestText := include_str "../../fixtures/complete_execution/reported-request.json"
private def originalReportText := include_str "../../fixtures/complete_execution/reported-report.json"
private def changedReportText :=
  include_str "../../fixtures/complete_execution/reported-report-membership-asserted.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}

theorem original_observed_report_is_admitted :
    (replayObserved (raw requestText) (raw originalReportText) limits).toOption.isSome = true := by
  decide +kernel

theorem added_membership_assertion_is_refused :
    (match replayObserved (raw requestText) (raw changedReportText) limits with
    | .error reason => some reason
    | .ok _ => none) = some .reportRejected := by
  decide +kernel

#print axioms original_observed_report_is_admitted
#print axioms added_membership_assertion_is_refused

end GeoLean.CompleteExecutionMembershipNegativeFixture
