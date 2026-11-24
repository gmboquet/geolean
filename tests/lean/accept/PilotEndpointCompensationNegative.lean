import GeoLean.Statistics.PilotEndpointSource

namespace GeoLean.PilotEndpointCompensationNegativeFixture

open GeoLean.Statistics.PilotEndpointRisk
open GeoLean.Statistics.PilotEndpointSource
open GeoLean.Wire

private def requestText := include_str "../../fixtures/pilot_endpoint_risk/bloom-interim-request.json"
private def originalReportText := include_str "../../fixtures/pilot_endpoint_risk/bloom-interim-report.json"
private def changedReportText :=
  include_str "../../fixtures/pilot_endpoint_risk/bloom-interim-report-promoted.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 32768}

private def refusal (report : String) : Option Failure :=
  match replay (raw requestText) (raw report) limits with
  | .error reason => some reason
  | .ok _ => none

#guard refusal originalReportText == none
#guard refusal changedReportText == some .decisionMismatch

theorem unresolved_endpoint_excludes_portfolio_pass {request report : List UInt8} {caps : Limits}
    (certificate : OriginalCertificate request report caps) {entry : Case}
    (retained : entry ∈ certificate.selected.cases) (stillOpen : entry.decision = .unresolved) :
    certificate.report.overall ≠ .pass := by
  intro pass
  have allPassed := (Declaration.passing_means_every_endpoint certificate.selected).mp
    (certificate.exact_decision.symm.trans pass)
  have endpointPassed := allPassed.2 entry retained
  rw [stillOpen] at endpointPassed
  cases endpointPassed

#print axioms unresolved_endpoint_excludes_portfolio_pass

end GeoLean.PilotEndpointCompensationNegativeFixture
