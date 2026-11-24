import GeoLean.Statistics.JointRiskProfileSource

namespace GeoLean.JointRiskCoverageNegativeFixture

open GeoLean.Statistics.JointRiskProfileSource
open GeoLean.Wire

private def requestText := include_str "../../fixtures/joint_risk_profile/request.json"
private def originalReportText := include_str "../../fixtures/joint_risk_profile/report.json"
private def alteredReportText := include_str "../../fixtures/joint_risk_profile/report-inflated-success.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 8192}

private def refusal (report : String) : Option Failure :=
  match replay (raw requestText) (raw report) limits with
  | .error reason => some reason
  | .ok _ => none

#guard refusal originalReportText == none
#guard refusal alteredReportText == some .coverageMismatch

theorem inflated_success_excludes_certificate {request report : List UInt8} {caps : Limits}
    (certificate : OriginalCertificate request report caps)
    (reported : certificate.report.successLower = 3 / 8)
    (risk : certificate.selected.totalRisk = 21 / 32) : False := by
  have exactCoverage := certificate.coverage_exact
  rw [reported, risk] at exactCoverage
  norm_num at exactCoverage

#print axioms inflated_success_excludes_certificate

end GeoLean.JointRiskCoverageNegativeFixture
