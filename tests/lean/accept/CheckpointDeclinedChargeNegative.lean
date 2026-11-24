import GeoLean.Statistics.CheckpointCampaignSource

namespace GeoLean.CheckpointDeclinedChargeNegativeFixture

open GeoLean.Statistics.CheckpointCampaignSource
open GeoLean.Wire

private def requestText := include_str "../../fixtures/checkpoint_campaign/request.json"
private def originalReportText := include_str "../../fixtures/checkpoint_campaign/declined-report.json"
private def changedReportText := include_str "../../fixtures/checkpoint_campaign/declined-report-completed-only.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 16384}

private def refusal (report : String) : Option Failure :=
  match replay (raw requestText) (raw report) limits with
  | .error reason => some reason
  | .ok _ => none

#guard refusal originalReportText == none
#guard refusal changedReportText == some .chargeMismatch

theorem completed_only_charge_excludes_certificate {request report : List UInt8} {caps : Limits}
    (certificate : OriginalCertificate request report caps)
    (completedCharge : certificate.report.chargedRisk = 1 / 60)
    (journalCharge : certificate.selected.allocated = 1 / 15) : False := by
  have exactCharge := certificate.exact_charge
  rw [completedCharge, journalCharge] at exactCharge
  norm_num at exactCharge

#print axioms completed_only_charge_excludes_certificate

end GeoLean.CheckpointDeclinedChargeNegativeFixture
