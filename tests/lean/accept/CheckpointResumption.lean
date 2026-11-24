import GeoLean.RecordedRun

namespace GeoLean.CheckpointResumptionFixture

open GeoLean.RecordedRun GeoLean.Statistics.CheckpointCampaign GeoLean.Statistics.CheckpointCampaignSource

set_option maxRecDepth 60000
set_option maxHeartbeats 60000000

private def raw (text : String) : List UInt8 := text.toUTF8.data.toList

private def request := raw (include_str "../../fixtures/checkpoint_campaign/request.json")
private def issuedReport := raw (include_str "../../fixtures/checkpoint_campaign/issued-report.json")
private def limits : Wire.Limits := {bytes := 16384}

private def issuedReservation : General.SourceIndex :=
  ⟨"sha256:1d7e0af613edff0c67a034304c8690b8b4d2dd1a65a0f702c8903495885d7f5d", 306⟩

private def summary (report : Report) :=
  (report.receipts.map Receipt.disposition, report.chargedRisk, report.issued)

private def unchangedResumeMatches : Bool :=
  ((replayCheckpointResumption request issuedReport issuedReport limits).toOption.map
    (fun checked => summary checked.after.report)) ==
    some ([.failed, .completed, .withheld, .completed], (1/15 : ℚ), some issuedReservation)

#guard unchangedResumeMatches
#eval if unchangedResumeMatches then "RESUMED: four original attempts, 1/15 charged risk, same issuance"
  else "UNEXPECTED: changed original checkpoint accounting"

theorem unchanged_resume_preserves_exact_history
    (checked : CheckpointResumption request issuedReport issuedReport limits) :
    checked.before.report.receipts = checked.after.report.receipts ∧
    checked.before.report.issued = checked.after.report.issued ∧
    checked.before.report.chargedRisk = checked.after.report.chargedRisk :=
  let accounting := checked.preserves_accounting
  ⟨accounting.2.1, accounting.2.2.1, accounting.2.2.2.1⟩

#print axioms unchanged_resume_preserves_exact_history

private def declinedReport := raw (include_str "../../fixtures/checkpoint_campaign/declined-report.json")

private def changedIssuanceRefused : Bool :=
  (replay request declinedReport limits).toOption.isSome &&
    match replayCheckpointResumption request issuedReport declinedReport limits with
    | .error .changedReport => true
    | _ => false

#guard changedIssuanceRefused
#eval if changedIssuanceRefused then "REFUSED: changed issuance after independent report admission"
  else "UNEXPECTED: changed checkpoint accounting accepted"

end GeoLean.CheckpointResumptionFixture
