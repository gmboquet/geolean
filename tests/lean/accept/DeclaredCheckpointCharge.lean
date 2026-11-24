import GeoLean.RecordedRun

namespace GeoLean.DeclaredCheckpointChargeFixture

open GeoLean.Statistics.CheckpointCampaign GeoLean.Statistics.CheckpointCampaignSource

set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList
private def request := bytes (include_str "../../fixtures/checkpoint_campaign/request.json")
private def issuedReport := bytes (include_str "../../fixtures/checkpoint_campaign/issued-report.json")
private def declinedReport := bytes (include_str "../../fixtures/checkpoint_campaign/declined-report.json")
private def limits : Wire.Limits := { bytes := 16384 }

private def issuedReservation : General.SourceIndex :=
  ⟨"sha256:1d7e0af613edff0c67a034304c8690b8b4d2dd1a65a0f702c8903495885d7f5d", 306⟩

private def dispositions : List Disposition := [.failed, .completed, .withheld, .completed]

private def checked (originalReport : List UInt8) :=
  (replay request originalReport limits).toOption

private def summary (report : Report) :=
  (report.receipts.map Receipt.disposition, report.chargedRisk, report.issued)

#guard ((checked issuedReport).map (fun result => summary result.report)) ==
  some (dispositions, (1 / 15 : ℚ), some issuedReservation)

#guard ((checked declinedReport).map (fun result => summary result.report)) ==
  some (dispositions, (1 / 15 : ℚ), none)

/-- Specialize the theorem to certificates indexed by the three exact
fixture originals. The runtime checks above require both admissions. -/
theorem original_replays_preserve_declared_charge
    (issued : OriginalCertificate request issuedReport limits)
    (declined : OriginalCertificate request declinedReport limits) :
    issued.selected = declined.selected ∧
    issued.report.receipts.map (fun row => (row.reservation, row.disposition)) =
      declined.report.receipts.map (fun row => (row.reservation, row.disposition)) ∧
    issued.report.chargedRisk = declined.report.chargedRisk :=
  RecordedRun.checkpoint_replays_preserve_declared_charge issued declined

#print axioms original_replays_preserve_declared_charge

end GeoLean.DeclaredCheckpointChargeFixture
