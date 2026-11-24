import GeoLean.RecordedRun

namespace GeoLean.OmittedCheckpointReceiptFixture

open GeoLean.Statistics.CheckpointCampaign GeoLean.Statistics.CheckpointCampaignSource

set_option maxRecDepth 60000

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList
private def request := bytes (include_str "../../fixtures/checkpoint_campaign/request.json")
private def issuedReport := bytes (include_str "../../fixtures/checkpoint_campaign/issued-report.json")
private def omittedReport := bytes (include_str "../../fixtures/checkpoint_campaign/omitted-withheld-report.json")
private def limits : Wire.Limits := { bytes := 16384 }

private def withheldReservation : General.SourceIndex := ⟨"sha256:c163bee9e9bc44c137a7c5b6c793b8c8a6b0b034e76593cecb90ef8ac6e25aa9", 305⟩

private def retained (report : Report) : List (General.SourceIndex × Disposition) :=
  report.receipts.map (fun row => (row.reservation, row.disposition))

private def hasWithheld (report : Report) : Bool :=
  decide ((withheldReservation, Disposition.withheld) ∈ retained report)

#guard ((replay request issuedReport limits).toOption.map fun result => hasWithheld result.report) == some true

#guard ((Wire.Fields.decodeBytes decodeReport omittedReport limits).map hasWithheld) == some false

private def refusal : Option Failure :=
  match replay request omittedReport limits with
  | .ok _ => none
  | .error failure => some failure

#guard refusal == some .receiptsMismatch

theorem accepted_report_cannot_omit_withheld_receipt
    (issued : OriginalCertificate request issuedReport limits)
    (altered : OriginalCertificate request omittedReport limits)
    (present : (withheldReservation, Disposition.withheld) ∈ retained issued.report)
    (absent : (withheldReservation, Disposition.withheld) ∉ retained altered.report) : False := by
  have same : retained issued.report = retained altered.report :=
    (RecordedRun.checkpoint_replays_preserve_declared_charge issued altered).2.1
  exact absent (same ▸ present)

#print axioms accepted_report_cannot_omit_withheld_receipt

end GeoLean.OmittedCheckpointReceiptFixture
