import GeoLean.Statistics.AdaptiveRiskUseSource

namespace GeoLean.AdaptiveRiskIssuanceNegativeFixture

open GeoLean.Statistics.AdaptiveRiskUseSource
open GeoLean.General (SourceIndex)
open GeoLean.Wire

set_option maxRecDepth 30000
set_option maxHeartbeats 14000000

private def requestText := include_str "../../fixtures/adaptive_risk_use/request.json"
private def originalReportText := include_str "../../fixtures/adaptive_risk_use/issued-report.json"
private def changedReportText := include_str "../../fixtures/adaptive_risk_use/issued-report-withheld.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 8192}

private def refusal (report : String) : Option Failure :=
  match replay (raw requestText) (raw report) limits with
  | .error failure => some failure
  | .ok _ => none

#guard refusal originalReportText == none
#guard refusal changedReportText == some .issuanceMismatch

private def completedAttempt : SourceIndex :=
  ⟨"sha256:8ff22fa42cd0d831c116006a64cfaad84cad03f82b29589754fe1e0a2b3ae46f", 56⟩
private def failedAttempt : SourceIndex :=
  ⟨"sha256:82a73683cee7f0bd50a9e7a5c486f024787aaa30d93c54d6fbe6863f1a890d7b", 57⟩
private def withheldAttempt : SourceIndex :=
  ⟨"sha256:f52e08c4358c1d416ec6b76f37becda896449b966d84546094c99751313f03fa", 63⟩

private def retainedStatuses : List (SourceIndex × Status) :=
  [(completedAttempt, .completed), (failedAttempt, .failed), (withheldAttempt, .withheld)]

theorem certificate_issuance_requires_completed_receipt {request report : List UInt8} {caps : Limits}
    (certificate : OriginalCertificate request report caps) {attempt : SourceIndex}
    (claimed : certificate.report.issued = some attempt) :
    ∃ row ∈ certificate.report.receipts, row.attempt = attempt ∧ row.status = .completed := by
  have valid := certificate.completed_issuance
  simpa only [Report.Issuable, claimed] using valid

theorem withheld_attempt_cannot_issue (report : Report)
    (selected : report.issued = some withheldAttempt)
    (retained : (report.receipts.map fun row => (row.attempt, row.status)) = retainedStatuses) :
    ¬ report.Issuable := by
  intro authorized
  rw [Report.Issuable, selected] at authorized
  obtain ⟨row, present, attempt, status⟩ := authorized
  have completed : (withheldAttempt, Status.completed) ∈ retainedStatuses := by
    rw [← retained, ← attempt, ← status]
    exact List.mem_map.mpr ⟨row, present, rfl⟩
  exact (by decide : (withheldAttempt, Status.completed) ∉ retainedStatuses) completed

#print axioms certificate_issuance_requires_completed_receipt
#print axioms withheld_attempt_cannot_issue

end GeoLean.AdaptiveRiskIssuanceNegativeFixture
