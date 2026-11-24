import GeoLean.Coupling.WaterCarbonFeedbackClaim

namespace WaterCarbonFeedbackClaimProjectionFixture

open GeoLean.Coupling.WaterCarbonFeedbackClaim
open GeoLean.Coupling.WaterCarbonFeedbackBalance (Review StockComparison)
open GeoLean.Wire (Limits)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private def bytes (text : String) := text.toUTF8.data.toList

private def projected (limits : Limits) (bits : Nat) (report : Review) : Option (List UInt8) :=
  (projectReview limits bits report).map (·.bytes)

private def legacy : Review := ⟨.candidateOnly (13, 17 / 2), [], .unresolved, .rejected⟩

theorem legacyTerminalAndDistinctControls : projected {} 64 legacy = some (bytes
    (r#"{"baseline_balance_checks":null,"baseline_checkpoint_checks":null,"conditional_status":"REJECTED","controls":{"# ++
     r#""dissolved-carbon-stock":{"conditional_status":"REJECTED"},"receiving-water-volume":{"conditional_status":"OPEN"}},"# ++
     r#""legacy_terminal_candidate":{"dissolved-carbon-stock":"17/2","receiving-water-volume":"13/1"}}"#)) := by
  decide +kernel

private def unresolved : StockComparison := ⟨13, 1 / 2, none⟩
private def within : StockComparison := ⟨17 / 2, 1 / 2, some (-1 / 4, 0)⟩
private def bounded : Review := ⟨.enclosed (unresolved, within), [], .within, .within⟩

theorem boundedTerminalRetainsMissingAndSignedResiduals : projected {} 64 bounded = some (bytes
    (r#"{"baseline_balance_checks":{"dissolved-carbon-stock":{"balance_residual_enclosure":["-1/4","0/1"],"# ++
     r#""conditional_status":"WITHIN_TOLERANCE","maximum_absolute_balance_error":"1/2","signed_budget_endpoint":"17/2"},"# ++
     r#""receiving-water-volume":{"balance_residual_enclosure":null,"conditional_status":"OPEN","# ++
     r#""maximum_absolute_balance_error":"1/2","signed_budget_endpoint":"13/1"}},"baseline_checkpoint_checks":null,"# ++
     r#""conditional_status":"OPEN","controls":{"dissolved-carbon-stock":{"conditional_status":"WITHIN_TOLERANCE"},"# ++
     r#""receiving-water-volume":{"conditional_status":"WITHIN_TOLERANCE"}}}"#)) := by
  decide +kernel

private def invalid : Review := ⟨.enclosed ({ within with residual := some (1, 0) }, within),
  [], .within, .within⟩

theorem malformedBandRefused : projected {} 64 invalid = none := by decide +kernel

theorem boundedByteCountRefused : projected { bytes := 128 } 64 bounded = none := by decide +kernel

theorem boundedRationalWidthRefused : projected {} 1 legacy = none := by decide +kernel

#print axioms legacyTerminalAndDistinctControls
#print axioms boundedTerminalRetainsMissingAndSignedResiduals
#print axioms malformedBandRefused
#print axioms boundedByteCountRefused
#print axioms boundedRationalWidthRefused

end WaterCarbonFeedbackClaimProjectionFixture
