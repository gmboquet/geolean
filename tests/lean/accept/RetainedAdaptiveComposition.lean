import GeoLean.Statistics.StatisticalProcedureSource
import Mathlib.Tactic.Eval

namespace GeoLean.RetainedAdaptiveFixture

open GeoLean.Statistics.AdaptiveCompositionSource

set_option maxRecDepth 50000

private def packet : String := include_str "../../fixtures/adaptive_joint_risk/adaptive-consumer.json"
private def request : String := include_str "../../fixtures/adaptive_joint_risk/adaptive-request.json"
private def bytes (text : String) := text.toUTF8.data.toList
private def limits : GeoLean.Wire.Limits := {bytes := 8192}
private def requested : Claim := ⟨1/8, 1/8, 1/4, 1/16, 7/16⟩

theorem archival_packet : decodeBytes decodePacket (bytes packet) limits = some requested := by decide +kernel
theorem archival_request : decodeBytes decodeClaim (bytes request) limits = some requested := by decide +kernel

private def original : OriginalCertificate (bytes packet) (bytes request) limits requested :=
  ⟨requested, archival_packet, archival_request, rfl, by decide +kernel⟩

theorem exact_original_coverage : Meaning (bytes packet) (bytes request) limits requested ∧ requested.coverage :=
  original.sound

private def switchedTheorem : String := eval% (packet.replace "stopped_selected_failure_coverage" "joint_coverage")
private def switchedLaw : String := eval% (request.replace "normalized-unit-lebesgue/v1" "fitted-histories/v1")

theorem stale_theorem_refused : decodeBytes decodePacket (bytes switchedTheorem) limits = none := by decide +kernel
theorem stale_law_refused : decodeBytes decodeClaim (bytes switchedLaw) limits = none := by decide +kernel

#print axioms archival_packet
#print axioms archival_request
#print axioms exact_original_coverage
#print axioms stale_theorem_refused
#print axioms stale_law_refused

end GeoLean.RetainedAdaptiveFixture
