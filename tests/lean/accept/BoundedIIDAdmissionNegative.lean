import GeoLean.Statistics.BoundedIIDSource

namespace GeoLean.BoundedIIDAdmissionNegativeFixture

open GeoLean.Statistics.BoundedIIDSource
open GeoLean.Wire

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

private def packetText := include_str "../../fixtures/proof_program_replay/mean-source.json"
private def originalRequestText := include_str "../../fixtures/proof_program_replay/mean-request.json"
private def changedRequestText :=
  include_str "../../fixtures/proof_program_replay/mean-request-risk-tightened.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}
private def originalClaim : Claim := ⟨1000, 0, 1, 1 / 1000, 1 / 20, 51 / 1000, 1 / 20⟩

theorem changed_request_decodes_to_exact_tighter_risk :
    decodeBytes decodeClaim (raw originalRequestText) limits = some originalClaim ∧
    decodeBytes decodeClaim (raw changedRequestText) limits = some {originalClaim with risk := 1 / 25} :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem original_packet_refuses_tighter_request :
    (match replay (raw packetText) (raw changedRequestText) limits with
      | .error reason => some reason
      | .ok _ => none) = some .claimMismatch := by
  decide +kernel

#print axioms changed_request_decodes_to_exact_tighter_risk
#print axioms original_packet_refuses_tighter_request

end GeoLean.BoundedIIDAdmissionNegativeFixture
