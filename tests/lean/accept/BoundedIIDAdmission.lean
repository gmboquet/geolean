import GeoLean.Statistics.BoundedIIDSource

namespace GeoLean.BoundedIIDAdmissionFixture

open GeoLean.Statistics.BoundedIIDSource
open GeoLean.Statistics.BoundedIID GeoLean.Wire

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

private def packetText := include_str "../../fixtures/proof_program_replay/mean-source.json"
private def requestText := include_str "../../fixtures/proof_program_replay/mean-request.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}

private def parameters : Parameters :=
  ⟨1000, 0, 1, 1 / 1000, 1 / 20, 51 / 1000, 1 / 20, 4⟩

theorem original_request_and_packet_are_admitted :
    (replay (raw packetText) (raw requestText) limits).toOption.isSome = true :=
  replay_admitted_iff.mpr
    ⟨claim parameters, parameters, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

#print axioms original_request_and_packet_are_admitted

end GeoLean.BoundedIIDAdmissionFixture
