import GeoLean.UQ.PosteriorSource

namespace GeoLean.ContinuousUQRequestMismatchFixture

open GeoLean.UQ.PosteriorSource GeoLean.Wire

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def raw (text : String) : List UInt8 := text.toUTF8.data.toList

private def source := raw (include_str "../../fixtures/continuous_uq/posterior-source.json")
private def request := raw (include_str "../../fixtures/continuous_uq/posterior-request.json")
private def prior := raw (include_str "../../fixtures/continuous_uq/input-law.json")
private def likelihood := raw (include_str "../../fixtures/continuous_uq/likelihood.json")
private def narrowed := raw (include_str "../../fixtures/continuous_uq/posterior-narrowed-request.json")

private def sourcePin := "sha256:8fb5458f158edff8ccedc2931fda384a9b9f3a95e48e1e5bbb943ef5663f17b9"
private def priorPin := "sha256:cb86cb0b9ce6f865f6f4dfa07495af604d04f66172e586fbec24dd3c93dcd91c"
private def likelihoodPin := "sha256:b6aa3a0c4bf7e801b874003fcf336b63a5ce40aa9bbe52ca8d74542e2a722d90"
private def narrowerClaim : Request := ⟨sourcePin, 11 / 100, 0⟩

theorem original_request_accepted :
    (replay source request prior likelihood {} 256 sourcePin priorPin likelihoodPin).isSome = true := by
  decide +kernel

theorem narrower_request_decodes_and_is_valid :
    Fields.decodeBytes (decodeRequest 256) narrowed {} = some narrowerClaim ∧ narrowerClaim.Valid := by
  decide +kernel

theorem narrowed_transport_ceiling_refused :
    (replay source narrowed prior likelihood {} 256 sourcePin priorPin likelihoodPin).isNone = true := by
  decide +kernel

#print axioms original_request_accepted
#print axioms narrower_request_decodes_and_is_valid
#print axioms narrowed_transport_ceiling_refused

end GeoLean.ContinuousUQRequestMismatchFixture
