import GeoLean.UQ.ForwardExecution

namespace GeoLean.ForwardExecutionRequestMismatchFixture

open GeoLean.UQ.ForwardSource
open GeoLean.Wire

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def raw (text : String) : List UInt8 := text.toUTF8.data.toList

private def source := raw (include_str "../../fixtures/forward_joint_execution/forward-source.json")
private def request := raw (include_str "../../fixtures/forward_joint_execution/forward-request.json")
private def law := raw (include_str "../../fixtures/forward_joint_execution/input-law.json")
private def push := raw (include_str "../../fixtures/forward_joint_execution/pushforward.json")
private def narrowed := raw (include_str "../../fixtures/forward_execution/narrowed-request.json")

private def sourcePin := "sha256:bde123a2bf5edfd33d8c9c90540c2a18dad7c36463612f6cfda98b130d5f7bb4"
private def lawPin := "sha256:9d8048f70b2083873bffbb445bd1ddf6473c4942adff17c371e12425a855c53f"
private def pushPin := "sha256:3fab3ae475d0bf1d7803a58734d4c99cde71e1d85aa3f3966532058208e79d35"
private def narrowerClaim : Request := ⟨sourcePin, 59 / 100, 3 / 10⟩

theorem original_request_accepted :
    (replay source request law push {} 256 sourcePin lawPin pushPin).isSome = true := by
  decide +kernel

theorem narrower_request_decodes_and_is_valid :
    Fields.decodeBytes (decodeRequest 256) narrowed {} = some narrowerClaim ∧ narrowerClaim.Valid := by
  decide +kernel

theorem narrowed_output_interval_refused :
    (replay source narrowed law push {} 256 sourcePin lawPin pushPin).isNone = true := by
  decide +kernel

#print axioms original_request_accepted
#print axioms narrower_request_decodes_and_is_valid
#print axioms narrowed_output_interval_refused

end GeoLean.ForwardExecutionRequestMismatchFixture
