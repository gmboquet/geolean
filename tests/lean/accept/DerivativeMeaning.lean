import GeoLean.Dynamics.DerivativeMeaning

namespace GeoLean.DerivativeMeaningFixture

open GeoLean.Dynamics.DerivativeMeaning
open GeoLean.Wire

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def originalRequest := include_str "../../fixtures/derivative_meaning/request.json"
private def originalPacket := include_str "../../fixtures/derivative_meaning/packet.json"
private def raw (source : String) := source.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}

private def declaration : Declaration :=
  ⟨⟨"sha256:5683f4b7c8a62fc4e105f559ba086aa7a77ccf70abb0a97a5b5c9b79ebcad269", 11⟩,
   ⟨"sha256:b889efc2215e3ef7f9f6da9d0026c2e75a2b1a0a7e20e961f1dd8a66e52e942d", 11⟩,
   ⟨"sha256:fb56a02b8e773bde29e5afebc23873ae7efd3efc831abfcdc19517200d893817", 22⟩,
   ⟨"sha256:725f2d3043e3dff611356679cfd153549c6a7836c703c5e503973e2f6613af47", 28⟩,
   {length := 1}, {length := 2}, {length := 1}, ⟨-1 / 10, 1 / 10⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩,
   .ordinary, .analytic, .notApplicable, .notApplicable, .notApplicable⟩

private def request : Request := ⟨declaration, 1 / 100, 1 / 5⟩
private def packet : Packet := ⟨declaration, ⟨⟨0, 0⟩, ⟨2, 0⟩, 1 / 100, 1 / 5⟩⟩

private theorem original_request_loaded :
    Fields.decodeBytes decodeRequest (raw originalRequest) limits = some request := by
  decide +kernel

private theorem original_packet_loaded :
    Fields.decodeBytes decodePacket (raw originalPacket) limits = some packet := by
  decide +kernel

private def checked : Certificate (raw originalRequest) (raw originalPacket) limits :=
  ⟨request, packet, original_request_loaded, original_packet_loaded, rfl, by decide +kernel,
    by decide +kernel, le_rfl, le_rfl⟩

#guard ((replay (raw originalRequest) (raw originalPacket) limits).toOption.map
  (fun proof => (proof.packet.report.forwardError, proof.packet.report.derivativeError))) ==
  some (1 / 100, 1 / 5)

theorem analytic_primal_and_model_derivatives_match_originals {point : ℝ}
    (inDomain : point ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10)) :
    HasDerivAt declaration.primal.at (packet.report.primalDerivative.at point) point ∧
    HasDerivAt declaration.approximation.at (packet.report.approximationDerivative.at point) point := by
  have actualDomain : point ∈ Set.Icc (checked.request.declaration.domain.lower : ℝ)
      (checked.request.declaration.domain.upper : ℝ) := by
    simpa [checked, request, declaration] using inDomain
  have result := checked.real_errors actualDomain
  exact ⟨result.1, result.2.1⟩

theorem exact_endpoint_errors_are_independent :
    |declaration.approximation.at (1 / 10) - declaration.primal.at (1 / 10)| = (1 / 100 : ℝ) ∧
    |packet.report.approximationDerivative.at (1 / 10) - packet.report.primalDerivative.at (1 / 10)| =
      (1 / 5 : ℝ) := by
  norm_num [declaration, packet, Quadratic.at, Affine.at]

theorem reported_derivative_cap_does_not_follow_from_the_forward_cap :
    ¬ |packet.report.approximationDerivative.at (1 / 10) - packet.report.primalDerivative.at (1 / 10)| ≤
      (request.maximumForward : ℝ) := by
  rw [exact_endpoint_errors_are_independent.2]
  norm_num [request]

private def reason (selected submitted : String) : Option Failure :=
  match replay (raw selected) (raw submitted) limits with
  | .error failure => some failure
  | .ok _ => none

private def changeBoth (before after : String) : Option Failure :=
  reason (originalRequest.replace before after) (originalPacket.replace before after)

#guard reason (originalRequest.replace r#""maximum_derivative_error":"1/5""#
    r#""maximum_derivative_error":"1/100""#) originalPacket == some .derivativeErrorExceeded
#guard reason (originalRequest.replace r#""maximum_forward_error":"1/100""#
    r#""maximum_forward_error":"1/200""#) originalPacket == some .forwardErrorExceeded
#guard reason originalRequest (originalPacket.replace r#""slope":"2/1""# r#""slope":"0/1""#) ==
  some .reportMismatch
#guard reason originalRequest (originalPacket.replace r#""derivative_error":"1/5""#
    r#""derivative_error":"1/100""#) == some .reportMismatch
#guard reason originalRequest (originalPacket.replace r#""square":"0/1""# r#""square":"2/1""#) ==
  some .scopeMismatch
#guard reason originalRequest (originalPacket.replace r#""lower":"-1/10""# r#""lower":"-1/5""#) ==
  some .scopeMismatch
#guard reason originalRequest (originalPacket.replace
    "fb56a02b8e773bde29e5afebc23873ae7efd3efc831abfcdc19517200d893817"
    "0b56a02b8e773bde29e5afebc23873ae7efd3efc831abfcdc19517200d893817") == some .scopeMismatch
#guard changeBoth r#""derivative_notion":"ordinary""# r#""derivative_notion":"event_time""# ==
  some .unsupportedProfile
#guard changeBoth r#""approximation_relation":"analytic""# r#""approximation_relation":"surrogate""# ==
  some .unsupportedProfile
#guard changeBoth r#""derivative":[1,0,0,0,0,0,0]"# r#""derivative":[0,0,0,0,0,0,0]"# ==
  some .unsupportedProfile

private def invented : String :=
  r#"{"evidence":{"bytes":28,"sha256":"sha256:725f2d3043e3dff611356679cfd153549c6a7836c703c5e503973e2f6613af47"}}"#

#guard changeBoth r#""event_and_reset":"not_applicable""# (r#""event_and_reset":"# ++ invented) ==
  some .unsupportedProfile
#guard changeBoth r#""implicit_solve":"not_applicable""# (r#""implicit_solve":"# ++ invented) ==
  some .unsupportedProfile
#guard changeBoth r#""estimator_statistics":"not_applicable""# (r#""estimator_statistics":"# ++ invented) ==
  some .unsupportedProfile
#guard reason originalRequest (originalPacket.replace r#""estimator_statistics":"not_applicable","# "") ==
  some .packetRejected

#print axioms analytic_primal_and_model_derivatives_match_originals
#print axioms exact_endpoint_errors_are_independent
#print axioms reported_derivative_cap_does_not_follow_from_the_forward_cap

end GeoLean.DerivativeMeaningFixture
