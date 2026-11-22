import GeoLean.Dynamics.VectorQuadraticTrajectory
import Mathlib.Tactic.Eval

namespace GeoLean.VectorQuadraticTrajectoryReplayFixture

open Set GeoLean.Wire GeoLean.Nonlinear
open GeoLean.Dynamics.VectorQuadraticTrajectory
open GeoLean.Dynamics.VectorQuadraticTwoStepSource (Claim Valid decodePacket)

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private def requestSource := include_str "../../fixtures/vector_quadratic_trajectory/request.json"
private def packetSource := include_str "../../fixtures/vector_quadratic_trajectory/solver.json"
private def bytes (source : String) := source.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}

private def claim : Claim :=
  ⟨⟨41 / 80, 39 / 80, 33681 / 64000, 30479 / 64000, 81 / 6400, 81 / 6400, 79 / 6400,
      79 / 6400, 81 / 6400, 3, lotkaVolterraGrowth, lotkaVolterraTrajectoryError⟩,
   ⟨44240700801 / 81920000000, 38089027199 / 81920000000,
     37256201209505809913601 / 67108864000000000000000,
     30524380051970030086399 / 67108864000000000000000,
     89325273147409913601 / 6710886400000000000000, 89325273147409913601 / 6710886400000000000000,
     78865793128430086399 / 6710886400000000000000, 78865793128430086399 / 6710886400000000000000,
     89325273147409913601 / 6710886400000000000000,
     lotkaVolterraTwoStepGrowth, lotkaVolterraTwoStepTrajectoryError⟩⟩

private def demand : Demand :=
  ⟨37256201209505809913601 / 67108864000000000000000,
   30524380051970030086399 / 67108864000000000000000, 1 / 3⟩

private theorem request_loaded :
    Fields.decodeBytes decodeDemand (bytes requestSource) limits = some demand := by
  decide +kernel

private theorem packet_loaded :
    Fields.decodeBytes decodePacket (bytes packetSource) limits = some claim := by
  decide +kernel

private theorem valid_claim : Valid claim := by decide +kernel

theorem selected_radius_is_between_quarter_and_third :
    1 / 4 < claim.second.trajectoryError ∧ claim.second.trajectoryError ≤ 1 / 3 := by
  decide +kernel

private def checked : OriginalReplay (bytes requestSource) (bytes packetSource) limits :=
  ⟨demand, request_loaded, claim, ⟨claim, packet_loaded, rfl, valid_claim⟩,
    ⟨rfl, rfl⟩, selected_radius_is_between_quarter_and_third.2⟩

private theorem replay_loaded {request packet : List UInt8} {d : Demand} {c : Claim}
    (requestRead : Fields.decodeBytes decodeDemand request limits = some d)
    (packetRead : Fields.decodeBytes decodePacket packet limits = some c)
    (valid : Valid c) (output : d.Matches c) (radius : c.second.trajectoryError ≤ d.maximumError) :
    (replay request packet limits).toOption.isSome = true := by
  unfold replay
  split
  · rename_i noRequest
    rw [requestRead] at noRequest
    contradiction
  · rename_i actual actualRead
    have same := Option.some.inj (actualRead.symm.trans requestRead)
    subst actual
    split
    · rename_i noPacket
      rw [packetRead] at noPacket
      contradiction
    · rename_i actual actualRead
      have same := Option.some.inj (actualRead.symm.trans packetRead)
      subst actual
      simp only [dif_pos valid, dif_pos output, dif_pos radius]
      rfl

theorem original_model_request_and_solver_replayed :
    (replay (bytes requestSource) (bytes packetSource) limits).toOption.isSome = true :=
  replay_loaded request_loaded packet_loaded valid_claim ⟨rfl, rfl⟩
    selected_radius_is_between_quarter_and_third.2

theorem original_outputs_bound_actual_in_box_solution {solution : ℝ → State}
    (model : FollowsModel solution 0 (1 / 5)) (initial : solution 0 = initialState) :
    dist demand.endpoint (solution (1 / 5)) ≤ 1 / 3 ∧
    ∀ segment ∈ segments claim, ∀ t ∈ Icc segment.start segment.finish,
      dist (segment.at t) (solution t) ≤ 1 / 3 := by
  have result := checked.continuous model initial
  have demandRadius : (checked.demand.maximumError : ℝ) = 1 / 3 := by
    norm_num [checked, demand]
  rw [demandRadius] at result
  exact result

private theorem rejects_request {request packet : List UInt8}
    (unreadable : Fields.decodeBytes decodeDemand request limits = none) :
    replay request packet limits = .error .requestRejected := by
  unfold replay
  split
  · rfl
  · rename_i _ decoded
    rw [unreadable] at decoded
    contradiction

private theorem rejects_packet {request packet : List UInt8} {d : Demand}
    (requestRead : Fields.decodeBytes decodeDemand request limits = some d)
    (unreadable : Fields.decodeBytes decodePacket packet limits = none) :
    replay request packet limits = .error .packetRejected := by
  unfold replay
  split
  · rename_i missing
    rw [requestRead] at missing
    contradiction
  · split
    · rfl
    · rename_i _ decoded
      rw [unreadable] at decoded
      contradiction

private def failureCode {request packet : List UInt8} :
    Except Failure (OriginalReplay request packet limits) → Option Failure
  | .error failure => some failure
  | .ok _ => none

private theorem failure_after_decode {request packet : List UInt8} {d : Demand} {c : Claim}
    (requestRead : Fields.decodeBytes decodeDemand request limits = some d)
    (packetRead : Fields.decodeBytes decodePacket packet limits = some c) :
    failureCode (replay request packet limits) =
      if ¬ Valid c then some .stageArithmeticRejected
      else if ¬ d.Matches c then some .endpointMismatch
      else if d.maximumError < c.second.trajectoryError then some .maximumErrorExceeded
      else none := by
  unfold replay
  split
  · rename_i noRequest
    rw [requestRead] at noRequest
    contradiction
  · rename_i actual actualRead
    have same := Option.some.inj (actualRead.symm.trans requestRead)
    subst actual
    split
    · rename_i noPacket
      rw [packetRead] at noPacket
      contradiction
    · rename_i actual actualRead
      have same := Option.some.inj (actualRead.symm.trans packetRead)
      subst actual
      by_cases valid : Valid c
      · by_cases endpoint : d.Matches c
        · by_cases radius : c.second.trajectoryError ≤ d.maximumError
          · simp [valid, endpoint, radius, not_lt_of_ge radius, failureCode]
          · simp [valid, endpoint, radius, lt_of_not_ge radius, failureCode]
        · simp [valid, endpoint, failureCode]
      · simp [valid, failureCode]

private def foreignModel (source : String) :=
  source.replace r#"["0/1","-1/2"]"# r#"["0/1","-1/3"]"#

private def foreignRequest : String := eval% (foreignModel requestSource)
private def foreignPacket : String := eval% (foreignModel packetSource)

theorem changed_quadratic_model_refused_by_both_original_readers :
    replay (bytes foreignRequest) (bytes foreignPacket) limits = .error .requestRejected ∧
    replay (bytes requestSource) (bytes foreignPacket) limits = .error .packetRejected :=
  ⟨rejects_request (by decide +kernel), rejects_packet request_loaded (by decide +kernel)⟩

private def wrongClock : String := eval% (packetSource.replace r#""end":"1/5""# r#""end":"1/4""#)

theorem changed_second_clock_refused :
    replay (bytes requestSource) (bytes wrongClock) limits = .error .packetRejected :=
  rejects_packet request_loaded (by decide +kernel)

theorem convergence_header_alone_refused :
    replay (bytes requestSource) (bytes r#"{"status":"converged","trajectory_error":"0/1"}"#)
      limits = .error .packetRejected :=
  rejects_packet request_loaded (by decide +kernel)

private def wrongMidpoint : String :=
  eval% (packetSource.replace "44240700801/81920000000" "3/5")

theorem readable_false_second_midpoint_refused :
    failureCode (replay (bytes requestSource) (bytes wrongMidpoint) limits) =
      some .stageArithmeticRejected := by
  let wrong := {claim with second := {claim.second with midpoint0 := 3 / 5}}
  have decoded : Fields.decodeBytes decodePacket (bytes wrongMidpoint) limits = some wrong := by
    decide +kernel
  rw [failure_after_decode request_loaded decoded]
  exact if_pos (by decide +kernel)

private def foreignEndpoint : String :=
  eval% (requestSource.replace "37256201209505809913601/67108864000000000000000" "3/5")

theorem independently_selected_foreign_endpoint_refused :
    failureCode (replay (bytes foreignEndpoint) (bytes packetSource) limits) =
      some .endpointMismatch := by
  let wrong := {demand with endpoint0 := 3 / 5}
  have decoded : Fields.decodeBytes decodeDemand (bytes foreignEndpoint) limits = some wrong := by
    decide +kernel
  rw [failure_after_decode decoded packet_loaded, if_neg (not_not.mpr valid_claim)]
  exact if_pos (by decide +kernel)

private def tighterRadius : String :=
  eval% (requestSource.replace r#""maximum_error":"1/3""# r#""maximum_error":"1/4""#)

theorem independently_selected_tighter_radius_refused :
    failureCode (replay (bytes tighterRadius) (bytes packetSource) limits) =
      some .maximumErrorExceeded := by
  let tighter := {demand with maximumError := 1 / 4}
  have decoded : Fields.decodeBytes decodeDemand (bytes tighterRadius) limits = some tighter := by
    decide +kernel
  rw [failure_after_decode decoded packet_loaded, if_neg (not_not.mpr valid_claim),
    if_neg (not_not.mpr (show tighter.Matches claim from ⟨rfl, rfl⟩))]
  exact if_pos selected_radius_is_between_quarter_and_third.1

#print axioms selected_radius_is_between_quarter_and_third
#print axioms original_model_request_and_solver_replayed
#print axioms original_outputs_bound_actual_in_box_solution
#print axioms changed_quadratic_model_refused_by_both_original_readers
#print axioms changed_second_clock_refused
#print axioms convergence_header_alone_refused
#print axioms readable_false_second_midpoint_refused
#print axioms independently_selected_foreign_endpoint_refused
#print axioms independently_selected_tighter_radius_refused

end GeoLean.VectorQuadraticTrajectoryReplayFixture
