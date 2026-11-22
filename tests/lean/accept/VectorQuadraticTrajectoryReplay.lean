import GeoLean.Dynamics.VectorQuadraticTrajectory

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

#print axioms selected_radius_is_between_quarter_and_third
#print axioms original_model_request_and_solver_replayed
#print axioms original_outputs_bound_actual_in_box_solution

end GeoLean.VectorQuadraticTrajectoryReplayFixture
