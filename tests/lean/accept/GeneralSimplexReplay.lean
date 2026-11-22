import GeoLean.FEM.SourceWire
import Mathlib.Tactic.Eval

namespace GeoLean.GeneralSimplexReplayFixture
open GeoLean.FEM.Source GeoLean.FEM.Source.Wire
open GeoLean.Wire

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private def packetSource := include_str "../../fixtures/fem_simplex/two-tetrahedra-packet.json"
private def requestSource := include_str "../../fixtures/fem_simplex/two-tetrahedra-claim.json"
private def bytes (source : String) := source.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}

private def model : Model :=
  ⟨[[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1],
      [2, 0, 0], [3, 0, 0], [2, 1, 0], [2, 0, 1]],
    [[0, 1, 2, 3], [4, 5, 6, 7]], [3, 6], 2⟩
private def candidate : Candidate := ⟨List.replicate 8 0⟩

private def sameCell : Plane := ⟨[0, 0, 0], 0⟩
private def increasing : Plane := ⟨[1, 0, 0], 3 / 2⟩
private def decreasing : Plane := ⟨[-1, 0, 0], -(3 / 2)⟩

private def geometry : Geometry :=
  ⟨[[sameCell, increasing], [decreasing, sameCell]], List.range 8, List.replicate 8 [0, 1, 2],
    List.replicate 4 [sameCell, increasing] ++ List.replicate 4 [decreasing, sameCell], 0, 3⟩

private def witness : Witness :=
  let normals : List (List ℚ) := [[1, 1, 1], [-1, 0, 0], [0, -1, 0], [0, 0, -1]]
  ⟨geometry, [[0, 0, 0], [0, 0, 0]], normals ++ normals, [[0, 0, 0], [0, 0, 0]], [-1, -2], 1 / 2⟩
private def packet : Packet := ⟨model, candidate, witness⟩
private def claim : Claim := ⟨model, candidate, 1 / 2⟩

private theorem packet_loaded :
    Fields.decodeBytes (decodePacket 4096 2) (bytes packetSource) limits = some packet := by
  decide +kernel

private theorem request_loaded :
    Fields.decodeBytes (decodeClaim 4096 2) (bytes requestSource) limits = some claim := by
  decide +kernel

private theorem valid_witness : witness.Valid model candidate 2 := by
  decide +kernel

private def checked : OriginalCertificate (bytes packetSource) (bytes requestSource) limits 4096 2 claim :=
  ⟨packet, packet_loaded, request_loaded, rfl, rfl, valid_witness, by decide +kernel⟩

theorem original_three_dimensional_mesh_replayed :
    (replay (bytes packetSource) (bytes requestSource) limits 4096 2).toOption.isSome = true :=
  replay_of_checked_inputs packet_loaded request_loaded rfl rfl valid_witness (by decide +kernel)

theorem two_independent_cell_loads_and_exact_residual :
    model.cellCount = 2 ∧ model.loads = [3, 6] ∧ witness.residualSquared model 2 = 1 / 4 ∧
      model.diffusion⁻¹ * witness.residualSquared model 2 ≤ claim.radius ^ 2 :=
  ⟨rfl, rfl, by decide +kernel, checked.computed_residual_bound.2⟩

private def first : Fin model.cellCount := ⟨0, by decide +kernel⟩
private def second : Fin model.cellCount := ⟨1, by decide +kernel⟩

theorem original_real_mesh_retains_both_tetrahedra_and_weak_claim :
    ∃ good : model.Good 2,
      ((model.mesh good).cell first).vertex 1 0 = (1 : ℝ) ∧
      ((model.mesh good).cell second).vertex 1 0 = (3 : ℝ) ∧
      (model.problem good).Defined ∧ claim.Holds 2 := by
  obtain ⟨good, _, _, vertices, defined, reliable⟩ := checked.realized_mesh_exact
  have originalFirst : model.vertices 2 first 1 0 = 1 := by decide +kernel
  have originalSecond : model.vertices 2 second 1 0 = 3 := by decide +kernel
  have coordinate (cell : Fin model.cellCount) :
      ((model.mesh good).cell cell).vertex 1 0 = (model.vertices 2 cell 1 0 : ℝ) :=
    vertices cell 1 0
  refine ⟨good, ?_, ?_, defined, reliable⟩
  · rw [coordinate first, originalFirst, Rat.cast_one]
  · rw [coordinate second, originalSecond]
    norm_num

private theorem refusesUnreadableRequest {source demand : List UInt8} {dimension : Nat}
    (unreadable : Fields.decodeBytes (decodeClaim 4096 dimension) demand limits = none) :
    replay source demand limits 4096 dimension = .error .request := by
  unfold replay
  split
  · rfl
  · rename_i _ decoded
    rw [unreadable] at decoded
    contradiction

theorem wrong_ambient_dimension_refused :
    replay (bytes packetSource) (bytes requestSource) limits 4096 1 = .error .request :=
  refusesUnreadableRequest (by decide +kernel)

private theorem refusesInvalid {source demand : List UInt8} {data : Packet} {selected : Claim}
    (packetRead : Fields.decodeBytes (decodePacket 4096 2) source limits = some data)
    (claimRead : Fields.decodeBytes (decodeClaim 4096 2) demand limits = some selected)
    (same : data.model = selected.model ∧ data.candidate = selected.candidate)
    (invalid : ¬ data.witness.Valid data.model data.candidate 2) :
    replay source demand limits 4096 2 = .error .numerical := by
  rw [replay_decoded_inputs packetRead claimRead, checkDecoded, dif_pos same, dif_neg invalid]
  rfl

private def flatPacket : String := eval% (packetSource.replace r#"["2/1","0/1","1/1"]"# r#"["2/1","0/1","0/1"]"#)
private def flatClaim : String := eval% (requestSource.replace r#"["2/1","0/1","1/1"]"# r#"["2/1","0/1","0/1"]"#)

theorem degenerate_second_original_cell_refused :
    replay (bytes flatPacket) (bytes flatClaim) limits 4096 2 = .error .numerical := by
  let degenerate := {model with points := model.points.set 7 [2, 0, 0]}
  apply refusesInvalid (data := {packet with model := degenerate}) (selected := {claim with model := degenerate})
  · decide +kernel
  · decide +kernel
  · exact ⟨rfl, rfl⟩
  · decide +kernel

private def swappedPacket : String := eval% (packetSource.replace r#""loads":["3/1","6/1"]"# r#""loads":["6/1","3/1"]"#)
private def swappedClaim : String := eval% (requestSource.replace r#""loads":["3/1","6/1"]"# r#""loads":["6/1","3/1"]"#)

theorem swapped_cell_loads_refused_with_same_flux :
    replay (bytes swappedPacket) (bytes swappedClaim) limits 4096 2 = .error .numerical := by
  let swapped := {model with loads := [6, 3]}
  apply refusesInvalid (data := {packet with model := swapped}) (selected := {claim with model := swapped})
  · decide +kernel
  · decide +kernel
  · exact ⟨rfl, rfl⟩
  · decide +kernel

private def wrappedMate : String :=
  eval% (packetSource.replace r#""mates":[0,1,2,3,4,5,6,7]"# r#""mates":[8,1,2,3,4,5,6,7]"#)

theorem out_of_range_pairing_slot_refused :
    replay (bytes wrappedMate) (bytes requestSource) limits 4096 2 = .error .numerical := by
  let invalidGeometry := {geometry with mates := [8, 1, 2, 3, 4, 5, 6, 7]}
  apply refusesInvalid (data := {packet with witness := {witness with geometry := invalidGeometry}})
    (selected := claim) _ request_loaded ⟨rfl, rfl⟩
  · decide +kernel
  · decide +kernel

#print axioms original_three_dimensional_mesh_replayed
#print axioms two_independent_cell_loads_and_exact_residual
#print axioms original_real_mesh_retains_both_tetrahedra_and_weak_claim
#print axioms wrong_ambient_dimension_refused
#print axioms degenerate_second_original_cell_refused
#print axioms swapped_cell_loads_refused_with_same_flux
#print axioms out_of_range_pairing_slot_refused

end GeoLean.GeneralSimplexReplayFixture
