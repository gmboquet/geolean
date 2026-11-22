import GeoLean.FEM.SourceWire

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

#print axioms original_three_dimensional_mesh_replayed
#print axioms two_independent_cell_loads_and_exact_residual
#print axioms original_real_mesh_retains_both_tetrahedra_and_weak_claim

end GeoLean.GeneralSimplexReplayFixture
