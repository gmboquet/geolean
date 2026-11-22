import GeoLean.FEM.SourceWire

namespace GeoLean.OriginalFEMWeakSolutionFixture
open GeoLean.FEM.Source GeoLean.FEM.Source.Wire
open GeoLean.Wire

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private def originalPacket : String := r#"{
  "format":"scicert-fem-energy-certificate/0.1",
  "model":{"dimension":2,"coordinate_system":"normalized-cartesian/v1","points":[["0/1","0/1"],["1/1","0/1"],["0/1","1/1"]],"cells":[[0,1,2]],"loads":["3/1"],"diffusion":"2/1"},
  "candidate":{"nodal_values":["0/1","0/1","0/1"]},
  "witness":{
    "geometry":{"separations":[[{"normal":["0/1","0/1"],"level":"0/1"}]],"mates":[0,1,2],"permutations":[[0,1],[0,1],[0,1]],
      "boundary_separations":[[{"normal":["0/1","0/1"],"level":"0/1"}],[{"normal":["0/1","0/1"],"level":"0/1"}],[{"normal":["0/1","0/1"],"level":"0/1"}]],"slab":{"lower":"0/1","upper":"1/1"}},
    "gradients":[["0/1","0/1"]],"conormals":[["1/1","1/1"],["-1/1","0/1"],["0/1","-1/1"]],
    "flux_constants":[["0/1","0/1"]],"flux_drifts":["-3/2"],"energy_radius":"1/2"
  }
}"#

private def originalRequest : String := r#"{
  "format":"scicert-fem-energy-claim/0.1",
  "model":{"dimension":2,"coordinate_system":"normalized-cartesian/v1","points":[["0/1","0/1"],["1/1","0/1"],["0/1","1/1"]],"cells":[[0,1,2]],"loads":["3/1"],"diffusion":"2/1"},
  "candidate":{"nodal_values":["0/1","0/1","0/1"]},
  "energy_radius":"1/2"
}"#

private def bytes (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}

private def model : Model := ⟨[[0, 0], [1, 0], [0, 1]], [[0, 1, 2]], [3], 2⟩
private def candidate : Candidate := ⟨[0, 0, 0]⟩
private def plane : Plane := ⟨[0, 0], 0⟩
private def geometry : Geometry :=
  ⟨[[plane]], [0, 1, 2], [[0, 1], [0, 1], [0, 1]], [[plane], [plane], [plane]], 0, 1⟩
private def witness : Witness := ⟨geometry, [[0, 0]], [[1, 1], [-1, 0], [0, -1]], [[0, 0]], [-3 / 2], 1 / 2⟩
private def selectedPacket : Packet := ⟨model, candidate, witness⟩
private def selectedClaim : Claim := ⟨model, candidate, 1 / 2⟩

private theorem packet_loaded :
    Fields.decodeBytes (decodePacket 4096 1) (bytes originalPacket) limits = some selectedPacket := by
  decide +kernel

private theorem request_loaded :
    Fields.decodeBytes (decodeClaim 4096 1) (bytes originalRequest) limits = some selectedClaim := by
  decide +kernel

private theorem valid_witness : witness.Valid model candidate 1 := by
  decide +kernel

theorem exact_original_packet_and_claim_replayed :
    (replay (bytes originalPacket) (bytes originalRequest) limits 4096 1).toOption.isSome = true :=
  replay_of_checked_inputs packet_loaded request_loaded rfl rfl valid_witness (by decide +kernel)

private def checked :
    OriginalCertificate (bytes originalPacket) (bytes originalRequest) limits 4096 1 selectedClaim :=
  ⟨selectedPacket, packet_loaded, request_loaded, rfl, rfl, valid_witness, by decide +kernel⟩

theorem computed_original_residual_and_requested_radius :
    witness.residualSquared model 1 = 3 / 8 ∧
      model.diffusion⁻¹ * witness.residualSquared model 1 ≤ selectedClaim.radius ^ 2 :=
  ⟨by decide +kernel, checked.computed_residual_bound.2⟩

theorem independently_declared_load_has_unique_weak_solution :
    Meaning (bytes originalPacket) (bytes originalRequest) limits 4096 1 selectedClaim ∧
      selectedClaim.Holds 1 ∧ ∃ good : model.Good 1, (model.problem good).Defined :=
  checked.oracle_free_weak_solution

#print axioms exact_original_packet_and_claim_replayed
#print axioms computed_original_residual_and_requested_radius
#print axioms independently_declared_load_has_unique_weak_solution

end GeoLean.OriginalFEMWeakSolutionFixture
