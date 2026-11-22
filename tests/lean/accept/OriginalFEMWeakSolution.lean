import GeoLean.FEM.SourceWire
import Mathlib.Tactic.Eval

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

private def foreignLoad : String := eval% (originalRequest.replace r#""loads":["3/1"]"# r#""loads":["4/1"]"#)
private def foreignCandidate : String :=
  eval% (originalRequest.replace r#""nodal_values":["0/1","0/1","0/1"]"# r#""nodal_values":["0/1","0/1","1/1"]"#)
private def narrowRadius : String := eval% (originalRequest.replace r#""energy_radius":"1/2""# r#""energy_radius":"1/4""#)
private def falseDivergence : String := eval% (originalPacket.replace r#""flux_drifts":["-3/2"]"# r#""flux_drifts":["-1/1"]"#)

theorem substituted_original_load_refused :
    replay (bytes originalPacket) (bytes foreignLoad) limits 4096 1 = .error .differentProblem := by
  have decoded : Fields.decodeBytes (decodeClaim 4096 1) (bytes foreignLoad) limits =
      some {selectedClaim with model := {model with loads := [4]}} := by decide +kernel
  rw [replay_decoded_inputs packet_loaded decoded]
  rfl

theorem substituted_original_candidate_refused :
    replay (bytes originalPacket) (bytes foreignCandidate) limits 4096 1 = .error .differentProblem := by
  have decoded : Fields.decodeBytes (decodeClaim 4096 1) (bytes foreignCandidate) limits =
      some {selectedClaim with candidate := ⟨[0, 0, 1]⟩} := by decide +kernel
  rw [replay_decoded_inputs packet_loaded decoded]
  rfl

theorem narrower_original_radius_refused :
    replay (bytes originalPacket) (bytes narrowRadius) limits 4096 1 = .error .radius := by
  have decoded : Fields.decodeBytes (decodeClaim 4096 1) (bytes narrowRadius) limits =
      some {selectedClaim with radius := 1 / 4} := by decide +kernel
  have exactProblem : selectedPacket.model = selectedClaim.model ∧ selectedPacket.candidate =
      selectedClaim.candidate := ⟨rfl, rfl⟩
  have valid : selectedPacket.witness.Valid selectedPacket.model selectedPacket.candidate 1 := valid_witness
  have tooNarrow : ¬ selectedPacket.witness.radius ≤ (1 / 4 : ℚ) := by decide +kernel
  rw [replay_decoded_inputs packet_loaded decoded, checkDecoded, dif_pos exactProblem, dif_pos valid,
    dif_neg tooNarrow]
  rfl

theorem false_flux_divergence_refused :
    replay (bytes falseDivergence) (bytes originalRequest) limits 4096 1 = .error .numerical := by
  let invalid : Witness := {witness with fluxDrifts := [-1]}
  have decoded : Fields.decodeBytes (decodePacket 4096 1) (bytes falseDivergence) limits =
      some {selectedPacket with witness := invalid} := by decide +kernel
  have exactProblem : selectedPacket.model = selectedClaim.model ∧ selectedPacket.candidate =
      selectedClaim.candidate := ⟨rfl, rfl⟩
  have unbalanced : ¬ invalid.Valid selectedPacket.model selectedPacket.candidate 1 := by decide +kernel
  rw [replay_decoded_inputs decoded request_loaded, checkDecoded, dif_pos exactProblem, dif_neg unbalanced]
  rfl

#print axioms exact_original_packet_and_claim_replayed
#print axioms computed_original_residual_and_requested_radius
#print axioms independently_declared_load_has_unique_weak_solution
#print axioms substituted_original_load_refused
#print axioms substituted_original_candidate_refused
#print axioms narrower_original_radius_refused
#print axioms false_flux_divergence_refused

end GeoLean.OriginalFEMWeakSolutionFixture
