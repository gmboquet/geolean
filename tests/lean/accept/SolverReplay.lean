import GeoLean.General.SolverReplay
import Mathlib.Tactic.Eval

namespace GeoLean.SolverReplayFixture

open GeoLean.General.LinearSystem GeoLean.General.SolverReplay

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

local instance : DecidableEq (Except Refusal Result)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

private def inversePacket : String := include_str "../../fixtures/solver_replay/approximate-inverse-packet.json"
private def inverseRequest : String := include_str "../../fixtures/solver_replay/approximate-inverse-request.json"
private def dominantPacket : String := include_str "../../fixtures/solver_replay/dominance-packet.json"
private def dominantRequest : String := include_str "../../fixtures/solver_replay/dominance-request.json"

private def bytes (text : String) := text.toUTF8.data.toList
private def limits : GeoLean.Wire.Limits := {bytes := 8192}
private def check (packet request : String) := replay (bytes packet) (bytes request) limits 4096

private def intended : Claim :=
  ⟨⟨⟨2, [0, 2, 4], [0, 1, 0, 1], [1, 2, 3, 4]⟩, [1, 1], [0, 0], some ⟨2, [4, -3]⟩⟩, 1⟩

private def inverseWitness : CSR := ⟨2, [0, 2, 4], [0, 1, 0, 1], [-9/5, 9/10, 27/20, -9/20]⟩

private def selected : Result :=
  ⟨.rational ⟨intended.approximation, .approximate inverseWitness (1/10), 2⟩, intended⟩

theorem retained_nonsymmetric : check inversePacket inverseRequest = .ok selected := by decide +kernel

theorem retained_identity_and_bounds : selected.eta = 9/10 ∧ selected.radius = 1 :=
  by decide +kernel

theorem retained_original_solution_and_qoi : intended.denotation :=
  (replay_sound retained_nonsymmetric).solution

theorem retained_dominance : ((check dominantPacket dominantRequest).toOption.map Result.radius) = some 1 :=
  by decide +kernel

private def widened := eval% (inverseRequest.replace r#""coordinate_radius":"1/1""# r#""coordinate_radius":"2/1""#)
theorem wider_request_keeps_derived_radius : ((check inversePacket widened).toOption.map Result.radius) = some 1 :=
  by decide +kernel

theorem different_operator_refused : check inversePacket dominantRequest = .error .differentProblem := by decide +kernel

private def differentRhs := eval% (inverseRequest.replace r#""rhs":["1/1","1/1"]"# r#""rhs":["0/1","1/1"]"#)
private def differentCandidate := eval% (inverseRequest.replace r#""candidate":["0/1","0/1"]"# r#""candidate":["1/1","0/1"]"#)
private def differentQoi := eval% (inverseRequest.replace r#""weights":["4/1","-3/1"]"# r#""weights":["4/1","3/1"]"#)

theorem different_rhs_refused : check inversePacket differentRhs = .error .differentProblem := by decide +kernel
theorem different_candidate_refused : check inversePacket differentCandidate = .error .differentProblem := by decide +kernel
theorem different_qoi_refused : check inversePacket differentQoi = .error .differentProblem := by decide +kernel

private def singularPacket := eval% ((inversePacket.replace "\n      \"4/1\"\n" "\n      \"6/1\"\n").replace
  "\"rhs\": [\n    \"1/1\",\n    \"1/1\"\n  ]" r#""rhs": ["0/1","0/1"]"#)
private def singularRequest := eval% ((inverseRequest.replace r#""values":["1/1","2/1","3/1","4/1"]"#
  r#""values":["1/1","2/1","3/1","6/1"]"#).replace r#""rhs":["1/1","1/1"]"# r#""rhs":["0/1","0/1"]"#)
private def smallResidual := eval% (inversePacket.replace r#""upper": "2/1""# r#""upper": "1/1""#)
private def narrowRequest := eval% (inverseRequest.replace r#""coordinate_radius":"1/1""# r#""coordinate_radius":"9/10""#)

theorem singular_residual_is_zero :
    ((GeoLean.Wire.Fields.decodeBytes (decodeWitness 4096) (bytes singularPacket) limits).map
      (fun witness => List.ofFn (residual witness.linear.approximation))) = some [0, 0] := by decide +kernel
theorem singular_same_problem_refused : check singularPacket singularRequest = .error .numerical := by decide +kernel
theorem understated_original_residual_refused : check smallResidual inverseRequest = .error .numerical := by decide +kernel
theorem understated_coordinate_radius_refused : check inversePacket narrowRequest = .error .numerical := by decide +kernel

private def ieeePacket := eval% (dominantPacket.replace r#""outward_rounding":"not-required""#
  r#""outward_rounding":"finite-ieee-enclosure/v1","residual_upper_enclosure":{"format":"binary64","lower":"0x4000000000000000","upper":"0x4000000000000000"}"#)
private def invalidIeee := eval% (ieeePacket.replace r#""upper":"0x4000000000000000""# r#""upper":"0x4000000000000001""#)

theorem exact_ieee_replayed : ((check ieeePacket dominantRequest).toOption.map Result.radius) = some 1 := by decide +kernel
theorem changed_ieee_direction_refused : check invalidIeee dominantRequest = .error .arithmetic := by decide +kernel

#print axioms retained_nonsymmetric
#print axioms retained_identity_and_bounds
#print axioms retained_original_solution_and_qoi
#print axioms retained_dominance
#print axioms wider_request_keeps_derived_radius
#print axioms different_operator_refused
#print axioms different_rhs_refused
#print axioms different_candidate_refused
#print axioms different_qoi_refused
#print axioms singular_residual_is_zero
#print axioms singular_same_problem_refused
#print axioms understated_original_residual_refused
#print axioms understated_coordinate_radius_refused
#print axioms exact_ieee_replayed
#print axioms changed_ieee_direction_refused

end GeoLean.SolverReplayFixture
