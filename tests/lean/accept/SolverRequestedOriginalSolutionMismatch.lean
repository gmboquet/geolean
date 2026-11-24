import GeoLean.General.SolverReplay

namespace GeoLean.SolverRequestedOriginalSolutionMismatchFixture

open GeoLean.General.LinearSystem GeoLean.General.SolverReplay
open GeoLean.General.SolverSource (decodeClaim)
open GeoLean.Wire.Fields (decodeBytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

local instance : DecidableEq (Except Refusal Result)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

private def originalPacket : List UInt8 :=
  (include_str "../../fixtures/solver_replay/dominance-packet.json").toUTF8.data.toList

private def originalRequest : List UInt8 :=
  (include_str "../../fixtures/solver_replay/dominance-request.json").toUTF8.data.toList

private def firstRhsOffset : Nat := 256

private def changedRequest : List UInt8 :=
  originalRequest.take firstRhsOffset ++ [48] ++ originalRequest.drop (firstRhsOffset + 1)

private def limits : GeoLean.Wire.Limits := {bytes := 8192}
private def originalClaim : Claim :=
  ⟨⟨⟨2, [0, 2, 4], [0, 1, 0, 1], [4, 1, 1, 3]⟩, [1, 1], [0, 0], some ⟨2, [4, -3]⟩⟩, 1⟩

theorem original_rhs_byte_selected :
    originalRequest =
      originalRequest.take firstRhsOffset ++ [49] ++ originalRequest.drop (firstRhsOffset + 1) := by
  decide +kernel

theorem only_requested_rhs_changed :
    decodeBytes (decodeClaim 4096) originalRequest limits = some originalClaim ∧
    decodeBytes (decodeClaim 4096) changedRequest limits =
      some { originalClaim with approximation := { originalClaim.approximation with rhs := [0, 1] } } := by
  decide +kernel

theorem changed_rhs_refused :
    replay originalPacket changedRequest limits 4096 = .error .differentProblem := by
  decide +kernel

#print axioms original_rhs_byte_selected
#print axioms only_requested_rhs_changed
#print axioms changed_rhs_refused

end GeoLean.SolverRequestedOriginalSolutionMismatchFixture
