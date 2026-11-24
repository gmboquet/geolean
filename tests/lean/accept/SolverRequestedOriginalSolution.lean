import GeoLean.General.SolverCertificates
import GeoLean.General.SolverReplay

namespace GeoLean.SolverRequestedOriginalSolutionFixture

open GeoLean.General GeoLean.General.LinearSystem GeoLean.General.SolverReplay
open GeoLean.MatrixBounds (applyMatrix off squareNorm)
open scoped BigOperators

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

local instance : DecidableEq (Except Refusal Result)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

private def packetBytes : List UInt8 :=
  (include_str "../../fixtures/solver_replay/dominance-packet.json").toUTF8.data.toList

private def requestBytes : List UInt8 :=
  (include_str "../../fixtures/solver_replay/dominance-request.json").toUTF8.data.toList

private def limits : GeoLean.Wire.Limits := {bytes := 8192}
private def approximation : Approximation :=
  ⟨⟨2, [0, 2, 4], [0, 1, 0, 1], [4, 1, 1, 3]⟩, [1, 1], [0, 0], some ⟨2, [4, -3]⟩⟩
private def originalClaim : Claim := ⟨approximation, 1⟩
private def originalPacket : Packet := ⟨approximation, .dominance 2, 2⟩
private def witnessed : Result := ⟨.rational originalPacket, originalClaim⟩

theorem original_pair_replayed :
    replay packetBytes requestBytes limits 4096 = .ok witnessed := by
  decide +kernel

private noncomputable def selectedOperator (i j : Index approximation) : ℝ := approximation.A i j
private noncomputable def selectedRhs (i : Index approximation) : ℝ := approximation.b i
private noncomputable def selectedCandidate (i : Index approximation) : ℝ := approximation.v i

private theorem source_bounds : Valid originalPacket (computedEta originalPacket) originalClaim.radius :=
  (replay_sound original_pair_replayed).witnesses

private theorem source_dominance :
    (0 : ℚ) < 2 ∧ (∀ i j, approximation.A i j = approximation.A j i) ∧
    (∀ i, (2 : ℚ) + ∑ j, |offQ approximation.A i j| ≤ approximation.A i i) ∧
    originalPacket.residualUpper / 2 ≤ originalClaim.radius :=
  source_bounds.2.2.2.2

private noncomputable def selectedCertificate : SolverCertificate (Index approximation) where
  operator := selectedOperator
  rhs := selectedRhs
  candidate := selectedCandidate
  stabilityLower := ((2 : ℚ) : ℝ)
  residualUpper := originalPacket.residualUpper
  stabilityLower_positive := by exact_mod_cast source_dominance.1
  residualUpper_nonnegative := by exact_mod_cast source_bounds.2.2.1
  symmetric := by
    intro i j
    unfold selectedOperator
    exact_mod_cast source_dominance.2.1 i j
  dominant := by
    intro i
    have cast :
        ((2 : ℚ) : ℝ) + ∑ j, |((offQ approximation.A i j : ℚ) : ℝ)| ≤ (approximation.A i i : ℝ) := by
      exact_mod_cast source_dominance.2.2.1 i
    simpa only [cast_offQ, selectedOperator] using cast
  residualUpper_witness := by
    have cast : (((∑ i, LinearSystem.residual approximation i ^ 2) : ℚ) : ℝ) ≤
        (originalPacket.residualUpper : ℝ) ^ 2 := by
      exact_mod_cast source_bounds.2.2.2.1
    simpa [squareNorm, LinearSystem.residual, selectedOperator, selectedRhs, selectedCandidate] using cast
  channels := fun _ => .unresolved

theorem requested_original_solution_enclosed :
    ∃! solution, applyMatrix selectedOperator solution = selectedRhs ∧
      ∀ i, |solution i - selectedCandidate i| ≤ (originalClaim.radius : ℝ) := by
  refine selectedCertificate.encloses_requested_original_solution _ _ _ _ rfl rfl rfl ?_
  change ((2 : ℚ) : ℝ) / ((2 : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ)
  norm_num

private def expectedSolution (i : Index approximation) : ℚ := if i.val = 0 then 2/11 else 3/11
private noncomputable def expectedRealSolution (i : Index approximation) : ℝ := expectedSolution i

private theorem expected_rational_solution (i : Index approximation) :
    applyQ approximation.A expectedSolution i = approximation.b i := by
  have exactSolution : ∀ i : Index approximation,
      applyQ approximation.A expectedSolution i = approximation.b i := by
    decide +kernel
  exact exactSolution i

theorem independently_derived_solution_enclosed :
    applyMatrix selectedOperator expectedRealSolution = selectedRhs ∧
      ∀ i, |expectedRealSolution i - selectedCandidate i| ≤ (originalClaim.radius : ℝ) := by
  have expectedSolves : applyMatrix selectedOperator expectedRealSolution = selectedRhs := by
    funext i
    have cast := congrArg (fun x : ℚ => (x : ℝ)) (expected_rational_solution i)
    simpa only [cast_applyQ, selectedOperator, selectedRhs, expectedRealSolution] using cast
  refine ⟨expectedSolves, ?_⟩
  obtain ⟨enclosed, enclosure, _⟩ := requested_original_solution_enclosed
  obtain ⟨_, _, unique⟩ := unique_original_solution selectedCertificate
  have same : expectedRealSolution = enclosed :=
    (unique _ expectedSolves).trans (unique _ enclosure.1).symm
  rw [same]
  exact enclosure.2

#print axioms original_pair_replayed
#print axioms requested_original_solution_enclosed
#print axioms independently_derived_solution_enclosed

end GeoLean.SolverRequestedOriginalSolutionFixture
