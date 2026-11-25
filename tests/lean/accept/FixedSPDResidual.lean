import GeoLean.General.SolverReplay
import Mathlib.Tactic.Eval

namespace GeoLean.FixedSPDResidualFixture

open GeoLean.General.LinearSystem GeoLean.General.SolverReplay
open GeoLean.MatrixBounds
  (gershgorinLower gershgorinLower_eq_some_iff rationalOff rationalRowMargin)

open scoped BigOperators

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

local instance : DecidableEq (Except Refusal Result)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

private def operator (values : List ℚ) : CSR :=
  ⟨2, [0, 2, 4], [0, 1, 0, 1], values⟩

private def approximation (matrix : CSR) : Approximation :=
  ⟨matrix, [1, 1], [1/2, 3/8], none⟩

private def sourceMatrix := operator [3, -1, -1, 3]
private def asymmetricMatrix := operator [3, -1, -3/2, 7/2]
private def nonDominantMatrix := operator [1, 2, 2, 1]
private def packet (matrix : CSR) (residualUpper : ℚ) : Packet :=
  ⟨approximation matrix, .dominance 2, residualUpper⟩

theorem original_row_bounds_and_attainment :
    let A := (approximation sourceMatrix).A
    (∀ i, (2 : ℚ) + ∑ j, |rationalOff A i j| ≤ A i i) ∧
      ∃ i, (2 : ℚ) = rationalRowMargin A i := by
  decide +kernel

theorem exact_margin : gershgorinLower (approximation sourceMatrix).A = some 2 :=
  gershgorinLower_eq_some_iff.mpr original_row_bounds_and_attainment

theorem residual_squared :
    (∑ i, residual (approximation sourceMatrix) i ^ 2) = 5/32 := by
  decide +kernel

theorem asymmetric_margin_and_residual :
    gershgorinLower (approximation asymmetricMatrix).A = some 2 ∧
      (∑ i, residual (approximation asymmetricMatrix) i ^ 2) = 53/256 := by
  decide +kernel

theorem asymmetric_symmetry_premise_fails : ¬ Valid (packet asymmetricMatrix (1/2)) 0 (1/4) := by
  intro accepted
  have symmetric := accepted.2.2.2.2.2.1
  have unequal : (approximation asymmetricMatrix).A (0 : Fin 2) (1 : Fin 2) ≠
      (approximation asymmetricMatrix).A (1 : Fin 2) (0 : Fin 2) := by decide +kernel
  exact unequal (symmetric (0 : Fin 2) (1 : Fin 2))

theorem non_dominant_symmetry_and_residual :
    (∀ i j, (approximation nonDominantMatrix).A i j = (approximation nonDominantMatrix).A j i) ∧
      (∑ i, residual (approximation nonDominantMatrix) i ^ 2) = 13/64 := by
  decide +kernel

theorem non_dominant_row_premise_fails : ¬ Valid (packet nonDominantMatrix (1/2)) 0 (1/4) := by
  intro accepted
  have dominance := accepted.2.2.2.2.2.2.1
  have insufficient : ¬ (2 : ℚ) +
      (∑ j, |offQ (approximation nonDominantMatrix).A (0 : Fin 2) j|) ≤
      (approximation nonDominantMatrix).A (0 : Fin 2) (0 : Fin 2) := by decide +kernel
  exact insufficient (dominance (0 : Fin 2))

theorem understated_residual_premise_fails : ¬ Valid (packet sourceMatrix (3/8)) 0 (1/4) := by
  intro accepted
  have upper := accepted.2.2.2.1
  change (∑ i, residual (approximation sourceMatrix) i ^ 2) ≤ (3/8 : ℚ)^2 at upper
  rw [residual_squared] at upper
  have understated : ¬ (5/32 : ℚ) ≤ (3/8 : ℚ)^2 := by decide +kernel
  exact understated upper

private def originalPacket : String := include_str "../../fixtures/solver_replay/fixed-spd-packet.json"
private def originalRequest : String := include_str "../../fixtures/solver_replay/fixed-spd-request.json"
private def bytes (text : String) := text.toUTF8.data.toList
private def limits : GeoLean.Wire.Limits := {bytes := 8192}
private def check (source request : String) := replay (bytes source) (bytes request) limits 4096

private def selected : Result :=
  ⟨.rational (packet sourceMatrix (1/2)), ⟨approximation sourceMatrix, 1/4⟩⟩

theorem exact_original_replay : check originalPacket originalRequest = .ok selected := by
  decide +kernel

theorem original_source_consequences :
    Consequences (bytes originalPacket) (bytes originalRequest) limits 4096 selected :=
  replay_sound exact_original_replay

private theorem original_request_decodes :
    Wire.Fields.decodeBytes (General.SolverSource.decodeClaim 4096) (bytes originalRequest) limits =
      some selected.requested := by
  decide +kernel

theorem original_request_operator_bytes :
    ∃ value fields operator,
      Wire.Grammar.ByteDocument (bytes originalRequest) value ∧
      Wire.Grammar.Admissible limits (bytes originalRequest) value ∧
      Wire.Fields.object? ["format", "operator", "rhs", "candidate", "qoi", "coordinate_radius"] value =
        some fields ∧
      Wire.Fields.field? fields "operator" = some operator ∧
      General.SolverSource.decodeCSR 4096 operator = some sourceMatrix :=
  General.SolverSource.decodeClaim_operator_bytes original_request_decodes

theorem original_coordinate_radius : selected.radius = 1/4 := by decide +kernel

theorem original_solution_bound : (Claim.mk (approximation sourceMatrix) (1/4)).denotation := by
  exact original_source_consequences.solution

private def matrixValues := r#""values":["3/1","-1/1","-1/1","3/1"]"#
private def asymmetricValues := r#""values":["3/1","-1/1","-3/2","7/2"]"#
private def nonDominantValues := r#""values":["1/1","2/1","2/1","1/1"]"#
private def foreignValues := r#""values":["13/4","-1/1","-1/1","3/1"]"#

private def asymmetricPacket := eval% (originalPacket.replace matrixValues asymmetricValues)
private def asymmetricRequest := eval% (originalRequest.replace matrixValues asymmetricValues)
private def nonDominantPacket := eval% (originalPacket.replace matrixValues nonDominantValues)
private def nonDominantRequest := eval% (originalRequest.replace matrixValues nonDominantValues)
private def foreignPacket := eval% (originalPacket.replace matrixValues foreignValues)
private def foreignRequest := eval% (originalRequest.replace matrixValues foreignValues)
private def understatedPacket : String :=
  include_str "../../fixtures/solver_replay/fixed-spd-understated-residual-packet.json"

theorem asymmetric_original_refused :
    check asymmetricPacket asymmetricRequest = .error .numerical := by decide +kernel

theorem non_dominant_original_refused :
    check nonDominantPacket nonDominantRequest = .error .numerical := by decide +kernel

theorem different_operator_has_its_own_margin :
    ((check foreignPacket foreignRequest).toOption.bind
      (fun result => gershgorinLower result.witness.linear.approximation.A)) = some 2 := by
  decide +kernel

theorem foreign_operator_refused :
    check foreignPacket originalRequest = .error .differentProblem := by decide +kernel

theorem understated_original_residual_refused :
    check understatedPacket originalRequest = .error .numerical := by decide +kernel

#print axioms original_row_bounds_and_attainment
#print axioms exact_margin
#print axioms residual_squared
#print axioms asymmetric_margin_and_residual
#print axioms asymmetric_symmetry_premise_fails
#print axioms non_dominant_symmetry_and_residual
#print axioms non_dominant_row_premise_fails
#print axioms understated_residual_premise_fails
#print axioms exact_original_replay
#print axioms original_source_consequences
#print axioms original_request_operator_bytes
#print axioms original_coordinate_radius
#print axioms original_solution_bound
#print axioms asymmetric_original_refused
#print axioms non_dominant_original_refused
#print axioms different_operator_has_its_own_margin
#print axioms foreign_operator_refused
#print axioms understated_original_residual_refused

end GeoLean.FixedSPDResidualFixture
