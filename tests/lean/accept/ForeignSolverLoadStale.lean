import GeoLean.Foundation.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Mul

namespace GeoLean.ForeignSolverLoadStaleFixture

private def positiveSource : String := include_str "ForeignSolverLoad.lean"

private noncomputable def operator : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.mul ℝ ℝ

private def baselineLoad : ℚ := 2
private def changedLoad : ℚ := 3
private def radius : ℚ := 1 / 4
private def baselineResponse : ℚ := 2
private def changedResponse : ℚ := 3

private def originalNumeral (name : String) (value : ℚ) : String :=
  let number := if value.den = 1 then toString value.num else s!"{value.num} / {value.den}"
  s!"private def {name} : ℚ := {number}"

private def originalFieldMatches (start : Nat) (text : String) : Bool :=
  let expected := (text ++ "\n").toUTF8.data.toList
  ((positiveSource.toUTF8.data.toList.drop start).take expected.length) == expected

theorem original_fixture_fields_preserved :
    [(281, "  ContinuousLinearMap.mul ℝ ℝ"), (316, originalNumeral "baselineLoad" baselineLoad),
      (352, originalNumeral "changedLoad" changedLoad), (387, originalNumeral "radius" radius),
      (421, originalNumeral "baselineResponse" baselineResponse),
      (461, originalNumeral "changedResponse" changedResponse)].all
      (fun (start, text) => originalFieldMatches start text) = true := by
  decide +kernel

private def staleResponse : ℚ := baselineResponse

theorem stale_response_differs :
    staleResponse = baselineResponse ∧ staleResponse ≠ changedResponse := by
  decide +kernel

theorem exact_load_separation :
    ‖operator (baselineLoad : ℝ) - operator (changedLoad : ℝ)‖ = 1 := by
  rw [← map_sub, operator, ContinuousLinearMap.opNorm_mul_apply]
  norm_num [baselineLoad, changedLoad, Real.norm_eq_abs]

theorem stale_response_refused :
    ¬ ‖operator (changedLoad : ℝ) - operator (staleResponse : ℝ)‖ ≤ (radius : ℝ) := by
  exact GeoLean.Foundation.Coercivity.foreign_witness_refused_for_separated_load
    (B := operator) (operator (baselineLoad : ℝ)) (operator (changedLoad : ℝ))
    (staleResponse : ℝ) (radius : ℝ) (radius : ℝ)
    (by norm_num [baselineLoad, baselineResponse, staleResponse, radius])
    (by rw [exact_load_separation]; norm_num [radius])

#print axioms original_fixture_fields_preserved
#print axioms stale_response_differs
#print axioms exact_load_separation
#print axioms stale_response_refused

end GeoLean.ForeignSolverLoadStaleFixture
