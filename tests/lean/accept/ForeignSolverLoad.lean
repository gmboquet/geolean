import GeoLean.Foundation.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Mul

/-! Fixed local solver requests with one operator and two exact original loads. -/
namespace GeoLean.ForeignSolverLoadFixture

private noncomputable def operator : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.mul ℝ ℝ

private def baselineLoad : ℚ := 2
private def changedLoad : ℚ := 3
private def radius : ℚ := 1 / 4
private def baselineResponse : ℚ := 2
private def changedResponse : ℚ := 3

private noncomputable def residual (load response : ℚ) : ℝ →L[ℝ] ℝ :=
  operator (load : ℝ) - operator (response : ℝ)

theorem fixed_operator_evaluation (state test : ℝ) :
    operator state test = state * test :=
  ContinuousLinearMap.mul_apply' ℝ ℝ state test

theorem baseline_residual_matches :
    ‖residual baselineLoad baselineResponse‖ = 0 ∧
      ‖residual baselineLoad baselineResponse‖ ≤ (radius : ℝ) := by
  norm_num [residual, baselineLoad, baselineResponse, radius]

theorem changed_load_fresh_residual_matches :
    ‖residual changedLoad changedResponse‖ = 0 ∧
      ‖residual changedLoad changedResponse‖ ≤ (radius : ℝ) := by
  norm_num [residual, changedLoad, changedResponse, radius]

theorem selected_responses_distinct : baselineResponse ≠ changedResponse := by
  decide +kernel

#print axioms fixed_operator_evaluation
#print axioms baseline_residual_matches
#print axioms changed_load_fresh_residual_matches
#print axioms selected_responses_distinct

end GeoLean.ForeignSolverLoadFixture
