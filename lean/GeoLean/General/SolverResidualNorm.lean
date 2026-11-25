import GeoLean.General.SolverReplay
import Mathlib.Data.Real.Sqrt

/-! A raw directed IEEE endpoint bounds the Euclidean residual of its
original rational solve. -/
namespace GeoLean.General.SolverResidualNorm

open GeoLean.Wire GeoLean.General.LinearSystem GeoLean.General.SolverSource GeoLean.General.SolverReplay
open scoped BigOperators

theorem ieee_residual_norm_upper {packet request limits bits result data}
    (accepted : replay packet request limits bits = .ok result) (profile : result.witness = .ieee data) :
    ∃ upper,
      IEEE.decode data.residualEnclosure.format data.residualEnclosure.upper = some upper ∧
      Real.sqrt (∑ i, (residual data.linear.approximation i : ℝ) ^ 2) ≤ (upper.rational : ℝ) := by
  have verified := replay_sound accepted
  have arithmetic : ValidArithmetic data := by
    simpa only [profile, Witness.arithmetic] using verified.arithmetic
  have numeric : Valid data.linear result.eta result.requested.radius := by
    simpa only [profile, Witness.linear] using verified.witnesses
  let checked := arithmetic.checkedEnclosure
  have bound := arithmetic.residual_squared_le_outward_upper numeric
  have square : (∑ i, (residual data.linear.approximation i : ℝ) ^ 2) ≤
      (checked.upper.rational : ℝ) ^ 2 := by exact_mod_cast bound
  have sign : 0 ≤ (checked.upper.rational : ℝ) := by
    exact_mod_cast arithmetic.1.trans checked.containment.2
  refine ⟨checked.upper, checked.upperDecoded, ?_⟩
  calc
    _ ≤ Real.sqrt ((checked.upper.rational : ℝ) ^ 2) := Real.sqrt_le_sqrt square
    _ = (checked.upper.rational : ℝ) := Real.sqrt_sq sign

#print axioms ieee_residual_norm_upper

end GeoLean.General.SolverResidualNorm
