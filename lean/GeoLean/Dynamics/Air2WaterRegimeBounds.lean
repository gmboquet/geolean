import GeoLean.Dynamics.Air2WaterReduction
import Mathlib.Tactic

/-!
# Source-bounded Air2Water regime estimates

Piccolroaz, Toffolon, and Majone (2013), DOI
`10.5194/hess-17-3323-2013`, physical page 4, Eq. (7), and physical page 7,
the turnover estimate `exp(-4/0.5) = O(10^-4)`.

On the direct-stratification branch `Tr ≤ Tw`, the normalized depth is positive
and at most one, with a strict upper bound when `Tr < Tw`. This formalizes the
maximum-depth statement without asserting any bound on the inverse branch.

At the source's illustrative turnover values `Tr = 4` and `p8 = 1/2`, the
inverse-minus-direct residual is exactly `exp(-8)` and lies strictly between
`1/10000` and `1/1000`. This is a rigorous bracket for the printed order-of-
magnitude estimate, not exact continuity and not a bound for every calibrated
parameter set. The numerical values are mathematical premises of this
illustrative calculation; no observational or calibration replay is claimed.
-/

namespace GeoLean.Dynamics.Air2WaterRegimeBounds

open GeoLean.Dynamics.Air2WaterReduction

set_option linter.unusedVariables false

/-- The direct Eq. (7) branch never exceeds the maximum normalized depth. -/
theorem direct_delta_le_one
    (p : ReducedParameters) (Tw Tr : ℝ)
    (p6Positive : 0 < p.p6) (directBranch : Tr ≤ Tw) :
    directDelta Tw Tr p.p6 ≤ 1 := by
  unfold directDelta
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr directBranch) p6Positive.le

/-- Above turnover, the direct Eq. (7) branch is strictly below one. -/
theorem direct_delta_lt_one
    (p : ReducedParameters) (Tw Tr : ℝ)
    (p6Positive : 0 < p.p6) (aboveTurnover : Tr < Tw) :
    directDelta Tw Tr p.p6 < 1 := by
  unfold directDelta
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (sub_neg.mpr aboveTurnover) p6Positive

/-- The direct normalized depth belongs to `(0,1]` on its source branch. -/
theorem direct_delta_mem_Ioc
    (p : ReducedParameters) (Tw Tr : ℝ)
    (p6Positive : 0 < p.p6) (directBranch : Tr ≤ Tw) :
    directDelta Tw Tr p.p6 ∈ Set.Ioc 0 1 := by
  exact ⟨direct_delta_positive p Tw Tr p6Positive directBranch,
    direct_delta_le_one p Tw Tr p6Positive directBranch⟩

private lemma exp_one_bounds : (5 / 2 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  have h' := abs_le.mp h
  constructor <;> linarith

private lemma exp_eight_gt_thousand : (1000 : ℝ) < Real.exp 8 := by
  calc
    (1000 : ℝ) < (5 / 2 : ℝ) ^ 8 := by norm_num
    _ ≤ Real.exp 1 ^ 8 := by gcongr; exact exp_one_bounds.1
    _ = Real.exp 8 := by
      rw [← Real.exp_nat_mul]
      norm_num

private lemma exp_eight_lt_ten_thousand : Real.exp 8 < (10000 : ℝ) := by
  calc
    Real.exp 8 = Real.exp 1 ^ 8 := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ (3 : ℝ) ^ 8 := by
      apply pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_bounds.2
    _ < 10000 := by norm_num

/-- A rigorous two-sided rational bracket for `exp(-8)`. -/
theorem exp_neg_eight_bounds :
    (1 / 10000 : ℝ) < Real.exp (-8) ∧ Real.exp (-8) < 1 / 1000 := by
  constructor
  · rw [Real.exp_neg]
    have h := (inv_lt_inv₀ (show (0 : ℝ) < 10000 by norm_num)
      (Real.exp_pos 8)).2 exp_eight_lt_ten_thousand
    simpa only [one_div] using h
  · rw [Real.exp_neg]
    have h := (inv_lt_inv₀ (Real.exp_pos 8)
      (show (0 : ℝ) < 1000 by norm_num)).2 exp_eight_gt_thousand
    simpa only [one_div] using h

/-- The printed `exp(-4/0.5)` turnover estimate is bracketed between `10^-4`
and `10^-3`. The inverse-minus-direct residual remains strictly positive. -/
theorem source_turnover_residual_bounds
    (p : ReducedParameters) (p6Positive : 0 < p.p6) (p7Positive : 0 < p.p7)
    (p8Value : p.p8 = 1 / 2) :
    (1 / 10000 : ℝ) <
        inverseDelta 4 4 p.p7 p.p8 - directDelta 4 4 p.p6 ∧
      inverseDelta 4 4 p.p7 p.p8 - directDelta 4 4 p.p6 < 1 / 1000 := by
  have p8Positive : 0 < p.p8 := by rw [p8Value]; norm_num
  rw [turnover_transition_residual p 4 p6Positive p7Positive p8Positive, p8Value]
  convert exp_neg_eight_bounds using 1 <;> norm_num

#print axioms direct_delta_le_one
#print axioms direct_delta_lt_one
#print axioms direct_delta_mem_Ioc
#print axioms exp_neg_eight_bounds
#print axioms source_turnover_residual_bounds

end GeoLean.Dynamics.Air2WaterRegimeBounds
