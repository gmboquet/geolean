import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Rational gain for a local defect enclosure

A nonnegative growth rate gives an exponential bound on a flow or
perturbation. When its product with a time step is below one, the reciprocal
of one minus that product is a computable upper bound for the gain over
the whole slab. Given independent bounds on each local defect and on the
initial error, the scalar recurrence propagates them over an arbitrary grid.
The differential stability premise and local defects are supplied by the
selected method and physical regime.
-/

namespace GeoLean.Numerics.RationalDefectGrowth

theorem exp_le_reciprocal (x : ℝ) (h : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  have lower : 1 - x ≤ Real.exp (-x) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
  apply (le_div_iff₀ (sub_pos.mpr h)).2
  calc
    Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left lower (Real.exp_pos x).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem exp_rate_bound_on_slab (rate step elapsed : ℝ)
    (nonnegativeRate : 0 ≤ rate) (elapsedLeStep : elapsed ≤ step)
    (regular : rate * step < 1) :
    Real.exp (rate * elapsed) ≤ 1 / (1 - rate * step) :=
  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left elapsedLeStep nonnegativeRate)).trans
    (exp_le_reciprocal (rate * step) regular)

def defectRadius (initial : ℝ) (gain defect : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 => gain n * (defectRadius initial gain defect n + defect n)

theorem defectRadius_bounds (initial : ℝ) (gain defect actual realizedDefect : ℕ → ℝ)
    (initialBound : actual 0 ≤ initial)
    (nonnegativeGain : ∀ n, 0 ≤ gain n)
    (localBound : ∀ n, realizedDefect n ≤ defect n)
    (stepBound : ∀ n, actual (n + 1) ≤ gain n * (actual n + realizedDefect n)) :
    ∀ n, actual n ≤ defectRadius initial gain defect n := by
  intro n
  induction n with
  | zero => exact initialBound
  | succ n earlier =>
      exact (stepBound n).trans
        (mul_le_mul_of_nonneg_left (add_le_add earlier (localBound n)) (nonnegativeGain n))

#print axioms exp_le_reciprocal
#print axioms exp_rate_bound_on_slab
#print axioms defectRadius_bounds

end GeoLean.Numerics.RationalDefectGrowth
