import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exponential tilting of a finite measure with a positive lower bound
on its base weights. Zero scale recovers the normalized base measure. -/

namespace GeoLean.Statistics.ExponentialTilt

open scoped BigOperators

variable {Bin : Type*}

noncomputable def weight (floor scale : ℝ) (base score : Bin → ℝ) (bin : Bin) : ℝ :=
  max (base bin) floor * Real.exp (scale * score bin)

theorem weight_eq_exp_of_log_weight (floor scale : ℝ) (floorPositive : 0 < floor)
    (base score : Bin → ℝ) (bin : Bin) :
    weight floor scale base score bin =
      Real.exp (Real.log (max (base bin) floor) + scale * score bin) := by
  rw [Real.exp_add, Real.exp_log (floorPositive.trans_le (le_max_right _ _))]
  rfl

theorem weight_pos (floor scale : ℝ) (floorPositive : 0 < floor)
    (base score : Bin → ℝ) (bin : Bin) :
    0 < weight floor scale base score bin :=
  mul_pos (floorPositive.trans_le (le_max_right _ _)) (Real.exp_pos _)

variable [Fintype Bin]

noncomputable def probability (floor scale : ℝ) (base score : Bin → ℝ) (bin : Bin) : ℝ :=
  weight floor scale base score bin / ∑ k, weight floor scale base score k

theorem sum_probability [Nonempty Bin] (floor scale : ℝ) (floorPositive : 0 < floor)
    (base score : Bin → ℝ) :
    (∑ bin, probability floor scale base score bin) = 1 := by
  have positive : 0 < ∑ bin, weight floor scale base score bin :=
    Finset.sum_pos (fun bin _ => weight_pos floor scale floorPositive base score bin)
      Finset.univ_nonempty
  simp only [probability, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ positive.ne'

theorem probability_zero_scale (floor : ℝ) (base score : Bin → ℝ) (bin : Bin) :
    probability floor 0 base score bin = max (base bin) floor / ∑ k, max (base k) floor := by
  simp [probability, weight]

end GeoLean.Statistics.ExponentialTilt
