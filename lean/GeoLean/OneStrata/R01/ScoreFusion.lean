import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact model for the final global/context fusion operation. The tensors
and arithmetic of the trained checkpoint must be checked independently. -/

namespace GeoLean.OneStrata.R01.ScoreFusion

open scoped BigOperators

variable {Bin : Type*}

noncomputable def weight (floor scale : ℝ) (global contextual : Bin → ℝ) (bin : Bin) : ℝ :=
  max (global bin) floor * Real.exp (scale * contextual bin)

theorem weight_eq_exp_of_fused_logit (floor scale : ℝ) (floorPositive : 0 < floor)
    (global contextual : Bin → ℝ) (bin : Bin) :
    weight floor scale global contextual bin =
      Real.exp (Real.log (max (global bin) floor) + scale * contextual bin) := by
  rw [Real.exp_add, Real.exp_log (floorPositive.trans_le (le_max_right _ _))]
  rfl

theorem weight_pos (floor scale : ℝ) (floorPositive : 0 < floor)
    (global contextual : Bin → ℝ) (bin : Bin) :
    0 < weight floor scale global contextual bin :=
  mul_pos (floorPositive.trans_le (le_max_right _ _)) (Real.exp_pos _)

variable [Fintype Bin]

noncomputable def probability (floor scale : ℝ) (global contextual : Bin → ℝ) (bin : Bin) : ℝ :=
  weight floor scale global contextual bin / ∑ k, weight floor scale global contextual k

theorem sum_probability [Nonempty Bin] (floor scale : ℝ) (floorPositive : 0 < floor)
    (global contextual : Bin → ℝ) :
    (∑ bin, probability floor scale global contextual bin) = 1 := by
  have positive : 0 < ∑ bin, weight floor scale global contextual bin :=
    Finset.sum_pos (fun bin _ => weight_pos floor scale floorPositive global contextual bin)
      Finset.univ_nonempty
  simp only [probability, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ positive.ne'

theorem probability_no_context (floor : ℝ) (global contextual : Bin → ℝ) (bin : Bin) :
    probability floor 0 global contextual bin = max (global bin) floor / ∑ k, max (global k) floor := by
  simp [probability, weight]

end GeoLean.OneStrata.R01.ScoreFusion
