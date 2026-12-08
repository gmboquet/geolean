import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

namespace GeoLean.General.BoundedLeastSquares

variable {M V : Type*} [AddCommGroup M] [Module ℝ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A nonzero null direction leaves the observations unchanged. -/
theorem data_kernel_ambiguity (g : M →ₗ[ℝ] V) (s h : M)
    (nonzero : h ≠ 0) (kernel : g h = 0) :
    s + h ≠ s ∧ g (s + h) = g s := by
  constructor
  · intro unchanged
    apply nonzero
    exact add_left_cancel (unchanged.trans (add_zero s).symm)
  · simp [kernel]

/-- The midpoint objective equals the average objective less one quarter of
the squared image of the displacement between candidates. -/
theorem augmented_residual_midpoint (g : M →ₗ[ℝ] V) (d : V) (x y : M) :
    ‖g ((1 / 2 : ℝ) • (x + y)) - d‖ ^ 2 =
      (‖g x - d‖ ^ 2 + ‖g y - d‖ ^ 2) / 2 - ‖g (x - y)‖ ^ 2 / 4 := by
  have add_residual :
      g ((1 / 2 : ℝ) • (x + y)) - d =
        (1 / 2 : ℝ) • ((g x - d) + (g y - d)) := by
    rw [map_smul, map_add, sub_add_sub_comm, smul_sub]
    have h : (1 / 2 : ℝ) • (d + d) = d := by
      rw [← two_smul ℝ d, smul_smul]
      norm_num
    rw [h]
  have sub_residual : g (x - y) = (g x - d) - (g y - d) := by
    rw [map_sub, sub_sub_sub_cancel_right]
  rw [add_residual, sub_residual, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have h := parallelogram_law_with_norm ℝ (g x - d) (g y - d)
  nlinarith only [h]

/-- An injective augmented forward map has at most one squared-residual
minimizer on a midpoint-closed constraint set. Stack weighted response and
scaled penalty maps to apply this to regularized least squares. -/
theorem unique_with_injective_augmentation (g : M →ₗ[ℝ] V) (d : V) {S : Set M}
    (midpoints : ∀ x ∈ S, ∀ y ∈ S, (1 / 2 : ℝ) • (x + y) ∈ S)
    (identifiable : Function.Injective g) {x y : M}
    (hx : x ∈ S) (hy : y ∈ S)
    (best_x : ∀ z ∈ S, ‖g x - d‖ ^ 2 ≤ ‖g z - d‖ ^ 2)
    (best_y : ∀ z ∈ S, ‖g y - d‖ ^ 2 ≤ ‖g z - d‖ ^ 2) :
    x = y := by
  have objectives := le_antisymm (best_x y hy) (best_y x hx)
  have mid := best_x _ (midpoints x hx y hy)
  rw [augmented_residual_midpoint, ← objectives] at mid
  have zero : ‖g (x - y)‖ = 0 := by nlinarith
  apply sub_eq_zero.mp
  apply identifiable
  rw [norm_eq_zero.mp zero, map_zero]

end GeoLean.General.BoundedLeastSquares
