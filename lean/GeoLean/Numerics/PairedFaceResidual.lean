import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Local face and time error transfer. The geometric and regularity premises
are separate from the conditional algebra. -/
namespace GeoLean.Numerics.PairedFaceResidual

theorem net_defect (left right requested : ℝ) :
    left + right = (left - requested) + (right + requested) := by ring

theorem shared_bias_invisible (requested bias : ℝ) :
    (requested + bias) + (-requested - bias) = 0 ∧
    (requested + bias) - requested = bias := by
  constructor <;> ring

theorem transfer_bound {left right requested el er : ℝ}
    (hl : |left - requested| ≤ el) (hr : |right + requested| ≤ er) :
    |left + right| ≤ el + er := by
  rw [net_defect left right requested]
  exact le_trans (abs_add_le _ _) (add_le_add hl hr)

/-- The remainders here are for *means* relative to a common face tangent. -/
theorem gradient_error {a b c g l r el er kl kr : ℝ}
    (positive : 0 < (a+b)/2)
    (left : l = c - g*a/2 + el) (right : r = c + g*b/2 + er)
    (hl : |el| ≤ kl) (hr : |er| ≤ kr) :
    |(r-l) / ((a+b)/2) - g| ≤ (kr+kl)/((a+b)/2) := by
  have h : (r-l) / ((a+b)/2) - g = (er-el)/((a+b)/2) := by
    have hn : (a+b)/2 ≠ 0 := ne_of_gt positive
    rw [left, right, sub_eq_iff_eq_add]
    apply (div_eq_iff hn).2
    rw [add_mul, div_mul_cancel₀ _ hn]
    ring
  rw [h, abs_div, abs_of_pos positive]
  exact div_le_div_of_nonneg_right (le_trans (abs_sub _ _) (add_le_add hr hl)) positive.le

/-- Residual tolerance contributes only one of three terms on an implicit step. -/
theorem implicit_error {m endpoint previous localDefect residual : ℝ}
    (hm : 0 < m)
    (inverse : m * |endpoint| ≤ |previous + localDefect + residual|) :
    |endpoint| ≤ (|previous| + |localDefect| + |residual|)/m := by
  apply (le_div_iff₀ hm).2
  rw [mul_comm]
  exact le_trans inverse (le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl))

theorem refine_mass (parent left right mean : ℝ) (covers : left + right = parent) :
    left * mean + right * mean = parent * mean := by
  rw [← add_mul, covers]

end GeoLean.Numerics.PairedFaceResidual
