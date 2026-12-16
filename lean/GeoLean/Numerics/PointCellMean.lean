import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! A signed derivative-kernel projection from a uniform cell mean to one point. -/

namespace GeoLean.Numerics.PointCellMean

open MeasureTheory Set
open scoped Interval

/-- Two nonnegative kernels capture the two sides of the same point. -/
theorem point_sub_mean_numerator (f fLeft fRight : ℝ → ℝ) (a L : ℝ)
    (hLeft : ∀ x ∈ [[0, a]], HasDerivWithinAt f (fLeft x) [[0, a]] x)
    (hRight : ∀ x ∈ [[a, L]], HasDerivWithinAt f (fRight x) [[a, L]] x)
    (hfL : IntervalIntegrable f volume 0 a) (hfR : IntervalIntegrable f volume a L)
    (hdL : IntervalIntegrable fLeft volume 0 a) (hdR : IntervalIntegrable fRight volume a L) :
    L * f a - (∫ x in (0 : ℝ)..L, f x) =
      (∫ x in (0 : ℝ)..a, x * fLeft x) - (∫ x in a..L, (L - x) * fRight x) := by
  have left := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun x _ => (hasDerivAt_id x).hasDerivWithinAt) hLeft
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 a) hdL
  have right := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun x _ => ((hasDerivAt_const x L).sub (hasDerivAt_id x)).hasDerivWithinAt) hRight
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ) - 1) volume a L) hdR
  rw [← intervalIntegral.integral_add_adjacent_intervals hfL hfR]
  simp only [id_eq, zero_mul, sub_zero, one_mul] at left
  simp only [Pi.sub_apply, id_eq, sub_self, zero_mul, zero_sub, neg_mul, one_mul,
    intervalIntegral.integral_neg] at right
  rw [left, right]
  ring

/-- Divide the difference of two bounded weighted integrals by the cell length. -/
theorem signed_weighted_difference_mem
    {L wl wr il ir glLo glHi grLo grHi : ℝ}
    (positive : 0 < L) (left : wl * glLo ≤ il ∧ il ≤ wl * glHi)
    (right : wr * grLo ≤ ir ∧ ir ≤ wr * grHi) :
    (wl * glLo - wr * grHi) / L ≤ (il - ir) / L ∧
      (il - ir) / L ≤ (wl * glHi - wr * grLo) / L :=
  ⟨div_le_div_of_nonneg_right (sub_le_sub left.1 right.2) positive.le,
   div_le_div_of_nonneg_right (sub_le_sub left.2 right.1) positive.le⟩

/-- Centering the spatial quadratic at its stationary coordinate makes its curvature explicit. -/
theorem centered_spatial_quadratic (L a left right : ℝ) (hne : left ≠ right) :
    let v := -right * L / (left - right)
    (left * a ^ 2 - right * (L - a) ^ 2) -
      (left * v ^ 2 - right * (L - v) ^ 2) = (left - right) * (a - v) ^ 2 := by
  dsimp
  field_simp [sub_ne_zero.mpr hne] <;> ring

end GeoLean.Numerics.PointCellMean
