import GeoLean.Statistics.ForecastEfficiency

/-!
# Least-squares trends on a fixed centered time axis

With centered times and a nonzero sum of squared times, the OLS fit
has intercept equal to the record mean. A uniform observation error
propagates to the slope through the absolute time weights.
-/

namespace GeoLean.Statistics.CenteredLinearTrend

open GeoLean.Statistics.ForecastEfficiency
open scoped BigOperators

variable {Index : Type*} [Fintype Index]

noncomputable def timeSquareSum (time : Index → ℝ) : ℝ := ∑ i, time i ^ 2

noncomputable def slope (time observations : Index → ℝ) : ℝ :=
  (∑ i, time i * observations i) / timeSquareSum time

noncomputable def residual (time observations : Index → ℝ) (i : Index) : ℝ :=
  observations i - (mean observations + slope time observations * time i)

noncomputable def slopeError (time : Index → ℝ) (tolerance : ℝ) : ℝ :=
  tolerance * (∑ i, |time i|) / timeSquareSum time

theorem normal_equations [Nonempty Index] (time observations : Index → ℝ)
    (hcenter : (∑ i, time i) = 0) (htime : timeSquareSum time ≠ 0) :
    (∑ i, residual time observations i) = 0 ∧
      (∑ i, time i * residual time observations i) = 0 := by
  constructor
  · calc
      _ = (∑ i, (observations i - mean observations)) -
          slope time observations * (∑ i, time i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold residual
        ring
      _ = 0 := by rw [sum_centered, hcenter, mul_zero, sub_self]
  · calc
      _ = (∑ i, time i * observations i) - mean observations * (∑ i, time i) -
          slope time observations * timeSquareSum time := by
        unfold timeSquareSum
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold residual
        ring
      _ = 0 := by rw [hcenter, mul_zero, sub_zero, slope, div_mul_cancel₀ _ htime, sub_self]

/-- The residual sum of squares separates the fitted residuals from the
two squared parameter errors. -/
theorem least_squares_decomposition [Nonempty Index] (time observations : Index → ℝ)
    (intercept gradient : ℝ) (hcenter : (∑ i, time i) = 0)
    (htime : timeSquareSum time ≠ 0) :
    (∑ i, (observations i - (intercept + gradient * time i)) ^ 2) =
      (∑ i, residual time observations i ^ 2) +
        (Fintype.card Index : ℝ) * (mean observations - intercept) ^ 2 +
        timeSquareSum time * (slope time observations - gradient) ^ 2 := by
  let a := mean observations - intercept
  let b := slope time observations - gradient
  let r := residual time observations
  obtain ⟨hr, hrt⟩ := normal_equations time observations hcenter htime
  calc
    _ = ∑ i, (r i ^ 2 + a ^ 2 + time i ^ 2 * b ^ 2 +
        2 * a * r i + 2 * b * (time i * r i) + 2 * a * b * time i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [r, a, b, residual]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
        ← Finset.mul_sum]
      change _ = (∑ i, r i ^ 2) + (Fintype.card Index : ℝ) * a ^ 2 + timeSquareSum time * b ^ 2
      rw [show (∑ i, r i) = 0 from hr, show (∑ i, time i * r i) = 0 from hrt, hcenter]
      simp [timeSquareSum]

theorem slope_abs_sub_le (time observations reconstructed : Index → ℝ)
    {tolerance : ℝ} (htime : 0 < timeSquareSum time)
    (h : ∀ i, |observations i - reconstructed i| ≤ tolerance) :
    |slope time observations - slope time reconstructed| ≤ slopeError time tolerance := by
  unfold slope slopeError
  rw [← sub_div, abs_div, abs_of_pos htime, ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ htime.le
  calc
    _ ≤ ∑ i, |time i * observations i - time i * reconstructed i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, tolerance * |time i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, mul_comm tolerance]
      exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

/-- A period change is a difference between two fitted values in the
original share units, with no division by a starting share. -/
theorem period_change_abs_sub_le (time observations reconstructed : Index → ℝ)
    (first last : ℝ) {tolerance : ℝ} (htime : 0 < timeSquareSum time)
    (h : ∀ i, |observations i - reconstructed i| ≤ tolerance) :
    |slope time observations * (last - first) - slope time reconstructed * (last - first)| ≤
      |last - first| * slopeError time tolerance := by
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (slope_abs_sub_le time observations reconstructed htime h)
    (abs_nonneg _)

#print axioms normal_equations
#print axioms least_squares_decomposition
#print axioms slope_abs_sub_le
#print axioms period_change_abs_sub_le

end GeoLean.Statistics.CenteredLinearTrend
