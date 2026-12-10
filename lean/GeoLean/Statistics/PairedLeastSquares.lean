import GeoLean.Statistics.CenteredLinearTrend

/-!
# Ordinary least squares on paired finite records

Center the predictor and reuse the normal equations and least-squares
decomposition of the centered fit. With a constant predictor, the fitted
values are the response mean, even though the slope is not identifiable.
-/

namespace GeoLean.Statistics.PairedLeastSquares

open GeoLean.Statistics.ForecastEfficiency
open GeoLean.Statistics.CenteredLinearTrend (timeSquareSum slope)
open scoped BigOperators

variable {Index : Type*} [Fintype Index]

noncomputable def centered (x : Index → ℝ) (i : Index) : ℝ := x i - mean x

noncomputable def gradient (x y : Index → ℝ) : ℝ := slope (centered x) y

noncomputable def fitted (x y : Index → ℝ) (i : Index) : ℝ :=
  mean y + gradient x y * centered x i

theorem sum_centered_predictor (x : Index → ℝ) : (∑ i, centered x i) = 0 :=
  sum_centered x

theorem gradient_sub_constant (x y : Index → ℝ) (offset : ℝ) :
    gradient x (fun i => y i - offset) = gradient x y := by
  unfold gradient CenteredLinearTrend.slope
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_centered_predictor, zero_mul, sub_zero]

theorem mean_sub_constant [Nonempty Index] (y : Index → ℝ) (offset : ℝ) :
    mean (fun i => y i - offset) = mean y - offset := by
  unfold mean
  rw [Finset.expect_sub_distrib, Fintype.expect_const]

theorem fitted_sub_constant [Nonempty Index] (x y : Index → ℝ) (offset : ℝ) (i : Index) :
    fitted x (fun i => y i - offset) i = fitted x y i - offset := by
  unfold fitted
  rw [gradient_sub_constant, mean_sub_constant]
  ring

theorem normal_equations [Nonempty Index] (x y : Index → ℝ) :
    (∑ i, (y i - fitted x y i)) = 0 ∧
      (∑ i, centered x i * (y i - fitted x y i)) = 0 := by
  by_cases hzero : timeSquareSum (centered x) = 0
  · have ht : ∀ i, centered x i = 0 := by
      intro i
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (centered x j))).1 hzero i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp (by simpa only [pow_two] using h)
    constructor
    · simpa [fitted, ht] using sum_centered y
    · simp [ht]
  · exact CenteredLinearTrend.normal_equations (centered x) y (sum_centered_predictor x) hzero

/-- The fitted values minimize squared loss among all affine predictions
of the response from the same predictor, including a constant predictor. -/
theorem minimizes_squared_loss [Nonempty Index] (x y : Index → ℝ) (intercept slope' : ℝ) :
    (∑ i, (y i - fitted x y i) ^ 2) ≤
      ∑ i, (y i - (intercept + slope' * x i)) ^ 2 := by
  let d : Index → ℝ := fun i => fitted x y i - (intercept + slope' * x i)
  let r : Index → ℝ := fun i => y i - fitted x y i
  have hd : ∀ i, d i = (mean y - intercept - slope' * mean x) +
      (gradient x y - slope') * centered x i := by
    intro i
    simp only [d, fitted, centered]
    ring
  obtain ⟨hres, hlin⟩ := normal_equations x y
  have hcross : (∑ i, d i * r i) = 0 := by
    simp_rw [hd, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (mean y - intercept - slope' * mean x) * (∑ i, r i) +
      (gradient x y - slope') * (∑ i, centered x i * r i) = 0
    rw [hres, hlin]
    ring
  have hsplit : (∑ i, (y i - (intercept + slope' * x i)) ^ 2) =
      (∑ i, r i ^ 2) + (∑ i, d i ^ 2) := by
    calc
      _ = ∑ i, (r i ^ 2 + d i ^ 2 + 2 * (d i * r i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [r, d]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
        ring
  rw [hsplit]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg (d i))

theorem squared_error_partition [Nonempty Index] (x y : Index → ℝ) :
    mse y x = mse (fitted x y) x + mse y (fitted x y) := by
  let d : Index → ℝ := fun i => fitted x y i - x i
  let r : Index → ℝ := fun i => y i - fitted x y i
  have hd : ∀ i, d i = (mean y - mean x) + (gradient x y - 1) * centered x i := by
    intro i
    simp only [d, fitted, centered]
    ring
  obtain ⟨hres, hlin⟩ := normal_equations x y
  have hcross : (∑ i, d i * r i) = 0 := by
    simp_rw [hd, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (mean y - mean x) * (∑ i, r i) +
      (gradient x y - 1) * (∑ i, centered x i * r i) = 0
    rw [hres, hlin]
    ring
  have hsplit : (∑ i, (y i - x i)^2) = (∑ i, d i ^ 2) + (∑ i, r i ^ 2) := by
    calc
      _ = ∑ i, (d i ^ 2 + r i ^ 2 + 2 * (d i * r i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [d, r]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
        ring
  unfold mse
  simp only [Fintype.expect_eq_sum_div_card]
  rw [hsplit, add_div]

#print axioms gradient_sub_constant
#print axioms mean_sub_constant
#print axioms fitted_sub_constant
#print axioms normal_equations
#print axioms minimizes_squared_loss
#print axioms squared_error_partition

end GeoLean.Statistics.PairedLeastSquares
