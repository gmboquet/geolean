import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Exact uniform subdivision of an integer clock and proportional source
allocation on the resulting support. -/

namespace GeoLean.Numerics.UniformSubsteps

open scoped BigOperators

/-- A positive, exactly divisible interval gives a positive integer step.
The modulo test matches Euclidean remainder for these positive operands. -/
theorem divisible_interval {start finish : ℤ} {parts : ℕ}
    (ordered : start < finish) (positiveCount : 0 < parts)
    (exactRemainder : (finish - start) % (parts : ℤ) = 0) :
    let step := (finish - start) / (parts : ℤ)
    0 < step ∧ (parts : ℤ) * step = finish - start := by
  let step := (finish - start) / (parts : ℤ)
  have division : (parts : ℤ) * step = finish - start := by
    simpa [step, exactRemainder] using Int.emod_add_mul_ediv (finish - start) (parts : ℤ)
  have countNonnegative : 0 ≤ (parts : ℤ) := by exact_mod_cast (Nat.le_of_lt positiveCount)
  refine ⟨lt_of_not_ge fun nonpositive => ?_, division⟩
  have nonpositiveProduct := mul_nonpos_of_nonneg_of_nonpos countNonnegative nonpositive
  rw [division] at nonpositiveProduct
  exact (not_le_of_gt (sub_pos.mpr ordered)) nonpositiveProduct

/-- Boundary `i` on an integer clock with fixed increment `step`. -/
def boundary (start step : ℤ) (i : ℕ) : ℤ :=
  start + i * step

@[simp] theorem boundary_zero (start step : ℤ) : boundary start step 0 = start := by
  simp [boundary]

theorem boundary_last {start finish step : ℤ} {parts : ℕ}
    (exactDivision : (parts : ℤ) * step = finish - start) :
    boundary start step parts = finish := by
  rw [boundary, exactDivision]
  ring

theorem consecutive_duration (start step : ℤ) (i : ℕ) :
    boundary start step (i + 1) - boundary start step i = step := by
  simp only [boundary, Nat.cast_add, Nat.cast_one]
  ring

theorem consecutive_order (start : ℤ) {step : ℤ} (positive : 0 < step) (i : ℕ) :
    boundary start step i < boundary start step (i + 1) := by
  have duration := consecutive_duration start step i
  omega

/-- Exact division makes the sum of child clock durations equal the parent duration. -/
theorem elapsed_conserved {start finish step : ℤ} {parts : ℕ}
    (exactDivision : (parts : ℤ) * step = finish - start) :
    (∑ i ∈ Finset.range parts, (boundary start step (i + 1) - boundary start step i)) =
      finish - start := by
  simp only [consecutive_duration, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact exactDivision

/-- Each child's duration divided by the parent duration is exactly `1 / parts`. -/
theorem duration_share {start finish step : ℤ} {parts : ℕ}
    (positive : 0 < step) (exactDivision : (parts : ℤ) * step = finish - start) (i : ℕ) :
    ((boundary start step (i + 1) - boundary start step i : ℤ) : ℚ) /
      ((finish - start : ℤ) : ℚ) = 1 / (parts : ℚ) := by
  have hstep : (step : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt positive)
  rw [consecutive_duration, ← exactDivision]
  push_cast
  rw [div_mul_cancel_right₀ hstep, one_div]

theorem shares_sum (parts : ℕ) (positive : 0 < parts) :
    (∑ _i ∈ Finset.range parts, (1 : ℚ) / (parts : ℚ)) = 1 := by
  have countNe : (parts : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_one_div_cancel countNe

/-- Proportional allocations of a signed amount sum to the original amount.
The allocation law must be established separately for the physical source. -/
theorem proportional_source_conserved (parts : ℕ) (positive : 0 < parts) (amount : ℚ) :
    (∑ _i ∈ Finset.range parts, amount * ((1 : ℚ) / (parts : ℚ))) = amount := by
  rw [← Finset.mul_sum, shares_sum parts positive, mul_one]

/-- The corresponding conservation law for a constant rate integrated
over every child, in the unit used by the clock. -/
theorem constant_rate_source_conserved {start finish step : ℤ} {parts : ℕ}
    (exactDivision : (parts : ℤ) * step = finish - start) (rate : ℚ) :
    (∑ i ∈ Finset.range parts, rate * ((boundary start step (i + 1) - boundary start step i : ℤ) : ℚ)) =
      rate * ((finish - start : ℤ) : ℚ) := by
  rw [← Finset.mul_sum, ← Int.cast_sum, elapsed_conserved exactDivision]

end GeoLean.Numerics.UniformSubsteps
