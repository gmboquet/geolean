import Mathlib.Tactic

namespace GeoLean.Numerics.OperationsRebound

/-- Apply to fluid mass and dissolved mass separately. The transfer
is signed. Production and injection change the total. -/
theorem budget (w n inj sold transfer : ℚ) :
    (w + inj - sold - transfer) + (n + transfer) + sold = w + n + inj := by ring

theorem monotone_contrast {d r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    |(1-r)*d| ≤ |d| := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ h0)

theorem bracket_order {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    0 ≤ r*r/2 - r*r*r/6 ∧ r*r/2 - r*r*r/6 ≤ r*r/2 := by
  constructor
  · nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h1)]
  · exact sub_le_self _ (by positivity)

/-- Conditional on the Taylor bracket for the exact decay factor.
Pressure magnitudes are referenced to the same datum. -/
theorem neighbor_bracket {beforeDiff share decay r euler : ℚ}
    (h : 0 ≤ beforeDiff) (ha : 0 ≤ share)
    (lo : 1-r+r*r/2-r*r*r/6 ≤ decay) (hi : decay ≤ 1-r+r*r/2) :
    euler + beforeDiff*share*(r*r/2-r*r*r/6) ≤ euler + beforeDiff*share*(decay-(1-r)) ∧
    euler + beforeDiff*share*(decay-(1-r)) ≤ euler + beforeDiff*share*(r*r/2) := by
  have hmul := mul_nonneg h ha
  have a : r*r/2-r*r*r/6 ≤ decay-(1-r) := by linarith
  have b : decay-(1-r) ≤ r*r/2 := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left a hmul]
  · linarith [mul_le_mul_of_nonneg_left b hmul]

/-- Given this same shutdown opening state, a threshold at 103 Pa
separates Euler and every decay factor in the assumed interval. -/
theorem false_clear {decay : ℚ} (h : 29/48 ≤ decay) :
    (205/2 : ℚ) < 103 ∧ 103 < 100 + 5*decay := by constructor <;> linarith

theorem late_tradeoff :
    (195/2:ℚ) + 5 = 205/2 ∧ (17/400:ℚ) - 3/400 = 7/200 ∧
    (20 + 25/4 + 4 : ℚ) < 20 + 21/4 + 21/4 := by norm_num

end GeoLean.Numerics.OperationsRebound
