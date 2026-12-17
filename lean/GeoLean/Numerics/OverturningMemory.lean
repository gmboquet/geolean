import Mathlib.Tactic

namespace GeoLean.Numerics.OverturningMemory

theorem ledger (a f r : ℚ) :
    (a + f - a*r) + a*r = a + f := by ring

theorem nonnegative_stock {a f r : ℚ} (ha : 0 ≤ a) (hf : 0 ≤ f) (hr : r ≤ 1) :
    0 ≤ a + f - a*r := by
  have h := mul_nonneg ha (sub_nonneg.mpr hr)
  linarith

/-- With no initial anomaly, the first response does not depend on
    export fraction. The next reading separates two removal rates. -/
theorem equal_then_split {f a b g : ℚ} (hf : 0 < f) (hg : 0 < g) (hab : a < b) :
    (0 + f - 0*a) = (0 + f - 0*b) ∧
    12 - g*(f - f*a) < 12 - g*(f - f*b) := by
  have h := mul_pos (mul_pos hg hf) (sub_pos.mpr hab)
  constructor <;> linarith

/-- A lag statistic from three pre-issue residuals lies in [-1,1]
    whenever its energy denominator is positive. -/
theorem lag_bounds (a b c : ℚ) (h : 0 < a^2 + 2*b^2 + c^2) :
    -1 ≤ 2*(a*b + b*c)/(a^2 + 2*b^2 + c^2) ∧
    2*(a*b + b*c)/(a^2 + 2*b^2 + c^2) ≤ 1 := by
  constructor
  · apply (le_div_iff₀ h).2
    nlinarith [sq_nonneg (a+b), sq_nonneg (b+c)]
  · apply (div_le_iff₀ h).2
    nlinarith [sq_nonneg (a-b), sq_nonneg (b-c)]

theorem section_witness :
    (12 - 4*2 : ℚ) ≤ 5 ∧ (12 - 4*(2 - 2*1) : ℚ) ≥ 10 ∧
    (12 - 4*(2 - 2*0) : ℚ) ≤ 5 := by norm_num

theorem lag_alarm_on_control :
    2*((1:ℚ)*1 + 1*1)/(1^2 + 2*1^2 + 1^2) = 1 ∧
    (12 - 1 : ℚ) > 5 := by norm_num

end GeoLean.Numerics.OverturningMemory
