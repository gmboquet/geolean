import Mathlib.Tactic

namespace GeoLean.Numerics.SiteResponse

def gain (pulse scale ratio : ℚ) := scale * pulse / (1 + ratio)

theorem compression {a g r : ℚ} (ha : 0 < a) (hg : 0 < g) (hr : 0 < r) :
    gain a g r < g*a := by
  unfold gain
  apply (div_lt_iff₀ (by positivity)).2
  nlinarith [mul_pos (mul_pos hg ha) hr]

theorem first_step {a r d : ℚ} (h : 0 < 1+d*r) :
    (1+d*r)*(-a/(1+d*r)) = -a := by
  field_simp

theorem coherent_upper (a b j : ℚ) (ha : j ≤ a) (hb : j ≤ b) :
    j ≤ min a b := le_min ha hb

theorem unknown_joint (x : ℚ) (h : 0 ≤ x) (u : x ≤ 1/2) :
    0 ≤ x ∧ 0 ≤ 1/2-x ∧ x + (1/2-x) + (1/2-x) + x = 1 := by
  constructor
  · exact h
  constructor <;> linarith

theorem two_stations :
    (20:ℚ)/21 * gain 1 2 (1/4) > 7/5 ∧
    (20:ℚ)/21 * gain 1 2 1 < 7/5 ∧
    (90:ℚ)/43 * gain 1 2 (1/4) > 3 ∧
    (90:ℚ)/43 * gain 1 2 1 < 3 := by
  norm_num [gain]

end GeoLean.Numerics.SiteResponse
