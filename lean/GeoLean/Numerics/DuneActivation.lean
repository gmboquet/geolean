import Mathlib.Tactic

namespace GeoLean.Numerics.DuneActivation

theorem finite_donor {s c f : ℚ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    (h₀ : 0 ≤ f) (h₁ : f ≤ 1) :
    0 ≤ min c (s*f) ∧ min c (s*f) ≤ s := by
  exact ⟨le_min hc (mul_nonneg hs h₀),
    le_trans (min_le_right _ _) (mul_le_of_le_one_left hs h₁)⟩

/-- Interior exchanges cancel even though the shape changes. -/
theorem row_budget (a b c i x y z : ℚ) :
    (a+i-x) + (b+x-y) + (c+y-z) = a+b+c+i-z := by ring

theorem unknown_boundary (opening closing leak : ℚ) :
    (opening + (closing-opening+leak) - leak) = closing := by ring

/-- Doubling the angle makes a crest axis independent of endpoint order. -/
theorem axis_reversal (a b : ℚ) :
    (-a)^2 - (-b)^2 = a^2-b^2 ∧ 2*(-a)*(-b) = 2*a*b := by
  constructor <;> ring

theorem activation :
    (10 - (4 + 4*(1/4) + 2*(1/2)) : ℚ) = 4 ∧
    (3 : ℚ) < 7/2 ∧ (7/2 : ℚ) < 4 ∧ (7/2 - 3 : ℚ)*2 = 1 := by norm_num

theorem opposed_displacements (d : ℚ) :
    (d + (-d))/2 = 0 ∧ (d^2 + (-d)^2)/2 = d^2 := by constructor <;> ring

theorem two_windows :
    (14 + 1 - 0 : ℚ) = 15 ∧ (15 + 0 - 3 : ℚ) = 12 ∧
    (10 * (12 - 1) / 15 : ℚ) = 22/3 ∧ (10 * 10 / 12 : ℚ) = 25/3 := by norm_num

end GeoLean.Numerics.DuneActivation
