import Mathlib.Tactic

namespace GeoLean.Numerics.ProxyFeedback

theorem common_shift (x u a b m n : ℚ)
    (l : a + m*u ≤ x) (r : x ≤ b + n*u) : (m-n)*u ≤ b-a := by
  linarith

theorem unchanged_modern (x : ℚ) (a : 1 ≤ x) (b : x ≤ 2) :
    (1 ≤ x ∧ x ≤ 3) ∧ (2/3 ≤ x ∧ x ≤ 2) := by
  constructor <;> constructor <;> linarith

theorem conditional_equilibrium (x : ℚ) (a : 1 ≤ x) (b : x ≤ 2) :
    2 ≤ 4/x ∧ 4/x ≤ 4 := by
  have h : 0 < x := by linarith
  constructor
  · apply (le_div_iff₀ h).2
    linarith
  · apply (div_le_iff₀ h).2
    linarith

theorem impossible_transfer (t x : ℚ) (ht : 0 < t) (hu : t ≤ 3/2)
    (hx : x ≤ 2) (he : 4 ≤ x*t) : False := by
  nlinarith [mul_le_mul_of_nonneg_right hx ht.le]

theorem age_basis_difference :
    ((1950:ℚ) - 9906/10) - (1950 - 1175) = 922/5 := by norm_num

end GeoLean.Numerics.ProxyFeedback
