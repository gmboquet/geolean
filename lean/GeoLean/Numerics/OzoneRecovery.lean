import Mathlib.Tactic

namespace GeoLean.Numerics.OzoneRecovery

/-- Active and reservoir populations exhaust the finite halogen pool. -/
theorem partition (h a : ℚ) (ha : 0 ≤ a) :
    h*a/(1+a) + h/(1+a) = h := by
  have hn : 1+a ≠ 0 := by positivity
  field_simp
  <;> ring

theorem saturation (h a : ℚ) (hh : 0 < h) (ha : 0 < a) :
    h*a/(1+a) < h*a := by
  rw [div_lt_iff₀ (show 0 < 1+a by positivity)]
  nlinarith [mul_pos (mul_pos hh ha) ha]

theorem exchange (l u x y f p q d e : ℚ) :
    (l+x-f+p-d)+(u+y+f+q-e) = l+u+x+y+p+q-d-e := by ring

theorem same_column (l u f : ℚ) : (l-f)+(u+f) = l+u := by ring

theorem unequal_extinction (l u f a b : ℚ) :
    a*(l-f)+b*(u+f)-(a*l+b*u) = (b-a)*f := by ring

theorem forward_shift (l u f a b : ℚ) (hf : 0 < f) (hab : a < b) :
    a*l+b*u < a*(l-f)+b*(u+f) := by
  linarith [unequal_extinction l u f a b, mul_pos (sub_pos.mpr hab) hf]

theorem implicit_width (x : ℚ) (hx : 0 ≤ x) :
    1/(1+x) - (1-x) = x^2/(1+x) := by
  have hn : 1+x ≠ 0 := by positivity
  field_simp
  <;> ring

theorem beam_undecided :
    (4:ℚ)/5 + 4*(1-3/10) < 19/5 ∧
    (19:ℚ)/5 < 4/5 + 4/(1+3/10) := by norm_num

theorem initial_loss :
    (150:ℚ) * (1 - (4/5)*(1/(1+1))) + 100 = 190 ∧
    (150:ℚ) * (1 - 4/5) + 100 = 130 := by norm_num

theorem conditional_split (issued ozone cloud aerosol albedo measured : ℚ) :
    (ozone-issued)+(cloud-ozone)+(aerosol-cloud)+(albedo-aerosol)+(measured-albedo)
      = measured-issued := by ring

end GeoLean.Numerics.OzoneRecovery
