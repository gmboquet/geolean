import Mathlib.Tactic

namespace GeoLean.Numerics.CompoundOcean

/-- Signed exchange between two layers cannot change the column inventory. -/
theorem oxygen (a b exchange ha hb va vb ra rb : ℚ) :
    (a + (exchange + ha) + va - ra) + (b + (-exchange + hb) + vb - rb) =
      a + b + ha + hb + va + vb - (ra + rb) := by ring

theorem sensible_heat (a b q ta tb : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * ((tb - ta) * (q/a)) + b * ((ta - tb) * (q/b)) = 0 := by
  field_simp
  <;> ring

theorem demand_effect (opening supplied base sensitivity warming : ℚ) :
    (opening + supplied - base * (1 + sensitivity * warming)) -
      (opening + supplied - base) = -(base * sensitivity * warming) := by ring

/-- Oxygen inventory alone cannot distinguish a transport error from an
    equal respiratory error. -/
theorem compensation (x a r shift : ℚ) :
    x + (a + shift) - (r + shift) = x + a - r := by ring

theorem incompatible_offsets {a b x : ℚ} (h : a < b) (h₁ : x ≤ a) (h₂ : b ≤ x) :
    False := by linarith

/-- The same marginal probabilities admit radically different co-exposure. -/
theorem equal_marginals :
    (1/2 + 0 : ℚ) = 0 + 1/2 ∧
    (1/2 : ℚ) * (1/2) = 1/4 ∧
    (1 - 1/2 : ℚ)^2 < (1 - 1/4 : ℚ)^2 ∧
    (1 - 1/4 : ℚ)^2 < (1 - 0 : ℚ)^2 := by norm_num

/-- First deep cell. Units are K and kg per 1000 cubic metres. -/
theorem either_pair :
    (5 - 1/2 * (1 + 2) : ℚ) ≤ 36/10 ∧
    (36/10 : ℚ) < 5 - 1/2 * (1 + 1) ∧
    (36/10 : ℚ) < 5 + 1/2 - 1/2 * (1 + 2) ∧
    (5 - 1/2 - 1/2 * (1 + 1) : ℚ) ≤ 36/10 := by norm_num

theorem second_mixed :
    (282 + (280 - 282) * (250/1000) : ℚ) = 563/2 ∧
    (7/2 + (5 - 7/2) * (250/1000) - 1/2 * (1 + 3/2) : ℚ) = 21/8 := by
  norm_num

end GeoLean.Numerics.CompoundOcean
