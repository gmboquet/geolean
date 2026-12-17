import Mathlib.Tactic

namespace GeoLean.Numerics.CoastalDependence

theorem conserved (a b route : ℚ) :
    (a-route)+(b+route) = a+b := by ring

/-- Bound the full perturbation of the storm/river interaction.
The product of the errors belongs in the radius. -/
theorem product_radius (s r ds dr : ℚ) :
    |(s+ds)*(r+dr)-s*r| ≤ |s|*|dr| + |r|*|ds| + |ds|*|dr| := by
  rw [show (s+ds)*(r+dr)-s*r = (s*dr + r*ds) + ds*dr by ring]
  calc
    _ ≤ |s*dr + r*ds| + |ds*dr| := abs_add_le _ _
    _ ≤ (|s*dr| + |r*ds|) + |ds*dr| := by linarith [abs_add_le (s*dr) (r*ds)]
    _ = _ := by rw [abs_mul, abs_mul, abs_mul]

/-- Joint table (both, storm only, river only, neither) with
P(storm) = P(river) = 1/2, for any intersection mass in [0,1/2]. -/
theorem possible_pairings {q : ℚ} (l : 0 ≤ q) (h : q ≤ 1/2) :
    0 ≤ q ∧ 0 ≤ 1/2-q ∧ q+(1/2-q) = 1/2 ∧ (1/2-q)+q = 1/2 ∧
      q+(1/2-q)+(1/2-q)+q = 1 := by
  refine ⟨l, sub_nonneg.mpr h, ?_, ?_, ?_⟩ <;> ring

theorem warning_flip :
    (27/10-18/10 : ℚ) < 19/20 ∧ (19/20 : ℚ) ≤ 27/10-17/10 ∧
    (17/10-13/10 : ℚ) < 19/20 ∧ (12/10 : ℚ) < 13/10 := by norm_num

theorem paired_reversal :
    (0 : ℚ) < 2/5 ∧ (2/5 : ℚ) ≤ 1/2 := by norm_num

end GeoLean.Numerics.CoastalDependence
