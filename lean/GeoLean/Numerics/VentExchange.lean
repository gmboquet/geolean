import Mathlib.Tactic

namespace GeoLean.Numerics.VentExchange

/-- Dissolved and particulate phases share one input. -/
theorem phases (q c r : ℚ) : (q*c - q*c*r) + q*c*r = q*c := by ring

/-- Each transported material is partitioned once. -/
theorem retained (opening q f dt : ℚ) :
    opening + (1-f)*q*dt + f*q*dt = opening + q*dt := by ring

/-- A larger diffuse discharge can preserve dissolved transport exactly
    by consuming an additional fraction of the incoming solute. -/
theorem masked (q c r : ℚ) :
    (2*q)*c*(1 - (1+r)/2) = q*c*(1-r) ∧
    (2*q)*c*((1+r)/2) - q*c*r = q*c := by
  constructor <;> ring

theorem nutrient_alias :
    ((3 + 2 + 1 : ℚ) / 1000) * (1/2) / 10 =
      ((3 + 4*(1 - 1/2) + 1 : ℚ) / 1000) * (1/2) / 10 ∧
    (4000 * (100 + 4 * 5 + 2) - 4000 * (100 + 2 * 5 + 2) : ℚ) = 40000 := by
  norm_num

/-- The larger predicted reading is above detection, and even its worst
    negative offset cannot meet the smaller reading. -/
theorem distinguish {lo hi radius threshold a b : ℚ}
    (gap : 2 * radius < hi - lo) (det : threshold < hi - radius)
    (ha : a ≤ radius) (hb : -radius ≤ b) :
    lo+a < hi+b ∧ threshold < hi+b := by
  constructor <;> linarith

/-- In one dimension, if the center clears both edges by r, then the
    whole displaced footprint is inside the sampled aperture. -/
theorem aperture {left right x d r : ℚ} (hl : left ≤ x-r)
    (hr : x+r ≤ right) (lo : -r ≤ d) (hi : d ≤ r) :
    left ≤ x+d ∧ x+d ≤ right := by
  constructor <;> linarith

end GeoLean.Numerics.VentExchange
