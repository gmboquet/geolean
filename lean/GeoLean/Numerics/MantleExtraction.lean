import Mathlib.Tactic

namespace GeoLean.Numerics.MantleExtraction

theorem dry_mass (m g a b c e : ℚ) :
    (m-g)+(g-a)+c+(a+b-c-e)+e = m+b := by ring

theorem batch (v f d : ℚ) (h : d*(1-f)+f ≠ 0) :
    (1-f)*d*(v/(d*(1-f)+f))+f*(v/(d*(1-f)+f)) = v := by
  field_simp
  <;> ring

theorem thermal_alias (t f d : ℚ) :
    t+d+(f-d) = t+f := by ring

theorem narrow_thermometer (t r : ℚ) (h : r < 100)
    (a : |t-200| ≤ r) (b : |t| ≤ r) : False := by
  rw [abs_le] at a b
  linarith

end GeoLean.Numerics.MantleExtraction
