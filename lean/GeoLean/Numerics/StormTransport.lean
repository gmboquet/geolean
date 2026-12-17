import Mathlib.Tactic

namespace GeoLean.Numerics.StormTransport

theorem redistribution (s a : ℚ) : a*s+(1-a)*s=s := by ring

theorem closure (i j u v x a b c d r : ℚ) :
    (i-a-c)+(j+x+a-d)+((u-b)*(1-r)+c)+((v+b)*(1-r)+d)+r*(u+v) =
      i+j+u+v+x := by ring

theorem peak_alias :
    (6:ℚ)+4+2 = 8+2+2 ∧ (6:ℚ) ≥ 6 ∧ (8:ℚ) ≥ 6 ∧ (6:ℚ) < 7 ∧ (7:ℚ) < 8 := by
  norm_num

theorem missing_bound (measured remainder dose cap : ℚ)
    (h : measured+remainder = dose) (hmin : cap ≤ measured) :
    remainder ≤ dose-cap := by linarith

end GeoLean.Numerics.StormTransport
