import Mathlib.Tactic

namespace GeoLean.Numerics.SoilPoreContrast

theorem equal_porosity :
    ((1:ℚ)+0+0+1+1+0+0+1)/8 = (1+0+0+1+0+1+1+0)/8 ∧
    ((1:ℚ)*1+0*0+0*0+1*1) = 2 ∧ ((1:ℚ)*0+0*1+0*1+1*0) = 0 := by
  norm_num

theorem distinct_discharge (g d : ℚ) (hg : 0 < g) (hd : 0 < d) :
    (0:ℚ)*g*d < 2*(g/2)*d := by
  rw [zero_mul, zero_mul]
  positivity

theorem profile_alias (upper lower q : ℚ) :
    upper+q-q = upper+2*q-2*q ∧ lower+q/2 = lower+2*q/4 := by
  constructor <;> ring

theorem mineral_balance (m f l d e w t r : ℚ) :
    (m+d-e-w)+(f+w-t)+(l+t-r)+e+r = m+f+l+d := by ring

theorem carbon_balance (u l s g t e : ℚ) :
    (u+s-g-t)+(l+t-e)+g+e = u+l+s := by ring

end GeoLean.Numerics.SoilPoreContrast
