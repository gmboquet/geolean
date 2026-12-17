import Mathlib.Tactic

namespace GeoLean.Numerics.VentLedger

theorem partition (p q : ℚ) :
    (1-p)+(p-p*q)+p*q = 1 := by ring

theorem heat_balance (c h w l : ℚ) :
    (c*h-w*l)+w*l = c*h := by ring

theorem impossible_fusion (a l c : ℚ)
    (ha : 7 < a) (hl : 1 < l) (hc : 7 < c) : 12 < a+l+c := by linarith

theorem informative_melt (w : ℚ) (ha : |w-1| < 3/2) (hb : |w-4| < 3/2) : False := by
  rw [abs_lt] at ha hb
  linarith

end GeoLean.Numerics.VentLedger
