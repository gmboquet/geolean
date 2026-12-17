import Mathlib.Tactic

namespace GeoLean.Numerics.HeatPerturbation

theorem interaction (s l c j : ℚ) :
    (j-c)-(l-s) = (j-l)-(c-s) := by ring

theorem bounded (s l c j e : ℚ) (hs : |s| ≤ e) (hl : |l| ≤ e)
    (hc : |c| ≤ e) (hj : |j| ≤ e) :
    |(j-c)-(l-s)| ≤ 4*e := by
  rw [abs_le] at hs hl hc hj ⊢
  constructor <;> linarith

theorem heat_alias : (300:ℚ)+10/(5/2) = 300+2+(15-4*(5/2))/(5/2) := by norm_num

end GeoLean.Numerics.HeatPerturbation
