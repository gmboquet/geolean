import Mathlib.Tactic

namespace GeoLean.Numerics.CoastalCascade

theorem two_branches (gross loss port shore w s t : ℚ) :
    let v := gross-loss-port-shore
    loss+port+shore+(w*v-s)+s+((1-w)*v-t)+t = gross := by
  dsimp
  ring

theorem delivered_before (t delivery err need : ℚ) (he : 0 ≤ err) (hn : 0 < need)
    (h : need ≤ t-err-delivery) : delivery < t := by linarith

theorem too_late (t delivery err : ℚ) (he : 0 ≤ err) (h : t ≤ delivery) :
    t-err-delivery ≤ 0 := by linarith

theorem linked_not_independent :
    ((1-(1:ℚ)/4)^2+(1/4:ℚ)^2)/2 = 5/16 ∧
    ((1-(1:ℚ)/2)^2+(1/2:ℚ)^2)/2 = 1/4 := by norm_num

end GeoLean.Numerics.CoastalCascade
