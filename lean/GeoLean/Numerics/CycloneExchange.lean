import Mathlib.Tactic

namespace GeoLean.Numerics.CycloneExchange

theorem slab (d a b c u v : ℚ)
    (h : d*(a-b) = u) (k : d*(b-c) = v) : d*(a-c) = u+v := by
  rw [← h, ← k]
  ring

theorem rapid_threshold :
    (4:ℚ)*(6/4+(6-6/4)/4) < 15 ∧
    15 ≤ (4:ℚ)*(6/2+(6-6/2)/2) ∧
    (4:ℚ)*(4/2+(4-4/2)/2) < 15 := by norm_num

theorem survivor_bias (a b : ℚ) (h : a < b) :
    a < (a+b)/2 := by linarith

end GeoLean.Numerics.CycloneExchange
