import Mathlib.Tactic

namespace GeoLean.Numerics.MagneticWindows

theorem shared_observation (a b y e : ℚ) :
    (b-(y+e))^2-(a-(y+e))^2 = ((b-y)^2-(a-y)^2)+2*e*(a-b) := by ring

theorem clean (a b k : ℚ) (hk : k < 1) :
    ((a+k*b)-k*(a+b))/(1-k)=a := by
  have hn : 1-k ≠ 0 := by linarith
  field_simp
  <;> ring

theorem masked (w : ℚ) : w*(1/2)/(w*(1/2)+(1-w)*(1/2))=w := by
  rw [show w*(1/2)+(1-w)*(1/2)=1/2 by ring]
  ring

theorem lead (issue a b required : ℚ) (h : required ≤ a-issue) (e : a < b) :
    required < b-issue := by linarith

theorem incompatible_gains :
    ((3/4:ℚ)-1)^2 < (1/4-1)^2 ∧ (1/4:ℚ)^2 < (3/4)^2 := by norm_num

theorem antipodes (x y z : ℚ) (h : 0 < x*x+y*y+z*z) :
    x*(-x)+y*(-y)+z*(-z) < 0 := by linarith

end GeoLean.Numerics.MagneticWindows
