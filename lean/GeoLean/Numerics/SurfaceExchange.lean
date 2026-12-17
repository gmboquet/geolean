import Mathlib.Tactic

namespace GeoLean.Numerics.SurfaceExchange

theorem signed_balance (n s t e : ℚ) :
    (n-t+e)+(s+t-e) = n+s := by ring

theorem mechanism_alias (k d a b r : ℚ) :
    k*d*(a+b) = k*d*((a+r)+(b-r)) := by ring

theorem independent_shear (w : ℚ) (h : w < 1/2) :
    1+w < 2-w := by linarith

theorem issue_before_release (t u d : ℚ) (h : 0 ≤ d) (g : u < t) :
    u < t+d := by linarith

theorem overlapping_region (held train : String) (e : held = train) :
    ¬ (held ≠ train) := by simp [e]

end GeoLean.Numerics.SurfaceExchange
