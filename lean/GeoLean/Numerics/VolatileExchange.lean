import Mathlib.Tactic

namespace GeoLean.Numerics.VolatileExchange

theorem total (s c m k a b d u h e : ℚ) :
    (s+a-b+e)+(c+b-d+u-e)+(m+d-u-h)+(k+h) = s+c+m+k+a := by ring

theorem net (d u k : ℚ) : (d+k)-(u+k)=d-u := by ring

theorem tracer (d u k x y : ℚ) :
    (d+k)*x-(u+k)*y = d*x-u*y+k*(x-y) := by ring

theorem fixed_endmembers (d u x y g h : ℚ) (hne : x ≠ y)
    (he : (d+g)*x-(u+g)*y=(d+h)*x-(u+h)*y) : g=h := by
  have hs : (g-h)*(x-y)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hne))

theorem no_contrast (d u a b x : ℚ) :
    (d+a)*x-(u+a)*x=(d+b)*x-(u+b)*x := by ring

theorem retained (k : ℚ) :
    (1.18+0.22*k ≤ 1.8 ∧ 1.7 ≤ 1.32+0.28*k) ↔ 19/14 ≤ k ∧ k ≤ 31/11 := by
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem drawdown (m r f : ℚ) (hm : 0 ≤ m) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hf : 0 ≤ f) (hv : f ≤ 1) : 0 ≤ m-m*r*f := by
  have h₁ := mul_le_mul_of_nonneg_left hu hm
  have h₂ := mul_le_mul_of_nonneg_left hv (mul_nonneg hm hr)
  linarith

end GeoLean.Numerics.VolatileExchange
