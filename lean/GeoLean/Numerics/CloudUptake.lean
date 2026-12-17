import Mathlib.Tactic

namespace GeoLean.Numerics.CloudUptake

/-- Eliminating the deep endpoint in a two-layer implicit step. -/
theorem series_transfer (d k t y : ℚ) (hd : 0 < d) (hk : 0 < k) :
    k*(t-(y+(d*k/(d+k))*(t-y)/d)) = (d*k/(d+k))*(t-y) := by
  have hn : d+k ≠ 0 := by positivity
  field_simp
  <;> ring

theorem surface_balance (m l z f x y : ℚ) (h : 0 < m+l+z) :
    let t := (f+m*x+z*y)/(m+l+z)
    f-l*t = m*(t-x)+z*(t-y) := by
  dsimp
  have hn := h.ne'
  field_simp
  <;> ring

theorem partition (m d t x u y n w : ℚ)
    (s : n = m*(t-x)+w) (deep : d*(u-y) = w) :
    n = m*(t-x)+d*(u-y) := by rw [deep,s]

theorem alias (m l z x f : ℚ) :
    f/(m+(l+x)+(z-x)) = f/(m+l+z) := by
  rw [show m+(l+x)+(z-x) = m+l+z by ring]

theorem heat_difference (t l z f : ℚ) :
    (f-l*t)-(f-z*t) = (z-l)*t := by ring

theorem distinguish (a b e r : ℚ) (gap : 2*e < b-a) (x : |r-a| ≤ e) :
    ¬ |r-b| ≤ e := by
  intro y
  obtain ⟨_,h⟩ := abs_le.mp x
  obtain ⟨g,_⟩ := abs_le.mp y
  linarith

theorem equal_support (p l : ℚ) (hl : 0 < l) :
    p*l/(p*l+(1-p)*l) = p := by
  rw [show p*l+(1-p)*l = l by ring, mul_div_cancel_right₀ _ hl.ne']

end GeoLean.Numerics.CloudUptake
