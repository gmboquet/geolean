import Mathlib.Tactic

namespace GeoLean.Numerics.FloeOpening

/-- Translating two strips removes one lead and adds one overlap. -/
theorem coverage (l g w : ℚ) :
    (2*l-2*g)*w+g*w+g*w = 2*l*w := by ring

theorem volume (l g w h : ℚ) :
    (2*l-2*g)*w*h+g*w*(2*h) = 2*l*w*h := by ring

theorem ridge_momentum (m x y u : ℚ) (mid : 2*u=x+y) :
    m*x+m*y=2*m*u := by
  calc
    _ = m*(x+y) := by ring
    _ = m*(2*u) := by rw [mid]
    _ = _ := by ring

theorem ridge_loss (m x y : ℚ) :
    m*x^2/2+m*y^2/2-2*m*((x+y)/2)^2/2 = m*(x-y)^2/4 := by ring

theorem no_gain (m x y : ℚ) (hm : 0 ≤ m) :
    0 ≤ m*(x-y)^2/4 := by positivity

theorem momentum (a b t p q : ℚ) :
    (a+p+t)+(b+q-t)-(a+b) = p+q := by ring

theorem drift_ambiguity (x y t : ℚ) :
    ((x+t)+(y-t))/2=(x+y)/2 ∧ (y-t)-(x+t)=y-x-2*t :=
  ⟨by ring,by ring⟩

theorem second_kick (l w s a b : ℚ) (hw : 0 < w) (hs : 0 < s) (h : a < b) :
    0 < s*((2*l-a)*w)-s*((2*l-b)*w) := by
  have hp := mul_pos (mul_pos hs (sub_pos.mpr h)) hw
  linarith

theorem example_separation :
    ((1:ℚ)+3)/2=(1/2+7/2)/2 ∧ (3:ℚ)-1=2 ∧ (7/2:ℚ)-1/2=3 :=
  ⟨by norm_num,by norm_num,by norm_num⟩

end GeoLean.Numerics.FloeOpening
