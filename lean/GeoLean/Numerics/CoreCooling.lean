import Mathlib.Tactic

namespace GeoLean.Numerics.CoreCooling

theorem heat (c l t f h q : ℚ) (hc : 0 < c) :
    c*(t-(t-(q-l*h)/c))+l*((f+h)-f)=q := by
  field_simp
  <;> ring

theorem telescopes (c l t u v d f : ℚ) :
    (c*(t-u)+l*d)+(c*(u-v)+l*f)=c*(t-v)+l*(d+f) := by ring

theorem partition (x s k h : ℚ) :
    (x-k*h)+(s+k*h)=x+s := by ring

theorem identifiability (a b c d r k q : ℚ) (h : a+b=c+d) :
    r-k*(a+b)+q = r-k*(c+d)+q := by rw [h]

theorem latent_delay :
    (12:ℚ)-8+4*(1/2)=6 ∧ (12:ℚ)-7+4*(1/4)=6 ∧ (7:ℚ) < 8 := by norm_num

theorem admissible_growth (l c a h : ℚ) (hc : 0 < c) (hl : 0 < l)
    (hh : h ≤ c*a/l) : l*h/c ≤ a := by
  rw [div_le_iff₀ hc]
  have hx := (le_div_iff₀ hl).mp hh
  linarith

end GeoLean.Numerics.CoreCooling
