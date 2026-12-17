import Mathlib.Tactic

namespace GeoLean.Numerics.ReferenceExchange

theorem contrast (a b c d u v : ℚ) :
    (a^2+b^2+u)+(c^2+d^2+v)-2*(a*c+b*d) =
      (a-c)^2+(b-d)^2+u+v := by ring

theorem shared_datum :
    (1:ℚ)^2 > 2^2 * (1/16+1/16) ∧
    (1:ℚ)^2 ≤ 2^2 * (1/16+1/16+2) := by norm_num

theorem remainder (i w di dw : ℚ) :
    (i+di)*(w+dw)-i*w = i*dw + w*di + di*dw := by ring

theorem exchange (a o c e t : ℚ) :
    a+(o-t)+(c+t)+e = a+o+c+e := by ring

theorem self_closure (measured a o e : ℚ) :
    measured-(a+o+(measured-a-o-e)+e) = 0 := by ring

theorem discriminator (t r x y : ℚ) (h : |x-y| ≤ r) (g : |x+t-y| ≤ r) :
    |t| ≤ 2*r := by
  rw [abs_le] at h g ⊢
  constructor <;> linarith

end GeoLean.Numerics.ReferenceExchange
