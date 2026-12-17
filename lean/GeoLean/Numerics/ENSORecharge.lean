import Mathlib.Tactic

namespace GeoLean.Numerics.ENSORecharge

def update (t h s k u e : ℚ) : ℚ := (t*h+s-k*u)/(t+1+k*e)

theorem heat_balance (t h s k u e : ℚ) (ht : 0 < t) (hk : 0 < k) (he : 0 < e) :
    t*(update t h s k u e-h)+update t h s k u e+k*(u+e*update t h s k u e) = s := by
  have hn : t+1+k*e ≠ 0 := by positivity
  unfold update
  field_simp
  <;> ring

theorem eliminate (t k e r h n prev nextHeat nextN : ℚ)
    (openIndex : n = r*prev+e*h)
    (heat : (t+1)*nextHeat = t*h-k*nextN)
    (closeIndex : nextN = r*n+e*nextHeat) :
    (t+1+k*e)*nextN = (t+(t+1)*r)*n-t*r*prev := by
  linear_combination e * heat + (t+1) * closeIndex - t * openIndex

def energy (a b x y : ℚ) : ℚ := x^2-a*x*y+b*y^2

theorem decay (a b x y : ℚ) :
    energy a b (a*x-b*y) x = b*energy a b x y := by
  unfold energy
  ring

theorem lower (a b x y : ℚ) :
    (4*b-a^2)*x^2 ≤ 4*b*energy a b x y := by
  unfold energy
  nlinarith only [sq_nonneg (a*x-2*b*y)]

theorem bound_step (a b x y cap : ℚ) (hb : 0 ≤ b) (hle : b ≤ 1)
    (hc : 0 ≤ cap) (bound : energy a b x y ≤ cap) :
    energy a b (a*x-b*y) x ≤ cap := by
  rw [decay]
  exact (mul_le_mul_of_nonneg_left bound hb).trans (by nlinarith)

theorem separated (x r : ℚ) (hx : |x| ≤ 405/1000) (hr : |r| ≤ 9/100) :
    |x+r| < 1/2 := by
  exact lt_of_le_of_lt (abs_add_le x r) (by linarith)

theorem ambiguity (east central r : ℚ) (h : |east-central| ≤ 2*r) :
    east-r ≤ (east+central)/2 ∧ (east+central)/2 ≤ east+r ∧
    central-r ≤ (east+central)/2 ∧ (east+central)/2 ≤ central+r := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor
  · linarith
  · constructor
    · linarith
    · constructor <;> linarith

end GeoLean.Numerics.ENSORecharge
