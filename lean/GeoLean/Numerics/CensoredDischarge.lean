import Mathlib.Tactic

namespace GeoLean.Numerics.CensoredDischarge

/-- Linear aperture transport dominates a cubic law during compression. -/
theorem cubic (x : ℚ) (hl : 0 ≤ x) (hu : x ≤ 1) :
    x^3 ≤ x := by
  have h := mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hu)) (show 0 ≤ 1+x by linarith)
  linarith

theorem phases (u s g d supply released bound reacted vapor emitted : ℚ) :
    (u+g+supply+released-bound-reacted-vapor-emitted) +
      (s-released+bound)+vapor+(d+reacted)+emitted =
      u+s+g+d+supply := by ring

theorem censored (v c q limit : ℚ) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (h : v ≤ q) (b : c ≤ limit) : v*c ≤ q*limit :=
  mul_le_mul h b hc (le_trans hv h)

theorem accumulated (a b c r s t : ℚ) (x : a ≤ r) (y : b ≤ s) (z : c ≤ t) :
    a+b+c ≤ r+s+t := add_le_add (add_le_add x y) z

theorem common (a b c d : ℚ) :
    (a+d)+(b+d)+(c+d)=a+b+c+3*d := by ring

theorem counterexample :
    (1.08:ℚ) < 1.1 ∧ (0.79:ℚ) < 0.8 ∧ (2.59:ℚ) < 2.6 ∧
      (4.4:ℚ) < 1.08+0.79+2.59 := by norm_num

theorem endpoint (initial final leaked lo : ℚ)
    (h : initial=final+leaked) (hlo : lo ≤ final) : leaked ≤ initial-lo := by linarith

end GeoLean.Numerics.CensoredDischarge
