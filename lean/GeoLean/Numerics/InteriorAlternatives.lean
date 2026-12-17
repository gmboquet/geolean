import Mathlib.Tactic

namespace GeoLean.Numerics.InteriorAlternatives

/-- The affine branches share compressibility, with a volume collapse d. -/
theorem gap (a b d boundary p : ℚ) :
    (d*boundary+(a-d)*p-b*p^2/2)-(a*p-b*p^2/2)=d*(boundary-p) := by ring

theorem work (b p : ℚ) (h : 0 < b) :
    (b*p)^2/(2*b) = b*p^2/2 := by
  field_simp
  <;> ring

theorem impedance (m v z : ℚ) (hm : 0 < m) (hv : 0 < v) (hz : 0 < z) :
    (v/(m/z^2))*(m/v) = z^2 := by
  field_simp

theorem speed (m v z : ℚ) (hm : 0 < m) (hv : 0 < v) (hz : 0 < z) :
    (z*v/m)^2 = (v/(m/z^2))/(m/v) := by
  field_simp
  <;> ring

/-- Project the residual onto an edge of the travel-time/amplitude box. -/
theorem correlated (x y r : ℚ) :
    x^2-2*r*x*y+y^2=(x-r*y)^2+(1-r^2)*y^2 := by ring

theorem thermal_alias :
    (6:ℚ)+(320-300)/40-2=6+2*(1/2)*(1-1/2)-2 ∧
      (9:ℚ)*4/(2*(9/2))=4 := by norm_num

theorem shared_probe (x y z r s : ℚ)
    (hx : |z-x| ≤ r) (hy : |z-y| ≤ s) : |x-y| ≤ r+s := by
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

end GeoLean.Numerics.InteriorAlternatives
