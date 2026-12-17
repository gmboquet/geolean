import Mathlib.Tactic

namespace GeoLean.Numerics.BudgetRecovery

/-- Projection used by the inverse of a diagonal plus rank-one covariance.
The vector x is the diagonal-whitened residual, u the whitened loading. -/
theorem projection (x u proj n v : ℚ) (hv : 0 ≤ v) (hn : 0 ≤ n) :
    x - v*u*proj/(1+v*n) + v*u*(proj - v*n*proj/(1+v*n)) = x := by
  have h : 1+v*n ≠ 0 := by positivity
  field_simp
  <;> ring

theorem centered (p l : ℚ) :
    p*(l-(2*p-1)*l)^2+(1-p)*(-l-(2*p-1)*l)^2 =
      (1-(2*p-1)^2)*l^2 := by ring

theorem opposing :
    (2:ℚ)^2/4 ≤ 4 ∧ (-2:ℚ)^2/4 ≤ 4 ∧ (4:ℚ) < 2^2+(-2)^2 := by norm_num

theorem exchange (x y e h : ℚ) :
    (x+e-h)+(y+h)-(x+y) = e := by ring

theorem carbon (a l o n u v : ℚ) :
    (a+n-u-v)+(l+u)+(o+v)-(a+l+o) = n := by ring

theorem amount_fixed (k r : ℚ) : r*k+r*(1-k) = r := by ring

theorem memory (x y c : ℚ) (h : 0 < c) (g : y < x) :
    0 < c*(x-y) := mul_pos h (sub_pos.mpr g)

theorem recovery_separate (x y r t : ℚ) (hx : |x| ≤ r) (hy : t < |y|) :
    ¬ (|x| ≤ r ∧ |y| ≤ t) ∧ |x| ≤ r :=
  ⟨fun h => (not_le.mpr hy) h.2,hx⟩

end GeoLean.Numerics.BudgetRecovery
