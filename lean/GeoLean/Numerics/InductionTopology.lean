import Mathlib.Tactic

namespace GeoLean.Numerics.InductionTopology

theorem node_equation (g h a b r v : ℚ)
    (hv : v*(1+r*(g+h)) = r*(g*a+h*b)) :
    v = r*(g*(a-v)+h*(b-v)) := by linarith

theorem branch_ambiguity :
    (6:ℚ)-3 = 3 ∧ (6:ℚ)-4 = 2 ∧ (4:ℚ) = (6-4)+(6-4) ∧ (2:ℚ) < 5/2 ∧ (5:ℚ)/2 < 3 := by
  norm_num

theorem damping (g t x : ℚ) (hg : 0 ≤ g) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    x / (1 + t*g) ≤ x := by
  apply (div_le_iff₀ (by positivity : 0 < 1 + t*g)).2
  nlinarith [mul_nonneg hx (mul_nonneg ht hg)]

theorem common_sheet (a b z : ℚ) : a+b = (a+z)+(b-z) := by ring

end GeoLean.Numerics.InductionTopology
