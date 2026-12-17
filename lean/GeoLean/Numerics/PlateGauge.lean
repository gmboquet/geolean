import Mathlib.Tactic

namespace GeoLean.Numerics.PlateGauge

/-- Zonal rotations preserve all pairwise dot products, including
strike and great-circle distance. The vertical coordinate is unchanged. -/
theorem spin_invariant {c s : ℚ} (h : c*c + s*s = 1)
    (x y z a b d : ℚ) :
    (c*x - s*y)*(c*a - s*b) + (s*x + c*y)*(s*a + c*b) + z*d =
      x*a + y*b + z*d := by
  linear_combination (x*a + y*b) * h

/-- Squared norm of a centered axial dipole at a unit site. -/
theorem field_norm {x y z : ℚ} (h : x*x + y*y + z*z = 1) :
    (-3*z*x)^2 + (-3*z*y)^2 + (1-3*z*z)^2 = 1 + 3*z*z := by
  linear_combination (9*z*z) * h

/-- A horizontal site can move along a latitude circle without
changing the axial dipole in its co-rotating frame. -/
theorem dipole_rotation (c s x y z : ℚ) :
    c*(-3*z*x) - s*(-3*z*y) = -3*z*(c*x-s*y) ∧
    s*(-3*z*x) + c*(-3*z*y) = -3*z*(s*x+c*y) := by
  constructor <;> ring

theorem tangent_rotation (t : ℚ) :
    ((1-t^2)/(1+t^2))^2 + (2*t/(1+t^2))^2 = 1 := by
  have h : 0 < 1 + t^2 := by positivity
  field_simp [ne_of_gt h]
  <;> ring

/-- The two relative poses move through the margin threshold between
registered slices. Neither equality gives an event time within that span. -/
theorem approach :
    (3/5 : ℚ)*(-12/25) + 4/5*(16/25) = 28/125 ∧
    (16/25 : ℚ) - 28/125 = 52/125 ∧
    (28/125 : ℚ) < 3/5 ∧ (3/5 : ℚ) < 16/25 := by norm_num

theorem ribbon_possible :
    (3/5 : ℚ)*(-4/13) + 4/5*(48/65) < 3/5 ∧
    (3/5 : ℚ)*(28/125) + 4/5*(96/125) > 3/5 := by norm_num

theorem posterior_tie {a b : ℚ} (hab : a = b) (ha : 0 < a) :
    a / (a+b) = 1/2 := by
  subst b
  rw [div_eq_iff (by linarith : a+a ≠ 0)]
  ring

end GeoLean.Numerics.PlateGauge
