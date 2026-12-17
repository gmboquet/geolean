import Mathlib

/-! Reflection identities for a local Lax–Friedrichs numerical flux.
The reflected state reverses only the normal momentum. The same formulas
apply to a stationary wall in one dimension or to a normal projection of
a multidimensional balance law. -/
namespace GeoLean.Numerics.ReflectingNormalFlux

noncomputable def numerical (leftFlux rightFlux leftState rightState speed : ℝ) : ℝ :=
  (leftFlux + rightFlux - speed * (rightState - leftState)) / 2

/-- Even state coordinates with odd physical flux have no transport at
either reflecting boundary. This applies to mass, tangential momentum
and mechanical energy. -/
theorem zero_transport (flux state speed : ℝ) :
    numerical flux (-flux) state state speed = 0 ∧
      numerical (-flux) flux state state speed = 0 := by
  unfold numerical
  constructor <;> ring

/-- The normal momentum flux has equal physical contributions on the
two sides. The dissipative contribution changes with the wall orientation. -/
theorem right_normal_load (physical momentum speed : ℝ) :
    numerical physical physical momentum (-momentum) speed =
      physical + speed * momentum := by
  unfold numerical
  ring

theorem left_normal_load (physical momentum speed : ℝ) :
    numerical physical physical (-momentum) momentum speed =
      physical - speed * momentum := by
  unfold numerical
  ring

theorem mechanical_energy_even (h u v gravity : ℝ) :
    (h * ((-u) ^ 2 + v ^ 2) + gravity * h ^ 2) / 2 =
      (h * (u ^ 2 + v ^ 2) + gravity * h ^ 2) / 2 := by
  ring

theorem mechanical_flux_odd (h u v gravity : ℝ) :
    h * (-u) * (((-u) ^ 2 + v ^ 2) / 2 + gravity * h) =
      -(h * u * ((u ^ 2 + v ^ 2) / 2 + gravity * h)) := by
  ring

/-- The pressure-inclusive wall force vanishes in vacuum and is
proportional to the opening carrier, even with uncertain velocity. -/
theorem local_normal_load_bound {h u gravity speed normal : ℝ}
    (depthNonnegative : 0 ≤ h) (gravityNonnegative : 0 ≤ gravity)
    (speedNonnegative : 0 ≤ speed) (unitNormal : |normal| = 1) :
    |h * (u ^ 2 + normal * speed * u + gravity * h / 2)| ≤
      h * (u ^ 2 + speed * |u| + gravity * h / 2) := by
  have mixed : |normal * speed * u| = speed * |u| := by
    rw [abs_mul, abs_mul, unitNormal, abs_of_nonneg speedNonnegative, one_mul]
  have pressure : 0 ≤ gravity * h / 2 :=
    div_nonneg (mul_nonneg gravityNonnegative depthNonnegative) (by norm_num)
  rw [abs_mul, abs_of_nonneg depthNonnegative]
  apply mul_le_mul_of_nonneg_left _ depthNonnegative
  calc
    |u ^ 2 + normal * speed * u + gravity * h / 2| ≤
        |u ^ 2 + normal * speed * u| + |gravity * h / 2| := abs_add_le _ _
    _ ≤ (|u ^ 2| + |normal * speed * u|) + |gravity * h / 2| :=
      add_le_add_right (abs_add_le _ _) _
    _ = _ := by rw [abs_of_nonneg (sq_nonneg u), mixed, abs_of_nonneg pressure]

theorem dry_normal_load (u gravity speed normal : ℝ) :
    (0 : ℝ) * (u ^ 2 + normal * speed * u + gravity * 0 / 2) = 0 := by
  rw [zero_mul]

#print axioms zero_transport
#print axioms right_normal_load
#print axioms left_normal_load
#print axioms mechanical_energy_even
#print axioms mechanical_flux_odd
#print axioms local_normal_load_bound
#print axioms dry_normal_load

end GeoLean.Numerics.ReflectingNormalFlux
