import GeoLean.Dynamics.ThetisHydrostaticPressure
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Newtonian gravity in a radial hydrostatic column

The coordinate is radius measured outwards from an isolated point source.
The same field applies outside a spherical gravitating mass when the
exterior-field reduction is independently justified. The column's own
gravity, rotation and other loads are excluded. The parameter μ is G times
the central mass. Height and radius use the same length unit.

The constant-gravity comparator is the homogeneous, zero-anomaly
specialization of the Thetis column pressure. For the comparison the
gravity is frozen at the outer radius of the column.
-/

namespace GeoLean.Physics.NewtonianColumnGravity

open Set MeasureTheory
open GeoLean.Dynamics.ThetisHydrostaticPressure

noncomputable section

/-- Newton's point-mass force law and F = ma fix the radial acceleration
at a positive radius, independent of the positive test mass. -/
theorem acceleration_from_newton (mu mass radius force acceleration : ℝ)
    (massPositive : 0 < mass) (radiusPositive : 0 < radius)
    (motion : mass * acceleration = force)
    (gravity : force = -(mu * mass) / radius ^ 2) :
    acceleration = -(mu / radius ^ 2) := by
  apply mul_left_cancel₀ massPositive.ne'
  rw [motion, gravity]
  field_simp [radiusPositive.ne']

/-- The Newtonian potential has a derivative opposite to the acceleration. -/
theorem potential_derivative (mu r : ℝ) (positive : 0 < r) :
    HasDerivAt (fun s : ℝ => -mu / s) (mu / r ^ 2) r := by
  simpa using (hasDerivAt_const r (-mu)).fun_div (hasDerivAt_id r) positive.ne'

/-- For a homogeneous incompressible, stationary fluid on a finite radial
interval, integrate local pressure balance with the inverse-square force.
No boundary pressure or pressure formula is assumed. -/
theorem pressure_excess_from_gravity {inner outer mu density : ℝ} (pressure : ℝ → ℝ)
    (radiusPositive : 0 < inner) (ordered : inner ≤ outer)
    (regular : ContinuousOn pressure (Icc inner outer))
    (staticMomentum : ∀ r ∈ Ioo inner outer,
      HasDerivAt pressure (density * (-(mu / r ^ 2))) r) :
    pressure inner - pressure outer = density * mu * (outer - inner) / (inner * outer) := by
  have outerPos : 0 < outer := lt_of_lt_of_le radiusPositive ordered
  have radialPotential : ContinuousOn (fun r : ℝ => -mu / r) (Icc inner outer) :=
    continuousOn_const.div continuousOn_id (fun r hr => (lt_of_lt_of_le radiusPositive hr.1).ne')
  have derivative : ∀ r ∈ Ioo inner outer, HasDerivAt
      (fun s => pressure s + density * (-mu / s)) 0 r := by
    intro r hr
    have hp := staticMomentum r hr
    have hv := (potential_derivative mu r (radiusPositive.trans hr.1)).const_mul density
    apply (hp.fun_add hv).congr_deriv
    ring
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
    (regular.add (continuousOn_const.mul radialPotential)) derivative
    (continuous_const.intervalIntegrable inner outer)
  simp only [intervalIntegral.integral_zero] at integral
  change 0 = (pressure outer + density * (-mu / outer)) -
    (pressure inner + density * (-mu / inner)) at integral
  calc
    _ = density * (-mu / outer) - density * (-mu / inner) := by linarith
    _ = _ := by
      field_simp [radiusPositive.ne', outerPos.ne']
      ring

/-- At the outer-surface gravity, the relative underestimate of the
hydrostatic pressure excess is exactly thickness divided by outer radius.
The equality avoids division by the pressure excess and covers zero
thickness. The atmospheric pressure can be arbitrary. -/
theorem constant_gravity_pressure_defect {inner outer mu density : ℝ} (pressure : ℝ → ℝ)
    (radiusPositive : 0 < inner) (ordered : inner ≤ outer)
    (regular : ContinuousOn pressure (Icc inner outer))
    (staticMomentum : ∀ r ∈ Ioo inner outer,
      HasDerivAt pressure (density * (-(mu / r ^ 2))) r) :
    pressure inner - columnPressure density (mu / outer ^ 2) inner
      (fun _ => outer) (fun _ => 0) (fun _ => pressure outer) 0 =
      (outer - inner) / outer * (pressure inner - pressure outer) := by
  have excess := pressure_excess_from_gravity pressure radiusPositive ordered regular staticMomentum
  have outerPos : 0 < outer := lt_of_lt_of_le radiusPositive ordered
  unfold columnPressure
  simp only [mul_zero, add_zero]
  rw [show pressure inner - (pressure outer + density * (mu / outer ^ 2) * (outer - inner)) =
      (pressure inner - pressure outer) - density * (mu / outer ^ 2) * (outer - inner) by ring,
    excess]
  field_simp [radiusPositive.ne', outerPos.ne']

/-- Newton's force and motion laws determine the gravitational acceleration
of a freely released probe. Local static fluid momentum uses that same
acceleration. A thin-column assumption then gives a relative pressure
error budget for the constant-gravity approximation. -/
theorem constant_gravity_pressure_bound {inner outer mu density tolerance probeMass : ℝ}
    (pressure force gravityAcceleration : ℝ → ℝ) (probePositive : 0 < probeMass)
    (radiusPositive : 0 < inner) (ordered : inner ≤ outer)
    (massNonnegative : 0 ≤ mu) (densityNonnegative : 0 ≤ density)
    (thin : outer - inner ≤ tolerance * outer)
    (regular : ContinuousOn pressure (Icc inner outer))
    (motion : ∀ r ∈ Ioo inner outer, probeMass * gravityAcceleration r = force r)
    (newtonGravity : ∀ r ∈ Ioo inner outer, force r = -(mu * probeMass) / r ^ 2)
    (staticFluid : ∀ r ∈ Ioo inner outer,
      HasDerivAt pressure (density * gravityAcceleration r) r) :
    let error := pressure inner - columnPressure density (mu / outer ^ 2) inner
      (fun _ => outer) (fun _ => 0) (fun _ => pressure outer) 0
    0 ≤ error ∧ error ≤ tolerance * (pressure inner - pressure outer) := by
  have staticMomentum : ∀ r ∈ Ioo inner outer,
      HasDerivAt pressure (density * (-(mu / r ^ 2))) r := by
    intro r hr
    have acceleration := acceleration_from_newton mu probeMass r (force r)
      (gravityAcceleration r) probePositive (radiusPositive.trans hr.1) (motion r hr) (newtonGravity r hr)
    rw [← acceleration]
    exact staticFluid r hr
  dsimp only
  rw [constant_gravity_pressure_defect pressure radiusPositive ordered regular staticMomentum]
  have outerPos : 0 < outer := lt_of_lt_of_le radiusPositive ordered
  have excess : 0 ≤ pressure inner - pressure outer := by
    rw [pressure_excess_from_gravity pressure radiusPositive ordered regular staticMomentum]
    exact div_nonneg (mul_nonneg (mul_nonneg densityNonnegative massNonnegative) (sub_nonneg.mpr ordered))
      (mul_pos radiusPositive outerPos).le
  exact ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr ordered) outerPos.le) excess,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ outerPos).2 thin) excess⟩

end

#print axioms acceleration_from_newton
#print axioms potential_derivative
#print axioms pressure_excess_from_gravity
#print axioms constant_gravity_pressure_defect
#print axioms constant_gravity_pressure_bound

end GeoLean.Physics.NewtonianColumnGravity
