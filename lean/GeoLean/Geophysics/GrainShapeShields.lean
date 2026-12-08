import Mathlib

/-!
# Grain-force threshold in a source-defined bed-load model

*Nature* (2023), DOI 10.1038/s41586-022-05564-6, physical PDF p. 9,
Eqs. (5)–(7). The source assumes one spherical grain at the threshold of
motion on a sloping bed, a bulk static-friction closure, fluid drag and lift
coefficients, and `u⋆² = τ/ρ`. Those empirical and geometric premises are
shown explicitly. This file does not prove particle-scale hydrodynamics,
parameter values, observed entrainment rates, or the whole paper.
-/

namespace GeoLean.Geophysics.GrainShapeShields

/-- Source Eq. (5) follows from stationary Newton balance and the stated
bulk friction closure. `slopeSine` and `slopeCosine` come from a declared bed
angle; their trigonometric relation is not needed for this step. -/
theorem threshold_balance_of_stationary_newton
    (mass acceleration netForce drag weight buoyancy lift friction
      staticFriction slopeSine slopeCosine : ℝ)
    (newton : netForce = mass * acceleration)
    (stationary : acceleration = 0)
    (forceComponents :
      netForce = drag + (weight - buoyancy) * slopeSine - friction)
    (frictionClosure :
      friction = staticFriction *
        ((weight - buoyancy) * slopeCosine - lift)) :
    drag + (weight - buoyancy) * slopeSine =
      staticFriction * ((weight - buoyancy) * slopeCosine - lift) := by
  have zeroForce : netForce = 0 := by simpa [stationary] using newton
  calc
    drag + (weight - buoyancy) * slopeSine = friction := by
      linarith [zeroForce, forceComponents]
    _ = _ := frictionClosure

/-- Rearranging source Eq. (5) isolates the combined drag-plus-lift term. -/
theorem combined_fluid_force_at_threshold
    (drag weight buoyancy lift staticFriction slopeSine slopeCosine : ℝ)
    (threshold : drag + (weight - buoyancy) * slopeSine =
      staticFriction * ((weight - buoyancy) * slopeCosine - lift)) :
    drag + staticFriction * lift =
      (weight - buoyancy) *
        (staticFriction * slopeCosine - slopeSine) := by
  nlinarith [threshold]

noncomputable def sphereArea (diameter : ℝ) : ℝ := Real.pi * diameter ^ 2 / 4
noncomputable def sphereVolume (diameter : ℝ) : ℝ := Real.pi * diameter ^ 3 / 6

/-- Source Eq. (6a): the density cancels on substituting the stated
bed-shear-stress relation `ρ u⋆² = τ`. -/
theorem drag_stress_substitution
    (fluidDensity dragCoefficient shearVelocity area stress : ℝ)
    (stressLaw : fluidDensity * shearVelocity ^ 2 = stress) :
    fluidDensity * dragCoefficient * shearVelocity ^ 2 * area / 2 =
      dragCoefficient * stress * area / 2 := by
  calc
    fluidDensity * dragCoefficient * shearVelocity ^ 2 * area / 2 =
        (fluidDensity * shearVelocity ^ 2) * dragCoefficient * area / 2 := by ring
    _ = dragCoefficient * stress * area / 2 := by rw [stressLaw]; ring

/-- The same substitution in source Eq. (6b) applies to lift. -/
theorem lift_stress_substitution
    (fluidDensity liftCoefficient shearVelocity area stress : ℝ)
    (stressLaw : fluidDensity * shearVelocity ^ 2 = stress) :
    fluidDensity * liftCoefficient * shearVelocity ^ 2 * area / 2 =
      liftCoefficient * stress * area / 2 :=
  drag_stress_substitution fluidDensity liftCoefficient shearVelocity area
    stress stressLaw

/-- Eq. (7) before rewriting the bed-angle term with `tan θ`: the source's
three-quarter factor follows from spherical `V/A = 2d/3`. -/
theorem sphere_force_balance_to_complete_shields
    (dragCoefficient liftCoefficient staticFriction stress solidDensity
      fluidDensity gravity diameter slopeSine slopeCosine : ℝ)
    (nonzeroDiameter : diameter ≠ 0)
    (balance :
      (dragCoefficient + staticFriction * liftCoefficient) * stress *
          sphereArea diameter / 2 =
        (solidDensity - fluidDensity) * gravity * sphereVolume diameter *
          (staticFriction * slopeCosine - slopeSine)) :
    3 * (dragCoefficient + staticFriction * liftCoefficient) * stress =
      4 * (solidDensity - fluidDensity) * gravity * diameter *
        (staticFriction * slopeCosine - slopeSine) := by
  unfold sphereArea sphereVolume at balance
  have nonzeroFactor : Real.pi * diameter ^ 2 ≠ 0 := by
    exact mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 nonzeroDiameter)
  have scaled := congrArg (fun value : ℝ => 24 * value) balance
  have common : (Real.pi * diameter ^ 2) *
      (3 * (dragCoefficient + staticFriction * liftCoefficient) * stress) =
      (Real.pi * diameter ^ 2) *
        (4 * (solidDensity - fluidDensity) * gravity * diameter *
          (staticFriction * slopeCosine - slopeSine)) := by
    nlinarith [scaled]
  exact (mul_left_cancel₀ nonzeroFactor) common

/-- Source Eq. (7) uses this trigonometric rewrite; the cosine cannot vanish. -/
theorem slope_cosine_tangent_identity
    (staticFriction angle : ℝ) (nonzeroCosine : Real.cos angle ≠ 0) :
    Real.cos angle * (staticFriction - Real.tan angle) =
      staticFriction * Real.cos angle - Real.sin angle := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp

/-- The printed complete Shields number equals one at the source's
threshold under its explicit spherical, friction and nonzero-denominator
premises. This is an exact identity, not a prediction of entrainment data. -/
theorem complete_shields_eq_one_at_threshold
    (dragCoefficient liftCoefficient staticFriction stress solidDensity
      fluidDensity gravity diameter angle : ℝ)
    (nonzeroCosine : Real.cos angle ≠ 0)
    (nonzeroDenominator :
      4 * (solidDensity - fluidDensity) * gravity * diameter *
        Real.cos angle * (staticFriction - Real.tan angle) ≠ 0)
    (reducedBalance :
      3 * (dragCoefficient + staticFriction * liftCoefficient) * stress =
        4 * (solidDensity - fluidDensity) * gravity * diameter *
          (staticFriction * Real.cos angle - Real.sin angle)) :
    (3 * (dragCoefficient + staticFriction * liftCoefficient) * stress) /
      (4 * (solidDensity - fluidDensity) * gravity * diameter *
        Real.cos angle * (staticFriction - Real.tan angle)) = 1 := by
  have htrig := slope_cosine_tangent_identity staticFriction angle nonzeroCosine
  have numeratorEqualsDenominator :
      3 * (dragCoefficient + staticFriction * liftCoefficient) * stress =
        4 * (solidDensity - fluidDensity) * gravity * diameter *
          Real.cos angle * (staticFriction - Real.tan angle) := by
    calc
      _ = 4 * (solidDensity - fluidDensity) * gravity * diameter *
            (staticFriction * Real.cos angle - Real.sin angle) := reducedBalance
      _ = _ := by rw [← htrig]; ring
  rw [numeratorEqualsDenominator]
  exact div_self nonzeroDenominator

#print axioms threshold_balance_of_stationary_newton
#print axioms combined_fluid_force_at_threshold
#print axioms drag_stress_substitution
#print axioms lift_stress_substitution
#print axioms sphere_force_balance_to_complete_shields
#print axioms slope_cosine_tangent_identity
#print axioms complete_shields_eq_one_at_threshold

end GeoLean.Geophysics.GrainShapeShields
