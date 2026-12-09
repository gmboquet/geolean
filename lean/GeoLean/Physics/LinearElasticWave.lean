import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-!
# One-dimensional linear elastic wave bridge

Local linear momentum balance and Hooke's constitutive law imply the 1-D
elastic wave equation when the modulus is spatially constant. Acceleration
is a supplied time derivative, while `deriv displacement` and its derivative
are spatial derivatives at a fixed time. Density, modulus, regularity and the
momentum law are explicit hypotheses. The result does not cover anisotropy,
attenuation, moving media, interfaces or a 3-D seismic survey.
-/

namespace GeoLean.Physics.LinearElasticWave

/-- A constant Hooke modulus commutes with the spatial derivative of strain.
This is the constitutive step needed to turn stress divergence into a second
spatial derivative of displacement. -/
theorem stress_gradient_of_hooke
    (modulus : ℝ) (displacement stress : ℝ → ℝ)
    (curvature x : ℝ)
    (hooke : ∀ y, stress y = modulus * deriv displacement y)
    (secondSpatialDerivative :
      HasDerivAt (deriv displacement) curvature x) :
    deriv stress x = modulus * curvature := by
  have hStress : HasDerivAt stress (modulus * curvature) x := by
    have hStressEq : stress = fun y => modulus * deriv displacement y :=
      funext hooke
    rw [hStressEq]
    exact secondSpatialDerivative.const_mul modulus
  exact hStress.deriv

/-- Local momentum balance plus constant-modulus Hooke closure yields the
pointwise 1-D wave equation `ρ u_tt = E u_xx`. -/
theorem wave_equation_of_momentum_and_hooke
    (density modulus : ℝ) (displacement stress : ℝ → ℝ)
    (acceleration curvature x : ℝ)
    (momentum : density * acceleration = deriv stress x)
    (hooke : ∀ y, stress y = modulus * deriv displacement y)
    (secondSpatialDerivative :
      HasDerivAt (deriv displacement) curvature x) :
    density * acceleration = modulus * curvature := by
  rw [stress_gradient_of_hooke modulus displacement stress curvature x
    hooke secondSpatialDerivative] at momentum
  exact momentum

/-- With nonzero density, the same equation has wave-speed-squared
coefficient `E / ρ`. Positive density and modulus are additional physical
premises when a positive real wave speed is required. -/
theorem acceleration_eq_modulus_over_density_times_curvature
    (density modulus : ℝ) (displacement stress : ℝ → ℝ)
    (acceleration curvature x : ℝ)
    (densityNonzero : density ≠ 0)
    (momentum : density * acceleration = deriv stress x)
    (hooke : ∀ y, stress y = modulus * deriv displacement y)
    (secondSpatialDerivative :
      HasDerivAt (deriv displacement) curvature x) :
    acceleration = (modulus / density) * curvature := by
  have hWave := wave_equation_of_momentum_and_hooke density modulus
    displacement stress acceleration curvature x momentum hooke
    secondSpatialDerivative
  have hDivide : acceleration = (modulus * curvature) / density := by
    apply (eq_div_iff densityNonzero).2
    nlinarith
  calc
    acceleration = (modulus * curvature) / density := hDivide
    _ = (modulus / density) * curvature := by ring

#print axioms stress_gradient_of_hooke
#print axioms wave_equation_of_momentum_and_hooke
#print axioms acceleration_eq_modulus_over_density_times_curvature

end GeoLean.Physics.LinearElasticWave
