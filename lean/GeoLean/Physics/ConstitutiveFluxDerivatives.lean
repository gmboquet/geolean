import GeoLean.Physics.ConstitutiveClosureChains
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Fick and Fourier laws on a line

At a fixed time, a constitutive law relates flux to the spatial gradient of
concentration or temperature. Local conservation uses the spatial derivative
of this flux. Differentiating the constitutive law contributes an additional
term wherever the material coefficient varies. The balance laws supply the
local time rates. A nonnegative coefficient is a separate material condition
for transport down the gradient.
-/

namespace GeoLean.Physics.ConstitutiveFluxDerivatives

open Filter
open scoped Topology
open GeoLean.Physics.ConstitutiveClosureChains

/-- Near an interior point, the profile has a spatial derivative and the
flux equals the negative material coefficient times that derivative. -/
def LocalGradientFlux (profile coefficient flux : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∃ slope : ℝ,
    HasDerivAt profile slope y ∧ flux y = -(coefficient y * slope)

/-- The product rule supplies the derivative of the physical flux, including
the coefficient-gradient term in a heterogeneous medium. -/
theorem flux_derivative_of_gradient_law
    {profile coefficient flux : ℝ → ℝ} {x coefficientSlope curvature : ℝ}
    (closure : LocalGradientFlux profile coefficient flux x)
    (materialDerivative : HasDerivAt coefficient coefficientSlope x)
    (secondSpatialDerivative : HasDerivAt (deriv profile) curvature x) :
    HasDerivAt flux
      (-(coefficientSlope * deriv profile x + coefficient x * curvature)) x := by
  apply (materialDerivative.fun_mul secondSpatialDerivative).fun_neg.congr_of_eventuallyEq
  filter_upwards [closure] with y hy
  obtain ⟨slope, derivative, constitutiveLaw⟩ := hy
  simpa only [derivative.deriv] using constitutiveLaw

/-- Source-free mass conservation and a local Fick law with variable
diffusivity yield the full divergence-form expansion. -/
theorem diffusion_of_variable_fick
    {concentration diffusivity massFlux : ℝ → ℝ}
    {x storageRate diffusivitySlope curvature : ℝ}
    (mass : storageRate + deriv massFlux x = 0)
    (fick : LocalGradientFlux concentration diffusivity massFlux x)
    (materialDerivative : HasDerivAt diffusivity diffusivitySlope x)
    (curvatureLaw : HasDerivAt (deriv concentration) curvature x) :
    storageRate = diffusivitySlope * deriv concentration x + diffusivity x * curvature := by
  rw [(flux_derivative_of_gradient_law fick materialDerivative curvatureLaw).deriv] at mass
  linarith

/-- Local energy conservation, caloric storage and a Fourier law with
variable thermal conductivity yield the sourced heat balance. -/
theorem heat_of_variable_fourier
    {temperature conductivity heatFlux : ℝ → ℝ}
    {x energyRate source heatCapacity temperatureRate conductivitySlope curvature : ℝ}
    (energy : energyRate + deriv heatFlux x = source)
    (storage : energyRate = heatCapacity * temperatureRate)
    (fourier : LocalGradientFlux temperature conductivity heatFlux x)
    (materialDerivative : HasDerivAt conductivity conductivitySlope x)
    (curvatureLaw : HasDerivAt (deriv temperature) curvature x) :
    heatCapacity * temperatureRate =
      conductivitySlope * deriv temperature x + conductivity x * curvature + source := by
  rw [(flux_derivative_of_gradient_law fourier materialDerivative curvatureLaw).deriv] at energy
  linarith

/-- A constant coefficient gives precisely the scalar flux-divergence
premise used in the local balance chains. -/
theorem flux_derivative_of_constant_gradient_law
    {profile flux : ℝ → ℝ} {coefficient x curvature : ℝ}
    (closure : LocalGradientFlux profile (fun _ => coefficient) flux x)
    (curvatureLaw : HasDerivAt (deriv profile) curvature x) :
    deriv flux x = -coefficient * curvature := by
  simpa only [zero_mul, zero_add, neg_mul] using
    (flux_derivative_of_gradient_law closure (hasDerivAt_const x coefficient) curvatureLaw).deriv

/-- Fick's flux law supplies the divergence premise of the constant
diffusivity equation. -/
theorem diffusion_of_constant_fick
    {concentration massFlux : ℝ → ℝ} {x storageRate diffusivity curvature : ℝ}
    (mass : storageRate + deriv massFlux x = 0)
    (fick : LocalGradientFlux concentration (fun _ => diffusivity) massFlux x)
    (curvatureLaw : HasDerivAt (deriv concentration) curvature x) :
    storageRate = diffusivity * curvature :=
  diffusion_from_mass_and_fick _ _ _ _ mass (flux_derivative_of_constant_gradient_law fick curvatureLaw)

/-- Fourier's flux law supplies the divergence premise of the constant
conductivity heat equation, retaining heat capacity and volumetric source. -/
theorem heat_of_constant_fourier
    {temperature heatFlux : ℝ → ℝ}
    {x energyRate source heatCapacity temperatureRate conductivity curvature : ℝ}
    (energy : energyRate + deriv heatFlux x = source)
    (storage : energyRate = heatCapacity * temperatureRate)
    (fourier : LocalGradientFlux temperature (fun _ => conductivity) heatFlux x)
    (curvatureLaw : HasDerivAt (deriv temperature) curvature x) :
    heatCapacity * temperatureRate = conductivity * curvature + source :=
  heat_from_energy_and_fourier _ _ _ _ _ _ _ energy storage
    (flux_derivative_of_constant_gradient_law fourier curvatureLaw)

/-- At a space-time point, a differentiable concentration with local mass
continuity evolves according to the variable-coefficient diffusion equation. -/
theorem concentration_evolution
    (concentration : ℝ → ℝ → ℝ) (diffusivity flux : ℝ → ℝ) (t x : ℝ)
    (timeRegular : DifferentiableAt ℝ (fun τ => concentration τ x) t)
    (mass : deriv (fun τ => concentration τ x) t + deriv flux x = 0)
    (fick : LocalGradientFlux (concentration t) diffusivity flux x)
    (materialRegular : DifferentiableAt ℝ diffusivity x)
    (spatialRegular : DifferentiableAt ℝ (deriv (concentration t)) x) :
    HasDerivAt (fun τ => concentration τ x)
      (deriv diffusivity x * deriv (concentration t) x +
        diffusivity x * deriv (deriv (concentration t)) x) t := by
  rw [← diffusion_of_variable_fick mass fick materialRegular.hasDerivAt spatialRegular.hasDerivAt]
  exact timeRegular.hasDerivAt

/-- Volumetric caloric storage at positive heat capacity gives the actual
time derivative of temperature in a fixed, stationary conductive medium. -/
theorem temperature_evolution
    (temperature : ℝ → ℝ → ℝ) (conductivity flux : ℝ → ℝ) (t x : ℝ)
    (energyRate heatSource heatCapacity : ℝ) (capacityPositive : 0 < heatCapacity)
    (timeRegular : DifferentiableAt ℝ (fun τ => temperature τ x) t)
    (energy : energyRate + deriv flux x = heatSource)
    (storage : energyRate = heatCapacity * deriv (fun τ => temperature τ x) t)
    (fourier : LocalGradientFlux (temperature t) conductivity flux x)
    (materialRegular : DifferentiableAt ℝ conductivity x)
    (spatialRegular : DifferentiableAt ℝ (deriv (temperature t)) x) :
    HasDerivAt (fun τ => temperature τ x)
      ((deriv conductivity x * deriv (temperature t) x +
        conductivity x * deriv (deriv (temperature t)) x + heatSource) / heatCapacity) t := by
  apply timeRegular.hasDerivAt.congr_deriv
  apply (eq_div_iff capacityPositive.ne').2
  rw [mul_comm]
  exact heat_of_variable_fourier energy storage fourier materialRegular.hasDerivAt spatialRegular.hasDerivAt

#print axioms concentration_evolution
#print axioms temperature_evolution
#print axioms flux_derivative_of_gradient_law
#print axioms diffusion_of_variable_fick
#print axioms heat_of_variable_fourier
#print axioms flux_derivative_of_constant_gradient_law
#print axioms diffusion_of_constant_fick
#print axioms heat_of_constant_fourier

end GeoLean.Physics.ConstitutiveFluxDerivatives
