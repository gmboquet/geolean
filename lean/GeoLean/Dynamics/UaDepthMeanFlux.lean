import GeoLean.Continuum.DepthAverage

/-!
# Úa column-integrated horizontal mass flux

Úa Compendium v2019b, printed page 5, Section 1.4. Each component of the
flux in Eqs. (1.16)–(1.17) is the depth integral of density times the
corresponding horizontal velocity. Density is uniform through the column
but can vary horizontally. The shared depth average gives an equivalent
flux formula for depth-dependent velocity, including its derivative.
-/

namespace GeoLean.Dynamics.UaDepthMeanFlux

open Filter GeoLean.Continuum.DepthAverage
open scoped Topology

/-- For one horizontal component of velocity in a wet column, move its
depth-uniform density out of the integral and express the result using
the shared depth average. -/
theorem integral_mass_flux_eq_depth_mean
    {bed surface : ℝ} (hwet : bed < surface) (density : ℝ)
    (velocity : ℝ → ℝ) :
    (∫ z in bed..surface, density * velocity z) =
      density * (surface - bed) * mean bed surface velocity := by
  rw [intervalIntegral.integral_const_mul, mean, smul_eq_mul]
  have hthickness : surface - bed ≠ 0 := sub_ne_zero.mpr hwet.ne'
  calc
    _ = density * ((surface - bed) * (surface - bed)⁻¹) *
        (∫ z in bed..surface, velocity z) := by rw [mul_inv_cancel₀ hthickness, mul_one]
    _ = _ := by ring

/-- The flux representation also preserves the derivative along either
horizontal coordinate under the locally wet-column premise. Horizontal
variation of density is retained on both sides. -/
theorem integrated_mass_flux_derivative_eq_depth_mean
    {x : ℝ} (bed surface density : ℝ → ℝ) (velocity : ℝ → ℝ → ℝ)
    (hwet : ∀ᶠ y in 𝓝 x, bed y < surface y) :
    deriv (fun y => ∫ z in bed y..surface y, density y * velocity y z) x =
      deriv (fun y => density y * (surface y - bed y) *
        mean (bed y) (surface y) (velocity y)) x := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hwet] with y hy
  exact integral_mass_flux_eq_depth_mean hy (density y) (velocity y)

/-- In the depth-uniform regime stated for Eq. (1.18), the horizontal
component of the depth-integrated mass flux reduces to `ρ h u`. -/
theorem depth_uniform_flux_eq_equation_eighteen
    (bed surface density velocity : ℝ) :
    (∫ _z in bed..surface, density * velocity) =
      density * (surface - bed) * velocity := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

#print axioms integral_mass_flux_eq_depth_mean
#print axioms integrated_mass_flux_derivative_eq_depth_mean
#print axioms depth_uniform_flux_eq_equation_eighteen

end GeoLean.Dynamics.UaDepthMeanFlux
