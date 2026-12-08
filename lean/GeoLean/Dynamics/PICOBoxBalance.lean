import Mathlib.Tactic

/-!
# PICO ocean-box conservation and approximation identities

Reese et al., The Cryosphere 12 (2018), DOI 10.5194/tc-12-1969-2018,
physical PDF pp. 3–4, 13. Equations (1)–(4) and Appendix (A1)–(A9).

These are exact algebraic consequences of the paper's declared box transports,
interface-flux conditions and linearized equation of state. They expose the
terms omitted in the analytic approximation. They do not establish smallness
of those terms in the Antarctic experiment or validate the PISM implementation.
-/

namespace GeoLean.Dynamics.PICOBoxBalance

def linearSeawaterDensity (referenceDensity thermalExpansion saltContraction
    referenceTemperature referenceSalinity temperature salinity : ℝ) : ℝ :=
  referenceDensity * (1 - thermalExpansion * (temperature - referenceTemperature) +
    saltContraction * (salinity - referenceSalinity))

/-- Paper Eq. (3) and Eq. (4) give the Appendix (A9) overturning form. -/
theorem overturning_from_linear_equation_of_state
    (referenceDensity thermalExpansion saltContraction referenceTemperature
      referenceSalinity temperatureZero salinityZero temperatureOne salinityOne
      overturningCoefficient : ℝ) :
    overturningCoefficient *
      (linearSeawaterDensity referenceDensity thermalExpansion saltContraction
          referenceTemperature referenceSalinity temperatureZero salinityZero -
       linearSeawaterDensity referenceDensity thermalExpansion saltContraction
          referenceTemperature referenceSalinity temperatureOne salinityOne) =
    overturningCoefficient * referenceDensity *
      (saltContraction * (salinityZero - salinityOne) -
       thermalExpansion * (temperatureZero - temperatureOne)) := by
  unfold linearSeawaterDensity
  ring

/-- A positive density contrast produces positive overturning when `C > 0`. -/
theorem positive_overturning_from_density_contrast
    (coefficient densityZero densityOne : ℝ)
    (coefficientPositive : 0 < coefficient)
    (densityContrastPositive : densityOne < densityZero) :
    0 < coefficient * (densityZero - densityOne) := by
  exact mul_pos coefficientPositive (sub_pos.mpr densityContrastPositive)

/-- Substitution of the interface heat-flux balance into steady Eq. (1).
The final term is omitted in the paper's simplified Appendix (A4). -/
theorem steady_heat_balance_residual
    (q area exchangeVelocity interfaceTemperature temperature
      upstreamTemperature melt iceWaterDensityRatio latentTemperature : ℝ)
    (interfaceFlux :
      exchangeVelocity * (interfaceTemperature - temperature) =
        -iceWaterDensityRatio * latentTemperature * melt) :
    q * (upstreamTemperature - temperature) +
      area * exchangeVelocity * (interfaceTemperature - temperature) +
      area * melt * (interfaceTemperature - temperature) =
    q * (upstreamTemperature - temperature) -
      area * iceWaterDensityRatio * latentTemperature * melt +
      area * melt * (interfaceTemperature - temperature) := by
  calc
    _ = q * (upstreamTemperature - temperature) +
        area * (exchangeVelocity * (interfaceTemperature - temperature)) +
        area * melt * (interfaceTemperature - temperature) := by ring
    _ = _ := by rw [interfaceFlux]; ring

/-- Substitution of the interface salt-flux balance into steady Eq. (2).
The final term is omitted in the paper's simplified Appendix (A4). -/
theorem steady_salt_balance_residual
    (q area exchangeVelocity interfaceSalinity salinity upstreamSalinity melt
      iceWaterDensityRatio : ℝ)
    (interfaceFlux :
      exchangeVelocity * (interfaceSalinity - salinity) =
        -iceWaterDensityRatio * interfaceSalinity * melt) :
    q * (upstreamSalinity - salinity) +
      area * exchangeVelocity * (interfaceSalinity - salinity) +
      area * melt * (interfaceSalinity - salinity) =
    q * (upstreamSalinity - salinity) - area * melt * salinity +
      area * melt * (1 - iceWaterDensityRatio) * interfaceSalinity := by
  calc
    _ = q * (upstreamSalinity - salinity) +
        area * (exchangeVelocity * (interfaceSalinity - salinity)) +
        area * melt * (interfaceSalinity - salinity) := by ring
    _ = _ := by rw [interfaceFlux]; ring

/-- Exact identity for the approximation in Appendix (A8):
`S*x/(νλ+x)` is replaced by `S*x/(νλ)`. -/
theorem appendix_A8_approximation_error
    (upstreamSalinity temperatureDrop latentScale : ℝ)
    (latentScaleNonzero : latentScale ≠ 0)
    (denominatorNonzero : latentScale + temperatureDrop ≠ 0) :
    upstreamSalinity * temperatureDrop / latentScale -
      upstreamSalinity * temperatureDrop / (latentScale + temperatureDrop) =
    upstreamSalinity * temperatureDrop * temperatureDrop /
      (latentScale * (latentScale + temperatureDrop)) := by
  field_simp
  ring

/-- The relative error of Appendix (A8) equals the ratio of temperature
drop to `νλ`, whenever the exact salinity change is nonzero. -/
theorem appendix_A8_relative_error
    (upstreamSalinity temperatureDrop latentScale : ℝ)
    (salinityNonzero : upstreamSalinity ≠ 0)
    (temperatureDropNonzero : temperatureDrop ≠ 0)
    (latentScaleNonzero : latentScale ≠ 0)
    (denominatorNonzero : latentScale + temperatureDrop ≠ 0) :
    (upstreamSalinity * temperatureDrop / latentScale -
      upstreamSalinity * temperatureDrop / (latentScale + temperatureDrop)) /
      (upstreamSalinity * temperatureDrop / (latentScale + temperatureDrop)) =
    temperatureDrop / latentScale := by
  field_simp
  ring

#print axioms overturning_from_linear_equation_of_state
#print axioms positive_overturning_from_density_contrast
#print axioms steady_heat_balance_residual
#print axioms steady_salt_balance_residual
#print axioms appendix_A8_approximation_error
#print axioms appendix_A8_relative_error

end GeoLean.Dynamics.PICOBoxBalance
