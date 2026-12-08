import Mathlib.Tactic

/-!
# Local conservation-to-evolution chains

Each scalar represents a field term evaluated at one point where the
indicated derivatives exist. A field conservation law fixes a balance; a
material closure supplies the flux or pressure relation that turns it into
a diffusion, heat, or acoustic equation. These algebraic implications do
not assert that a particular Earth material has the stated closure, that
a PDE solution exists, or that a numerical scheme approximates it.
-/

namespace GeoLean.Physics.ConstitutiveClosureChains

/-- Mass conservation plus a Fick-type flux-divergence closure implies the
local diffusion equation. The diffusivity and closure remain explicit. -/
theorem diffusion_from_mass_and_fick
    (storageRate fluxDivergence diffusivity laplacian : ℝ)
    (massConservation : storageRate + fluxDivergence = 0)
    (fickFluxDivergence : fluxDivergence = -diffusivity * laplacian) :
    storageRate = diffusivity * laplacian := by
  linarith

/-- Energy conservation, caloric storage, and a Fourier-type heat-flux
closure imply the local heat equation with an explicit source. -/
theorem heat_from_energy_and_fourier
    (energyRate heatFluxDivergence source heatCapacity temperatureRate
      conductivity temperatureLaplacian : ℝ)
    (energyConservation : energyRate + heatFluxDivergence = source)
    (caloricStorage : energyRate = heatCapacity * temperatureRate)
    (fourierFluxDivergence :
      heatFluxDivergence = -conductivity * temperatureLaplacian) :
    heatCapacity * temperatureRate =
      conductivity * temperatureLaplacian + source := by
  linarith

/-- Linearized mass balance and the divergence of momentum balance yield
the scalar acoustic wave equation after a barotropic pressure closure.
The pressure relation is material-specific and is not deduced from mass or
momentum conservation alone. -/
theorem acoustic_from_mass_momentum_and_pressure
    (densityAcceleration velocityDivergenceRate pressureLaplacian
      waveSpeedSquared densityLaplacian : ℝ)
    (differentiatedMassBalance :
      densityAcceleration + velocityDivergenceRate = 0)
    (divergedMomentumBalance :
      velocityDivergenceRate + pressureLaplacian = 0)
    (barotropicPressureClosure :
      pressureLaplacian = waveSpeedSquared * densityLaplacian) :
    densityAcceleration = waveSpeedSquared * densityLaplacian := by
  linarith

#print axioms diffusion_from_mass_and_fick
#print axioms heat_from_energy_and_fourier
#print axioms acoustic_from_mass_momentum_and_pressure

end GeoLean.Physics.ConstitutiveClosureChains
