import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Úa depth-integrated mass continuity

The Úa Compendium v2019b, Chapter 1.4, physical PDF page 17 (printed page 5),
derives its Eq. (1.16) from local continuity Eq. (1.13), kinematic surface
conditions (1.14)–(1.15), and the moving-boundary flux derivative. The
theorem below checks the algebra of that derivation pointwise. Its premises
state the vertical integration of the local field equation and the Leibniz
rule for moving upper/lower surfaces. The scalar `rho` and `densityRate`
describe values uniform through the vertical column at the point considered;
horizontal variation is permitted. Those analytic steps and the underlying
LARMIP-2 Úa configuration remain separate proof obligations.
-/

namespace GeoLean.Dynamics.UaMassContinuity

/-- Algebraic core of the compendium's Eq. (1.13)–(1.16) derivation.
`horizontalDivergenceIntegral` integrates horizontal flux divergence between
the moving bed and surface. `surfaceAdvection` and `bedAdvection` are the
horizontal velocity–surface-gradient products at their respective boundaries.
The equations passed as hypotheses are the integrated local field law,
moving-boundary Leibniz identity, both kinematic boundary conditions, and
the thickness derivative identity. -/
theorem depth_integrated_mass_from_local_continuity
    (rho thickness thicknessRate densityRate divFlux
      horizontalDivergenceIntegral verticalSurface verticalBed
      surfaceAdvection bedAdvection surfaceRate bedRate
      surfaceMassBalance basalMassBalance : ℝ)
    (localContinuityIntegrated :
      horizontalDivergenceIntegral + rho * verticalSurface -
        rho * verticalBed + thickness * densityRate = 0)
    (movingBoundaryLeibniz :
      divFlux = horizontalDivergenceIntegral +
        rho * surfaceAdvection - rho * bedAdvection)
    (surfaceKinematic :
      surfaceRate + surfaceAdvection - verticalSurface =
        surfaceMassBalance)
    (bedKinematic :
      bedRate + bedAdvection - verticalBed = -basalMassBalance)
    (thicknessRateIdentity : thicknessRate = surfaceRate - bedRate) :
    rho * thicknessRate + divFlux + thickness * densityRate =
      rho * (surfaceMassBalance + basalMassBalance) := by
  have hs := congrArg (fun x : ℝ => rho * x) surfaceKinematic
  have hb := congrArg (fun x : ℝ => rho * x) bedKinematic
  have hh := congrArg (fun x : ℝ => rho * x) thicknessRateIdentity
  nlinarith

/-- The compendium's Eq. (1.17) is the time-stationary-density case of
Eq. (1.16). Spatial density variation remains allowed. -/
theorem stationary_density_depth_integrated_mass
    (rho thickness thicknessRate divFlux
      horizontalDivergenceIntegral verticalSurface verticalBed
      surfaceAdvection bedAdvection surfaceRate bedRate
      surfaceMassBalance basalMassBalance : ℝ)
    (localContinuityIntegrated :
      horizontalDivergenceIntegral + rho * verticalSurface -
        rho * verticalBed + thickness * 0 = 0)
    (movingBoundaryLeibniz :
      divFlux = horizontalDivergenceIntegral +
        rho * surfaceAdvection - rho * bedAdvection)
    (surfaceKinematic :
      surfaceRate + surfaceAdvection - verticalSurface =
        surfaceMassBalance)
    (bedKinematic :
      bedRate + bedAdvection - verticalBed = -basalMassBalance)
    (thicknessRateIdentity : thicknessRate = surfaceRate - bedRate) :
    rho * thicknessRate + divFlux =
      rho * (surfaceMassBalance + basalMassBalance) := by
  have h := depth_integrated_mass_from_local_continuity
    rho thickness thicknessRate 0 divFlux horizontalDivergenceIntegral
    verticalSurface verticalBed surfaceAdvection bedAdvection
    surfaceRate bedRate surfaceMassBalance basalMassBalance
    localContinuityIntegrated movingBoundaryLeibniz surfaceKinematic
    bedKinematic thicknessRateIdentity
  simpa using h

#print axioms depth_integrated_mass_from_local_continuity
#print axioms stationary_density_depth_integrated_mass

end GeoLean.Dynamics.UaMassContinuity
