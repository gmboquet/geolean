import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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

open intervalIntegral MeasureTheory Set

/-- Integrating the pointwise local continuity equation over one vertical
column gives the boundary-flux form used in the compendium. This step uses
the fundamental theorem of calculus for the vertical flux. The density rate
is uniform over this column; horizontal density variation is allowed. -/
theorem vertical_integral_of_local_continuity
    (bed surface densityRate : ℝ)
    (horizontalDivergence verticalFlux verticalFluxDerivative : ℝ → ℝ)
    (horizontalIntegrable :
      IntervalIntegrable horizontalDivergence volume bed surface)
    (verticalIntegrable :
      IntervalIntegrable verticalFluxDerivative volume bed surface)
    (verticalDerivative : ∀ z ∈ uIcc bed surface,
      HasDerivAt verticalFlux (verticalFluxDerivative z) z)
    (localFieldLaw : ∀ z,
      horizontalDivergence z + verticalFluxDerivative z + densityRate = 0) :
    (∫ z in bed..surface, horizontalDivergence z) +
      verticalFlux surface - verticalFlux bed +
        (surface - bed) * densityRate = 0 := by
  have hFTC : (∫ z in bed..surface, verticalFluxDerivative z) =
      verticalFlux surface - verticalFlux bed :=
    integral_eq_sub_of_hasDerivAt verticalDerivative verticalIntegrable
  have hfun : (fun z => horizontalDivergence z + verticalFluxDerivative z) =
      fun _ => -densityRate := by
    funext z
    linarith [localFieldLaw z]
  have hsum := integral_add horizontalIntegrable verticalIntegrable
  rw [hfun] at hsum
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hsum
  nlinarith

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

/-- Combines the pointwise local conservation field equation with the
vertical fundamental theorem of calculus and the moving-boundary balance.
The remaining `movingBoundaryLeibniz` premise is the horizontal derivative
rule for flux through a column whose top and bed depend on position. -/
theorem depth_integrated_mass_from_pointwise_field_law
    (bed surface rho thickness thicknessRate densityRate divFlux
      verticalSurface verticalBed surfaceAdvection bedAdvection
      surfaceRate bedRate surfaceMassBalance basalMassBalance : ℝ)
    (horizontalDivergence verticalFlux verticalFluxDerivative : ℝ → ℝ)
    (horizontalIntegrable :
      IntervalIntegrable horizontalDivergence volume bed surface)
    (verticalIntegrable :
      IntervalIntegrable verticalFluxDerivative volume bed surface)
    (verticalDerivative : ∀ z ∈ uIcc bed surface,
      HasDerivAt verticalFlux (verticalFluxDerivative z) z)
    (localFieldLaw : ∀ z,
      horizontalDivergence z + verticalFluxDerivative z + densityRate = 0)
    (thicknessIdentity : thickness = surface - bed)
    (upperVerticalFlux : verticalFlux surface = rho * verticalSurface)
    (lowerVerticalFlux : verticalFlux bed = rho * verticalBed)
    (movingBoundaryLeibniz :
      divFlux = (∫ z in bed..surface, horizontalDivergence z) +
        rho * surfaceAdvection - rho * bedAdvection)
    (surfaceKinematic :
      surfaceRate + surfaceAdvection - verticalSurface =
        surfaceMassBalance)
    (bedKinematic :
      bedRate + bedAdvection - verticalBed = -basalMassBalance)
    (thicknessRateIdentity : thicknessRate = surfaceRate - bedRate) :
    rho * thicknessRate + divFlux + thickness * densityRate =
      rho * (surfaceMassBalance + basalMassBalance) := by
  have hlocal := vertical_integral_of_local_continuity
    bed surface densityRate horizontalDivergence verticalFlux
    verticalFluxDerivative horizontalIntegrable verticalIntegrable
    verticalDerivative localFieldLaw
  rw [upperVerticalFlux, lowerVerticalFlux, ← thicknessIdentity] at hlocal
  exact depth_integrated_mass_from_local_continuity
    rho thickness thicknessRate densityRate divFlux
    (∫ z in bed..surface, horizontalDivergence z)
    verticalSurface verticalBed surfaceAdvection bedAdvection
    surfaceRate bedRate surfaceMassBalance basalMassBalance
    hlocal movingBoundaryLeibniz surfaceKinematic bedKinematic
    thicknessRateIdentity

#print axioms depth_integrated_mass_from_local_continuity
#print axioms stationary_density_depth_integrated_mass
#print axioms vertical_integral_of_local_continuity
#print axioms depth_integrated_mass_from_pointwise_field_law

end GeoLean.Dynamics.UaMassContinuity
