import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Úa depth-integrated mass continuity

The Úa Compendium v2019b, Chapter 1.4, physical PDF page 17 (printed page 5),
derives its Eq. (1.16) from local continuity Eq. (1.13), kinematic surface
conditions (1.14)–(1.15), and the moving-boundary flux derivative. The
theorems below check the algebra of that derivation pointwise and prove
vertical integration of the local field equation. General moving-boundary
horizontal differentiation remains a premise; a depth-uniform velocity and
constant-density special case is proved separately. The scalar `rho` and `densityRate`
describe values uniform through the vertical column at the point considered;
horizontal variation is permitted in the general column balance. The
underlying LARMIP-2 Úa configuration remains a separate proof obligation.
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

/-- Moving-boundary Leibniz rule for the depth-uniform horizontal velocity
regime of the shallow-shelf approximation. Density is constant over the
horizontal derivative considered. This is a special case, not a proof for
arbitrary vertical velocity profiles or spatially variable density. -/
theorem depth_uniform_flux_moving_boundary_derivative
    (bed surface velocity : ℝ → ℝ)
    (rho x bedRate surfaceRate velocityRate : ℝ)
    (bedDerivative : HasDerivAt bed bedRate x)
    (surfaceDerivative : HasDerivAt surface surfaceRate x)
    (velocityDerivative : HasDerivAt velocity velocityRate x) :
    HasDerivAt
      (fun horizontalPosition =>
        ∫ _z in bed horizontalPosition..surface horizontalPosition,
          rho * velocity horizontalPosition)
      ((surface x - bed x) * (rho * velocityRate) +
        rho * velocity x * surfaceRate - rho * velocity x * bedRate) x := by
  have hIntegral :
      (fun horizontalPosition =>
        ∫ _z in bed horizontalPosition..surface horizontalPosition,
          rho * velocity horizontalPosition) =
      fun horizontalPosition =>
        (surface horizontalPosition - bed horizontalPosition) *
          (rho * velocity horizontalPosition) := by
    funext horizontalPosition
    simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [hIntegral]
  convert (surfaceDerivative.sub bedDerivative).mul
    (velocityDerivative.const_mul rho) using 1
  simp only [Pi.sub_apply]
  ring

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

/-- In the depth-uniform horizontal-velocity, locally constant-density SSA
regime, the depth-integrated mass law follows from pointwise continuity,
vertical-flux calculus, moving-boundary calculus, and the two kinematic
surface laws. The horizontal slopes and time rates are independent inputs;
this theorem does not assert that LARMIP-2's Úa run satisfies this regime. -/
theorem depth_uniform_mass_from_pointwise_field_law
    (bed surface velocity : ℝ → ℝ)
    (verticalFlux verticalFluxDerivative : ℝ → ℝ)
    (rho densityRate x bedSlope surfaceSlope velocitySlope
      bedTimeRate surfaceTimeRate verticalBed verticalSurface
      surfaceMassBalance basalMassBalance : ℝ)
    (bedDerivative : HasDerivAt bed bedSlope x)
    (surfaceDerivative : HasDerivAt surface surfaceSlope x)
    (velocityDerivative : HasDerivAt velocity velocitySlope x)
    (verticalIntegrable :
      IntervalIntegrable verticalFluxDerivative volume (bed x) (surface x))
    (verticalDerivative : ∀ z ∈ uIcc (bed x) (surface x),
      HasDerivAt verticalFlux (verticalFluxDerivative z) z)
    (localFieldLaw : ∀ z,
      rho * velocitySlope + verticalFluxDerivative z + densityRate = 0)
    (upperFlux : verticalFlux (surface x) = rho * verticalSurface)
    (lowerFlux : verticalFlux (bed x) = rho * verticalBed)
    (surfaceKinematic :
      surfaceTimeRate + velocity x * surfaceSlope - verticalSurface =
        surfaceMassBalance)
    (bedKinematic :
      bedTimeRate + velocity x * bedSlope - verticalBed =
        -basalMassBalance) :
    rho * (surfaceTimeRate - bedTimeRate) +
      deriv (fun q => ∫ _z in bed q..surface q, rho * velocity q) x +
        (surface x - bed x) * densityRate =
      rho * (surfaceMassBalance + basalMassBalance) := by
  have hflux := depth_uniform_flux_moving_boundary_derivative
    bed surface velocity rho x bedSlope surfaceSlope velocitySlope
    bedDerivative surfaceDerivative velocityDerivative
  have hLeibniz :
      deriv (fun q => ∫ _z in bed q..surface q, rho * velocity q) x =
        (∫ _z in bed x..surface x, rho * velocitySlope) +
          rho * (velocity x * surfaceSlope) -
          rho * (velocity x * bedSlope) := by
    rw [hflux.deriv]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  exact depth_integrated_mass_from_pointwise_field_law
    (bed x) (surface x) rho (surface x - bed x)
    (surfaceTimeRate - bedTimeRate) densityRate
    (deriv (fun q => ∫ _z in bed q..surface q, rho * velocity q) x)
    verticalSurface verticalBed (velocity x * surfaceSlope)
    (velocity x * bedSlope) surfaceTimeRate bedTimeRate
    surfaceMassBalance basalMassBalance
    (fun _ => rho * velocitySlope) verticalFlux verticalFluxDerivative
    intervalIntegrable_const verticalIntegrable verticalDerivative
    localFieldLaw rfl upperFlux lowerFlux hLeibniz
    surfaceKinematic bedKinematic rfl

#print axioms depth_integrated_mass_from_local_continuity
#print axioms stationary_density_depth_integrated_mass
#print axioms vertical_integral_of_local_continuity
#print axioms depth_integrated_mass_from_pointwise_field_law
#print axioms depth_uniform_flux_moving_boundary_derivative
#print axioms depth_uniform_mass_from_pointwise_field_law

end GeoLean.Dynamics.UaMassContinuity
