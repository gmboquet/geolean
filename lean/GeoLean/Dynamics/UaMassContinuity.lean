import GeoLean.Continuum.MovingUpperLimit
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Úa depth-integrated mass continuity

The Úa Compendium v2019b, Chapter 1.4, physical PDF page 17 (printed page 5),
derives its Eq. (1.16) from local continuity Eq. (1.13), kinematic surface
conditions (1.14)–(1.15), and the moving-boundary flux derivative. The
theorems below check the algebra of that derivation pointwise, prove vertical
integration of the local field equation, and prove the general two-moving-
boundary horizontal derivative conditionally on explicit local regularity
hypotheses. A depth-uniform velocity and constant-density special case is also
proved separately. The scalar `rho` and `densityRate` describe values uniform
through the vertical column at the point considered; horizontal variation is
permitted in the general column balance. The regularity hypotheses and the
underlying LARMIP-2 Úa configuration remain separate proof obligations.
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

/-- General vertically varying flux form of the compendium's Eq. (1.16), from
Eqs. (1.13)–(1.15) and `qx = ∫ z in b..s, rho * u`. The shared moving-bounds
theorem proves `d_x qx = ∫ d_x(rho * u) + rho * u_s * d_xs - rho * u_b * d_xb`
from the stated regularity hypotheses. Here `surfaceAdvection` and
`bedAdvection` are the boundary horizontal-velocity/slope products. The scalar
`rho` and `densityRate` are uniform through the column; no depth-uniform
horizontal velocity is assumed, and no LARMIP-2 regularity is asserted. -/
theorem depth_integrated_mass_from_pointwise_field_law_and_moving_bounds
    (bed surface : ℝ → ℝ)
    (horizontalFlux horizontalDivergence : ℝ → ℝ → ℝ)
    (verticalFlux verticalFluxDerivative : ℝ → ℝ)
    (rho lower upper x radius bound densityRate bedSlope surfaceSlope
      surfaceTimeRate bedTimeRate verticalBed verticalSurface
      surfaceAdvection bedAdvection surfaceMassBalance basalMassBalance : ℝ)
    (radiusPositive : 0 < radius)
    (bedMem : ∀ y ∈ Metric.ball x radius, bed y ∈ Icc lower upper)
    (surfaceMem : ∀ y ∈ Metric.ball x radius, surface y ∈ Icc lower upper)
    (horizontalFluxMeasurable : ∀ y ∈ Metric.ball x radius,
      AEStronglyMeasurable (horizontalFlux y)
        (volume.restrict (Icc lower upper)))
    (horizontalFluxIntegrable : ∀ y ∈ Metric.ball x radius,
      Integrable (horizontalFlux y) (volume.restrict (Icc lower upper)))
    (horizontalDivergenceMeasurable :
      AEStronglyMeasurable (horizontalDivergence x)
        (volume.restrict (Icc lower upper)))
    (rateBound : ∀ z ∈ Icc lower upper, ∀ y ∈ Metric.ball x radius,
      ‖horizontalDivergence y z‖ ≤ bound)
    (pointwiseDerivative : ∀ z ∈ Icc lower upper,
      ∀ y ∈ Metric.ball x radius,
        HasDerivAt (fun w => horizontalFlux w z)
          (horizontalDivergence y z) y)
    (bedDerivative : HasDerivAt bed bedSlope x)
    (surfaceDerivative : HasDerivAt surface surfaceSlope x)
    (upperBoundaryMeasurable :
      StronglyMeasurableAtFilter (horizontalFlux x) (nhds (surface x)))
    (upperBoundaryContinuous : ContinuousAt (horizontalFlux x) (surface x))
    (lowerBoundaryMeasurable :
      StronglyMeasurableAtFilter (horizontalFlux x) (nhds (bed x)))
    (lowerBoundaryContinuous : ContinuousAt (horizontalFlux x) (bed x))
    (horizontalIntegrable : IntervalIntegrable (horizontalDivergence x)
      volume (bed x) (surface x))
    (verticalIntegrable : IntervalIntegrable verticalFluxDerivative
      volume (bed x) (surface x))
    (verticalDerivative : ∀ z ∈ uIcc (bed x) (surface x),
      HasDerivAt verticalFlux (verticalFluxDerivative z) z)
    (localFieldLaw : ∀ z,
      horizontalDivergence x z + verticalFluxDerivative z + densityRate = 0)
    (upperHorizontalFlux :
      horizontalFlux x (surface x) * surfaceSlope = rho * surfaceAdvection)
    (lowerHorizontalFlux :
      horizontalFlux x (bed x) * bedSlope = rho * bedAdvection)
    (upperVerticalFlux : verticalFlux (surface x) = rho * verticalSurface)
    (lowerVerticalFlux : verticalFlux (bed x) = rho * verticalBed)
    (surfaceKinematic :
      surfaceTimeRate + surfaceAdvection - verticalSurface =
        surfaceMassBalance)
    (bedKinematic :
      bedTimeRate + bedAdvection - verticalBed = -basalMassBalance) :
    rho * (surfaceTimeRate - bedTimeRate) +
      deriv (fun y => ∫ z in bed y..surface y, horizontalFlux y z) x +
        (surface x - bed x) * densityRate =
      rho * (surfaceMassBalance + basalMassBalance) := by
  have hflux :=
    GeoLean.Continuum.MovingUpperLimit.hasDerivAt_integral_moving_bounds_of_dominated_loc_of_deriv_le
      lower upper x radius bound bedSlope surfaceSlope bed surface
      horizontalFlux horizontalDivergence radiusPositive bedMem surfaceMem
      horizontalFluxMeasurable horizontalFluxIntegrable
      horizontalDivergenceMeasurable rateBound pointwiseDerivative
      bedDerivative surfaceDerivative upperBoundaryMeasurable
      upperBoundaryContinuous lowerBoundaryMeasurable lowerBoundaryContinuous
  have hLeibniz :
      deriv (fun y => ∫ z in bed y..surface y, horizontalFlux y z) x =
        (∫ z in bed x..surface x, horizontalDivergence x z) +
          rho * surfaceAdvection - rho * bedAdvection := by
    rw [hflux.deriv, upperHorizontalFlux, lowerHorizontalFlux]
  exact depth_integrated_mass_from_pointwise_field_law
    (bed x) (surface x) rho (surface x - bed x)
    (surfaceTimeRate - bedTimeRate) densityRate
    (deriv (fun y => ∫ z in bed y..surface y, horizontalFlux y z) x)
    verticalSurface verticalBed surfaceAdvection bedAdvection
    surfaceTimeRate bedTimeRate surfaceMassBalance basalMassBalance
    (horizontalDivergence x) verticalFlux verticalFluxDerivative
    horizontalIntegrable verticalIntegrable verticalDerivative localFieldLaw
    rfl upperVerticalFlux lowerVerticalFlux hLeibniz surfaceKinematic
    bedKinematic rfl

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

/-- Two-horizontal-coordinate version of the depth-uniform mass derivation.
Both horizontal flux derivatives are proved from moving-boundary calculus
for coordinate slices, then combined with pointwise continuity and the
surface/bed kinematic laws. The depth-uniform velocity and locally constant
density remain explicit approximations. -/
theorem depth_uniform_two_horizontal_mass_from_pointwise_field_law
    (bed surface velocityX velocityY : ℝ → ℝ → ℝ)
    (verticalFlux verticalFluxDerivative : ℝ → ℝ)
    (rho densityRate x y
      bedSlopeX bedSlopeY surfaceSlopeX surfaceSlopeY
      velocitySlopeX velocitySlopeY
      bedTimeRate surfaceTimeRate verticalBed verticalSurface
      surfaceMassBalance basalMassBalance : ℝ)
    (bedDerivativeX : HasDerivAt (fun q => bed q y) bedSlopeX x)
    (bedDerivativeY : HasDerivAt (fun q => bed x q) bedSlopeY y)
    (surfaceDerivativeX : HasDerivAt (fun q => surface q y) surfaceSlopeX x)
    (surfaceDerivativeY : HasDerivAt (fun q => surface x q) surfaceSlopeY y)
    (velocityDerivativeX : HasDerivAt (fun q => velocityX q y) velocitySlopeX x)
    (velocityDerivativeY : HasDerivAt (fun q => velocityY x q) velocitySlopeY y)
    (verticalIntegrable :
      IntervalIntegrable verticalFluxDerivative volume (bed x y) (surface x y))
    (verticalDerivative : ∀ z ∈ uIcc (bed x y) (surface x y),
      HasDerivAt verticalFlux (verticalFluxDerivative z) z)
    (localFieldLaw : ∀ z,
      rho * (velocitySlopeX + velocitySlopeY) +
        verticalFluxDerivative z + densityRate = 0)
    (upperFlux : verticalFlux (surface x y) = rho * verticalSurface)
    (lowerFlux : verticalFlux (bed x y) = rho * verticalBed)
    (surfaceKinematic :
      surfaceTimeRate + velocityX x y * surfaceSlopeX +
        velocityY x y * surfaceSlopeY - verticalSurface = surfaceMassBalance)
    (bedKinematic :
      bedTimeRate + velocityX x y * bedSlopeX +
        velocityY x y * bedSlopeY - verticalBed = -basalMassBalance) :
    rho * (surfaceTimeRate - bedTimeRate) +
      deriv (fun q => ∫ _z in bed q y..surface q y, rho * velocityX q y) x +
      deriv (fun q => ∫ _z in bed x q..surface x q, rho * velocityY x q) y +
      (surface x y - bed x y) * densityRate =
      rho * (surfaceMassBalance + basalMassBalance) := by
  have hx := depth_uniform_flux_moving_boundary_derivative
    (fun q => bed q y) (fun q => surface q y) (fun q => velocityX q y)
    rho x bedSlopeX surfaceSlopeX velocitySlopeX
    bedDerivativeX surfaceDerivativeX velocityDerivativeX
  have hy := depth_uniform_flux_moving_boundary_derivative
    (fun q => bed x q) (fun q => surface x q) (fun q => velocityY x q)
    rho y bedSlopeY surfaceSlopeY velocitySlopeY
    bedDerivativeY surfaceDerivativeY velocityDerivativeY
  have hLeibniz :
      deriv (fun q => ∫ _z in bed q y..surface q y, rho * velocityX q y) x +
        deriv (fun q => ∫ _z in bed x q..surface x q, rho * velocityY x q) y =
      (∫ _z in bed x y..surface x y,
        rho * (velocitySlopeX + velocitySlopeY)) +
        rho * (velocityX x y * surfaceSlopeX +
          velocityY x y * surfaceSlopeY) -
        rho * (velocityX x y * bedSlopeX +
          velocityY x y * bedSlopeY) := by
    rw [hx.deriv, hy.deriv]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hSurfaceKinematic :
      surfaceTimeRate +
        (velocityX x y * surfaceSlopeX + velocityY x y * surfaceSlopeY) -
        verticalSurface = surfaceMassBalance := by
    linarith [surfaceKinematic]
  have hBedKinematic :
      bedTimeRate +
        (velocityX x y * bedSlopeX + velocityY x y * bedSlopeY) -
        verticalBed = -basalMassBalance := by
    linarith [bedKinematic]
  have hmass := depth_integrated_mass_from_pointwise_field_law
    (bed x y) (surface x y) rho (surface x y - bed x y)
    (surfaceTimeRate - bedTimeRate) densityRate
    (deriv (fun q => ∫ _z in bed q y..surface q y, rho * velocityX q y) x +
      deriv (fun q => ∫ _z in bed x q..surface x q, rho * velocityY x q) y)
    verticalSurface verticalBed
    (velocityX x y * surfaceSlopeX + velocityY x y * surfaceSlopeY)
    (velocityX x y * bedSlopeX + velocityY x y * bedSlopeY)
    surfaceTimeRate bedTimeRate surfaceMassBalance basalMassBalance
    (fun _ => rho * (velocitySlopeX + velocitySlopeY))
    verticalFlux verticalFluxDerivative intervalIntegrable_const
    verticalIntegrable verticalDerivative localFieldLaw rfl
    upperFlux lowerFlux hLeibniz hSurfaceKinematic hBedKinematic rfl
  convert hmass using 1
  ring

#print axioms depth_integrated_mass_from_local_continuity
#print axioms stationary_density_depth_integrated_mass
#print axioms vertical_integral_of_local_continuity
#print axioms depth_integrated_mass_from_pointwise_field_law
#print axioms depth_integrated_mass_from_pointwise_field_law_and_moving_bounds
#print axioms depth_uniform_flux_moving_boundary_derivative
#print axioms depth_uniform_mass_from_pointwise_field_law
#print axioms depth_uniform_two_horizontal_mass_from_pointwise_field_law

end GeoLean.Dynamics.UaMassContinuity
