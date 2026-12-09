import Mathlib
import GeoLean.SeaIce.HydrostaticThickness
import GeoLean.Dynamics.ThetisHydrostaticPressure

/-!
# Fons et al. (2023), CryoSat-2 sea-ice thickness mathematics

Original publisher PDF DOI 10.5194/tc-17-2487-2023, physical pages 2–8,
numbered equations (1)–(8). This module keeps the paper's physical premises
visible: static floating-column force balance, a four-component linear
time-invariant waveform model, corrected radar range, and first-order
uncertainty propagation. The hydrostatic equations are derived from force
balance; the waveform and uncertainty models are not universal physics laws.
-/

namespace GeoLean.SeaIce.Fons2023Mathematics

open GeoLean.SeaIce.HydrostaticThickness
open MeasureTheory

/-- Fons Eq. (1) connected to conservative mass and vertical momentum.
The spatial domain is an open, connected vertical column containing the
water surface and ice keel. Constant water density is the composition model;
zero vertical material acceleration and vertical viscous force specify the
hydrostatic approximation. The final `staticMomentum` premise is the
ice-and-snow column's force balance, including its snow load. -/
theorem equation_1_from_conservative_mass_and_vertical_momentum
    (verticalDomain : Set ℝ)
    (pressure verticalVelocity densityRate horizontalMassDivergence
      verticalMassDivergence conservativeMomentumRate
      horizontalMomentumDivergence verticalMomentumDivergence velocityRate
      horizontalAdvection verticalAdvection pressureDerivative
      verticalViscousForce : ℝ → ℝ)
    (gravity waterDensity iceDensity snowDensity iceFreeboard snowDepth
      iceThickness columnArea : ℝ)
    (domainOpen : IsOpen verticalDomain)
    (domainConnected : IsPreconnected verticalDomain)
    (surfaceInDomain : (0 : ℝ) ∈ verticalDomain)
    (keelInDomain : -(iceThickness - iceFreeboard) ∈ verticalDomain)
    (gravityNonzero : gravity ≠ 0)
    (densityGap : waterDensity - iceDensity ≠ 0)
    (areaNonzero : columnArea ≠ 0)
    (massConservation : ∀ z ∈ verticalDomain,
      densityRate z + horizontalMassDivergence z + verticalMassDivergence z = 0)
    (momentumConservation : ∀ z ∈ verticalDomain,
      conservativeMomentumRate z + horizontalMomentumDivergence z +
        verticalMomentumDivergence z =
      -pressureDerivative z - gravity * waterDensity + verticalViscousForce z)
    (timeProduct : ∀ z ∈ verticalDomain,
      conservativeMomentumRate z =
        waterDensity * velocityRate z + verticalVelocity z * densityRate z)
    (horizontalProduct : ∀ z ∈ verticalDomain,
      horizontalMomentumDivergence z =
        waterDensity * horizontalAdvection z +
          verticalVelocity z * horizontalMassDivergence z)
    (verticalProduct : ∀ z ∈ verticalDomain,
      verticalMomentumDivergence z =
        waterDensity * verticalAdvection z +
          verticalVelocity z * verticalMassDivergence z)
    (hydrostaticMaterialAcceleration : ∀ z ∈ verticalDomain,
      velocityRate z + horizontalAdvection z + verticalAdvection z = 0)
    (hydrostaticViscousForce : ∀ z ∈ verticalDomain,
      verticalViscousForce z = 0)
    (pressureDifferentiable : ∀ z ∈ verticalDomain,
      HasDerivAt pressure (pressureDerivative z) z)
    (surfacePressure : pressure 0 = 0)
    (staticMomentum :
      pressure (-(iceThickness - iceFreeboard)) * columnArea =
      (gravity * iceDensity * iceThickness +
        gravity * snowDensity * snowDepth) * columnArea) :
    iceThickness = fromIceFreeboard waterDensity iceDensity snowDensity
      iceFreeboard snowDepth := by
  have hcolumn :=
    GeoLean.Dynamics.ThetisHydrostaticPressure.column_pressure_from_conservative_balances_and_integral
      verticalDomain pressure (fun _ => waterDensity) verticalVelocity
      densityRate horizontalMassDivergence verticalMassDivergence
      conservativeMomentumRate horizontalMomentumDivergence
      verticalMomentumDivergence velocityRate horizontalAdvection
      verticalAdvection pressureDerivative verticalViscousForce gravity
      0 0 (-(iceThickness - iceFreeboard)) domainOpen domainConnected
      surfaceInDomain keelInDomain continuous_const massConservation
      momentumConservation timeProduct horizontalProduct verticalProduct
      hydrostaticMaterialAcceleration hydrostaticViscousForce
      pressureDifferentiable surfacePressure
  have hconstant :
      (∫ z in (-(iceThickness - iceFreeboard))..(0 : ℝ), waterDensity) =
        waterDensity * (iceThickness - iceFreeboard) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconstant] at hcolumn
  have hpressure :
      pressure (-(iceThickness - iceFreeboard)) =
        gravity * waterDensity * (iceThickness - iceFreeboard) := by
    simpa only [zero_add, mul_assoc] using hcolumn
  have hcancel := (mul_right_cancel₀ areaNonzero) staticMomentum
  rw [hpressure] at hcancel
  have hforce :
      gravity * waterDensity * (iceThickness - iceFreeboard) =
        gravity * (iceDensity * iceThickness + snowDensity * snowDepth) := by
    nlinarith [hcancel]
  exact (floating_column_force_balance_iff_eq1 gravity waterDensity
    iceDensity snowDensity iceFreeboard snowDepth iceThickness
    gravityNonzero densityGap).mp hforce

/-- For a homogeneous, static seawater column with depth coordinate positive
downward, the vertical momentum equation is `dp/dz = rho * gravity`.
The zero gauge pressure at the water surface is the boundary condition. -/
theorem pressure_from_static_momentum_gradient
    (pressure : ℝ → ℝ) (waterDensity gravity : ℝ)
    (gradient : ∀ depth, HasDerivAt pressure
      (waterDensity * gravity) depth)
    (surfacePressure : pressure 0 = 0) (depth : ℝ) :
    pressure depth = waterDensity * gravity * depth := by
  have hlinear : ∀ z : ℝ,
      HasDerivAt (fun t : ℝ => waterDensity * gravity * t)
        (waterDensity * gravity) z := by
    intro z
    simpa using (hasDerivAt_id z).const_mul
      (waterDensity * gravity)
  have hpressureDifferentiable : Differentiable ℝ pressure :=
    fun z => (gradient z).differentiableAt
  have hlinearDifferentiable :
      Differentiable ℝ (fun t : ℝ => waterDensity * gravity * t) :=
    fun z => (hlinear z).differentiableAt
  have hderiv : ∀ z : ℝ,
      deriv (fun t : ℝ =>
        pressure t - waterDensity * gravity * t) z = 0 := by
    intro z
    have h := (gradient z).sub (hlinear z)
    simpa using h.deriv
  have hconst := is_const_of_deriv_eq_zero
    (hpressureDifferentiable.sub hlinearDifferentiable) hderiv depth 0
  exact sub_eq_zero.mp (by simpa [surfacePressure] using hconst)

/-- Eq. (1) derived one step closer to the field equation: hydrostatic
pressure gradient plus its water-surface boundary condition give keel
pressure; zero net vertical force on a uniform-area floating column then
gives the paper's thickness equation. -/
theorem equation_1_from_pressure_gradient_and_static_momentum
    (pressure : ℝ → ℝ)
    (gravity waterDensity iceDensity snowDensity iceFreeboard snowDepth
      iceThickness columnArea : ℝ)
    (gravityNonzero : gravity ≠ 0)
    (densityGap : waterDensity - iceDensity ≠ 0)
    (areaNonzero : columnArea ≠ 0)
    (gradient : ∀ depth, HasDerivAt pressure
      (waterDensity * gravity) depth)
    (surfacePressure : pressure 0 = 0)
    (staticMomentum :
      pressure (iceThickness - iceFreeboard) * columnArea =
      (gravity * iceDensity * iceThickness +
        gravity * snowDensity * snowDepth) * columnArea) :
    iceThickness = fromIceFreeboard waterDensity iceDensity snowDensity
      iceFreeboard snowDepth := by
  have hpressure := pressure_from_static_momentum_gradient
    pressure waterDensity gravity gradient surfacePressure
    (iceThickness - iceFreeboard)
  have hcancel := (mul_right_cancel₀ areaNonzero) staticMomentum
  rw [hpressure] at hcancel
  have hforce :
      gravity * waterDensity * (iceThickness - iceFreeboard) =
      gravity * (iceDensity * iceThickness + snowDensity * snowDepth) := by
    nlinarith [hcancel]
  exact (floating_column_force_balance_iff_eq1 gravity waterDensity
    iceDensity snowDensity iceFreeboard snowDepth iceThickness
    gravityNonzero densityGap).mp hforce

/-- Physical PDF p. 2, Eq. (1): ice freeboard and snow load determine
thickness from zero net force on one floating column. -/
theorem equation_1_ice_freeboard_from_force_balance
    (gravity waterDensity iceDensity snowDensity iceFreeboard snowDepth
      iceThickness : ℝ)
    (gravityNonzero : gravity ≠ 0)
    (densityGap : waterDensity - iceDensity ≠ 0)
    (forceBalance : gravity * waterDensity *
      (iceThickness - iceFreeboard) =
      gravity * (iceDensity * iceThickness + snowDensity * snowDepth)) :
    iceThickness = fromIceFreeboard waterDensity iceDensity snowDensity
      iceFreeboard snowDepth :=
  (floating_column_force_balance_iff_eq1 gravity waterDensity iceDensity
    snowDensity iceFreeboard snowDepth iceThickness gravityNonzero densityGap).mp
    forceBalance

/-- Physical PDF p. 2, Eq. (2): snow freeboard is ice freeboard plus snow
depth. Substituting that geometry into the same force balance gives Eq. (2). -/
theorem equation_2_snow_freeboard_from_force_balance
    (gravity waterDensity iceDensity snowDensity snowFreeboard snowDepth
      iceThickness : ℝ)
    (gravityNonzero : gravity ≠ 0)
    (densityGap : waterDensity - iceDensity ≠ 0)
    (forceBalance : gravity * waterDensity *
      (iceThickness - (snowFreeboard - snowDepth)) =
      gravity * (iceDensity * iceThickness + snowDensity * snowDepth)) :
    iceThickness = fromSnowFreeboard waterDensity iceDensity snowDensity
      snowFreeboard snowDepth := by
  have hice := equation_1_ice_freeboard_from_force_balance gravity
    waterDensity iceDensity snowDensity (snowFreeboard - snowDepth)
    snowDepth iceThickness gravityNonzero densityGap forceBalance
  have hconversion := snow_and_ice_freeboard_equivalent waterDensity
    iceDensity snowDensity (snowFreeboard - snowDepth) snowDepth
  have hsum : snowFreeboard - snowDepth + snowDepth = snowFreeboard := by ring
  rw [hsum] at hconversion
  rw [hconversion]
  exact hice

/-- Physical PDF p. 3, Eq. (3): the zero-ice-freeboard assumption sets
snow depth equal to snow freeboard. This is a special model regime. -/
theorem equation_3_zero_ice_freeboard
    (waterDensity iceDensity snowDensity snowFreeboard : ℝ) :
    fromSnowFreeboard waterDensity iceDensity snowDensity snowFreeboard
      snowFreeboard =
    snowDensity / (waterDensity - iceDensity) * snowFreeboard := by
  unfold fromSnowFreeboard
  ring

/-- A continuous-time convolution for the four-component waveform model
printed on physical PDF p. 4 as Eq. (4). Mathematical use requires integrable
responses; this module does not establish that the paper's concrete radar
responses satisfy that condition. -/
noncomputable def responseConvolution (first second : ℝ → ℝ) (delay : ℝ) : ℝ :=
  ∫ shift : ℝ, first shift * second (delay - shift)

/-- Eq. (4) is the paper's declared linear time-invariant instrument model.
The order and four physical response components are kept explicit. -/
noncomputable def waveform
    (pulse roughness heightDensity snowScattering : ℝ → ℝ) : ℝ → ℝ :=
  responseConvolution
    (responseConvolution (responseConvolution pulse roughness) heightDensity)
    snowScattering

/-- Eq. (4) from the stated serial radar-stage coupling. Each stage's
impulse response is a physical input; associating four stages as written
does not infer their kernel shapes from Maxwell's equations. -/
theorem equation_4_from_serial_response_coupling
    (pulse roughness heightDensity snowScattering : ℝ → ℝ)
    (firstStage secondStage measuredWaveform : ℝ → ℝ)
    (firstCoupling : firstStage = responseConvolution pulse roughness)
    (secondCoupling : secondStage =
      responseConvolution firstStage heightDensity)
    (snowCoupling : measuredWaveform =
      responseConvolution secondStage snowScattering) :
    measuredWaveform = waveform pulse roughness heightDensity
      snowScattering := by
  rw [snowCoupling, secondCoupling, firstCoupling]
  rfl

/-- The declared Eq. (4) model has zero return when its snow-scattering
response is zero. This is a consistency theorem, not a scattering derivation. -/
theorem equation_4_zero_scattering_response
    (pulse roughness heightDensity : ℝ → ℝ) (delay : ℝ) :
    waveform pulse roughness heightDensity (fun _ => 0) delay = 0 := by
  simp [waveform, responseConvolution]

/-- Convolution is linear in its incident waveform when both integrands
are integrable. This is one check on the Eq. (4) LTI-response premise. -/
theorem equation_4_linear_incident_response
    (first second response : ℝ → ℝ) (delay : ℝ)
    (firstIntegrable : Integrable (fun shift : ℝ =>
      first shift * response (delay - shift)))
    (secondIntegrable : Integrable (fun shift : ℝ =>
      second shift * response (delay - shift))) :
    responseConvolution (fun shift => first shift + second shift)
      response delay =
    responseConvolution first response delay +
      responseConvolution second response delay := by
  unfold responseConvolution
  have hintegrand :
      (fun shift : ℝ => (first shift + second shift) *
        response (delay - shift)) =
      (fun shift : ℝ => first shift * response (delay - shift) +
        second shift * response (delay - shift)) := by
    funext shift
    ring
  rw [hintegrand]
  exact integral_add firstIntegrable secondIntegrable

/-- Physical PDF p. 5, Eq. (6): correction terms are added to the raw
satellite range. -/
def correctedRange (rawRange retrackingCorrection geophysicalCorrection : ℝ) : ℝ :=
  rawRange + retrackingCorrection + geophysicalCorrection

/-- Physical PDF p. 5, Eq. (5): surface elevation is altitude minus the
corrected satellite-to-surface range. -/
def surfaceElevation (altitude rawRange retrackingCorrection
    geophysicalCorrection : ℝ) : ℝ :=
  altitude - correctedRange rawRange retrackingCorrection geophysicalCorrection

/-- Eqs. (5)–(6) together give the explicit correction chain. -/
theorem equations_5_6_corrected_elevation
    (altitude rawRange retrackingCorrection geophysicalCorrection : ℝ) :
    surfaceElevation altitude rawRange retrackingCorrection
      geophysicalCorrection =
    altitude - rawRange - retrackingCorrection - geophysicalCorrection := by
  unfold surfaceElevation correctedRange
  ring

/-- Physical PDF p. 6, section 3.3 and Fig. 2: daily densities are
linearly interpolated between seasonal midpoint values. The fraction is
elapsed time divided by the interval duration. -/
def interpolatedDensity (first second fraction : ℝ) : ℝ :=
  (1 - fraction) * first + fraction * second

theorem seasonal_density_interpolation_endpoints (first second : ℝ) :
    interpolatedDensity first second 0 = first ∧
    interpolatedDensity first second 1 = second := by
  simp [interpolatedDensity]

/-- Interpolation remains between the two seasonal densities for a
fraction in `[0,1]`. -/
theorem seasonal_density_interpolation_bounds
    (first second fraction : ℝ)
    (firstLESecond : first ≤ second)
    (fractionNonnegative : 0 ≤ fraction)
    (fractionAtMostOne : fraction ≤ 1) :
    first ≤ interpolatedDensity first second fraction ∧
    interpolatedDensity first second fraction ≤ second := by
  unfold interpolatedDensity
  constructor
  · have h := mul_nonneg fractionNonnegative (sub_nonneg.mpr firstLESecond)
    nlinarith
  · have h := mul_nonneg (sub_nonneg.mpr fractionAtMostOne)
      (sub_nonneg.mpr firstLESecond)
    nlinarith

/-- Physical PDF p. 4, section 2: cells below 50% concentration are
excluded; retained cell area is concentration times the grid-cell area. -/
noncomputable def retainedCellIceArea
    {Cell : Type*} (concentration cellArea : Cell → ℝ) (cell : Cell) : ℝ :=
  if 1 / 2 ≤ concentration cell then concentration cell * cellArea cell else 0

noncomputable def regionalIceArea
    {Cell : Type*} (cells : Finset Cell)
    (concentration cellArea : Cell → ℝ) : ℝ :=
  ∑ cell ∈ cells, retainedCellIceArea concentration cellArea cell

theorem regional_ice_area_nonnegative
    {Cell : Type*} (cells : Finset Cell)
    (concentration cellArea : Cell → ℝ)
    (concentrationNonnegative : ∀ cell, 0 ≤ concentration cell)
    (cellAreaNonnegative : ∀ cell, 0 ≤ cellArea cell) :
    0 ≤ regionalIceArea cells concentration cellArea := by
  unfold regionalIceArea
  apply Finset.sum_nonneg
  intro cell _
  unfold retainedCellIceArea
  split_ifs
  · exact mul_nonneg (concentrationNonnegative cell)
      (cellAreaNonnegative cell)
  · exact le_refl 0

theorem regional_ice_area_bounded_by_grid_area
    {Cell : Type*} (cells : Finset Cell)
    (concentration cellArea : Cell → ℝ)
    (concentrationAtMostOne : ∀ cell, concentration cell ≤ 1)
    (cellAreaNonnegative : ∀ cell, 0 ≤ cellArea cell) :
    regionalIceArea cells concentration cellArea ≤
      ∑ cell ∈ cells, cellArea cell := by
  unfold regionalIceArea
  apply Finset.sum_le_sum
  intro cell _
  unfold retainedCellIceArea
  split_ifs
  · have h := mul_nonneg
      (sub_nonneg.mpr (concentrationAtMostOne cell))
      (cellAreaNonnegative cell)
    nlinarith
  · exact cellAreaNonnegative cell

/-- Physical PDF pp. 6 and 13: the published regional-volume estimator
multiplies concentration-weighted area by a reported regional mean thickness.
The mean is stated to be unweighted by ice area. -/
def regionalVolumeEstimator (iceArea meanThickness : ℝ) : ℝ :=
  iceArea * meanThickness

/-- The estimator differs from a cellwise thickness integral by this exact
residual. Nothing in the paper's unweighted mean forces it to vanish. -/
theorem unweighted_mean_volume_estimator_residual
    {Cell : Type*} (cells : Finset Cell)
    (concentration cellArea thickness : Cell → ℝ)
    (meanThickness : ℝ) :
    regionalVolumeEstimator
        (regionalIceArea cells concentration cellArea) meanThickness -
      (∑ cell ∈ cells,
        retainedCellIceArea concentration cellArea cell * thickness cell) =
    ∑ cell ∈ cells,
      retainedCellIceArea concentration cellArea cell *
        (meanThickness - thickness cell) := by
  unfold regionalVolumeEstimator regionalIceArea
  simp only [Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro cell _
  ring

/-- Physical PDF p. 14, Figure 9: the pan-Antarctic volume is the sum of
six sector volume estimators. This identity shows exactly when summing
sector products differs from multiplying total area by one basin mean. -/
theorem sector_volume_sum_minus_basin_product
    {Region : Type*} (regions : Finset Region)
    (iceArea meanThickness : Region → ℝ) (basinMeanThickness : ℝ) :
    (∑ region ∈ regions,
      regionalVolumeEstimator (iceArea region) (meanThickness region)) -
      (∑ region ∈ regions, iceArea region) * basinMeanThickness =
    ∑ region ∈ regions,
      iceArea region * (meanThickness region - basinMeanThickness) := by
  unfold regionalVolumeEstimator
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro region _
  ring

/-- Eq. (2) has exact linear sensitivity to snow freeboard. -/
theorem equation_7_snow_freeboard_increment
    (waterDensity iceDensity snowDensity snowFreeboard snowDepth increment : ℝ)
    (densityGap : waterDensity - iceDensity ≠ 0) :
    fromSnowFreeboard waterDensity iceDensity snowDensity
        (snowFreeboard + increment) snowDepth -
      fromSnowFreeboard waterDensity iceDensity snowDensity
        snowFreeboard snowDepth =
      waterDensity / (waterDensity - iceDensity) * increment := by
  unfold fromSnowFreeboard
  field_simp [densityGap]
  ring

/-- Eq. (2) has exact linear sensitivity to snow depth. Its coefficient
is the difference of the two density fractions printed in Eq. (7). -/
theorem equation_7_snow_depth_increment
    (waterDensity iceDensity snowDensity snowFreeboard snowDepth increment : ℝ)
    (densityGap : waterDensity - iceDensity ≠ 0) :
    fromSnowFreeboard waterDensity iceDensity snowDensity
        snowFreeboard (snowDepth + increment) -
      fromSnowFreeboard waterDensity iceDensity snowDensity
        snowFreeboard snowDepth =
      (snowDensity / (waterDensity - iceDensity) -
        waterDensity / (waterDensity - iceDensity)) * increment := by
  unfold fromSnowFreeboard
  field_simp [densityGap]
  ring

/-- Eq. (2) has exact linear sensitivity to snow density. -/
theorem equation_7_snow_density_increment
    (waterDensity iceDensity snowDensity snowFreeboard snowDepth increment : ℝ)
    (densityGap : waterDensity - iceDensity ≠ 0) :
    fromSnowFreeboard waterDensity iceDensity (snowDensity + increment)
        snowFreeboard snowDepth -
      fromSnowFreeboard waterDensity iceDensity snowDensity
        snowFreeboard snowDepth =
      snowDepth / (waterDensity - iceDensity) * increment := by
  unfold fromSnowFreeboard
  field_simp [densityGap]
  ring

/-- Ice-density sensitivity is nonlinear. This exact increment identity
shows the denominator that Eq. (7)'s first-order propagation omits. -/
theorem equation_7_ice_density_exact_increment
    (waterDensity iceDensity snowDensity snowFreeboard snowDepth increment : ℝ)
    (densityGap : waterDensity - iceDensity ≠ 0)
    (shiftedGap : waterDensity - (iceDensity + increment) ≠ 0) :
    fromSnowFreeboard waterDensity (iceDensity + increment) snowDensity
        snowFreeboard snowDepth -
      fromSnowFreeboard waterDensity iceDensity snowDensity
        snowFreeboard snowDepth =
      (waterDensity * snowFreeboard +
        (snowDensity - waterDensity) * snowDepth) * increment /
      ((waterDensity - iceDensity) *
        (waterDensity - (iceDensity + increment))) := by
  unfold fromSnowFreeboard
  field_simp [densityGap, shiftedGap]
  ring

/-- The omitted second-order term in Eq. (7)'s ice-density linearization
is exact; no assumption of smallness is smuggled into the theorem. -/
theorem equation_7_ice_density_linearization_residual
    (waterDensity iceDensity snowDensity snowFreeboard snowDepth increment : ℝ)
    (densityGap : waterDensity - iceDensity ≠ 0)
    (shiftedGap : waterDensity - (iceDensity + increment) ≠ 0) :
    (fromSnowFreeboard waterDensity (iceDensity + increment) snowDensity
        snowFreeboard snowDepth -
      fromSnowFreeboard waterDensity iceDensity snowDensity
        snowFreeboard snowDepth) -
      (waterDensity * snowFreeboard +
        (snowDensity - waterDensity) * snowDepth) /
        (waterDensity - iceDensity) ^ 2 * increment =
      (waterDensity * snowFreeboard +
        (snowDensity - waterDensity) * snowDepth) * increment ^ 2 /
      ((waterDensity - iceDensity) ^ 2 *
        (waterDensity - (iceDensity + increment))) := by
  unfold fromSnowFreeboard
  field_simp [densityGap, shiftedGap]
  ring

/-- For any finite weighted ensemble, the mean square of three linearized
error channels equals three variance terms plus all three cross moments.
This identity requires no Gaussian assumption. -/
theorem three_channel_squared_error_decomposition
    {Sample : Type*} (samples : Finset Sample)
    (weight depthError snowDensityError iceDensityError : Sample → ℝ)
    (depthSlope snowDensitySlope iceDensitySlope : ℝ) :
    (∑ s ∈ samples, weight s *
      (depthSlope * depthError s +
        snowDensitySlope * snowDensityError s +
        iceDensitySlope * iceDensityError s) ^ 2) =
      depthSlope ^ 2 * (∑ s ∈ samples, weight s * depthError s ^ 2) +
      snowDensitySlope ^ 2 *
        (∑ s ∈ samples, weight s * snowDensityError s ^ 2) +
      iceDensitySlope ^ 2 *
        (∑ s ∈ samples, weight s * iceDensityError s ^ 2) +
      2 * depthSlope * snowDensitySlope *
        (∑ s ∈ samples, weight s * depthError s * snowDensityError s) +
      2 * depthSlope * iceDensitySlope *
        (∑ s ∈ samples, weight s * depthError s * iceDensityError s) +
      2 * snowDensitySlope * iceDensitySlope *
        (∑ s ∈ samples, weight s * snowDensityError s * iceDensityError s) := by
  calc
    _ = ∑ s ∈ samples, (
          depthSlope ^ 2 * (weight s * depthError s ^ 2) +
          snowDensitySlope ^ 2 * (weight s * snowDensityError s ^ 2) +
          iceDensitySlope ^ 2 * (weight s * iceDensityError s ^ 2) +
          2 * depthSlope * snowDensitySlope *
            (weight s * depthError s * snowDensityError s) +
          2 * depthSlope * iceDensitySlope *
            (weight s * depthError s * iceDensityError s) +
          2 * snowDensitySlope * iceDensitySlope *
            (weight s * snowDensityError s * iceDensityError s)) := by
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- For normalized finite-sample weights, the cross moment is the centered
covariance plus the product of the two error means. Thus zero covariance
alone does not remove a cross term when systematic biases remain. This
identity applies to the uncertainty quadratures in Eqs. (7) and (8). -/
theorem weighted_cross_moment_eq_covariance_plus_bias_product
    {Sample : Type*} (samples : Finset Sample)
    (weight firstError secondError : Sample → ℝ)
    (firstMean secondMean : ℝ)
    (weightTotal : (∑ s ∈ samples, weight s) = 1)
    (firstMeanIdentity :
      (∑ s ∈ samples, weight s * firstError s) = firstMean)
    (secondMeanIdentity :
      (∑ s ∈ samples, weight s * secondError s) = secondMean) :
    (∑ s ∈ samples, weight s * firstError s * secondError s) =
      (∑ s ∈ samples, weight s *
        (firstError s - firstMean) * (secondError s - secondMean)) +
      firstMean * secondMean := by
  calc
    _ = ∑ s ∈ samples,
        (weight s * (firstError s - firstMean) *
          (secondError s - secondMean) +
         secondMean * (weight s * firstError s) +
         firstMean * (weight s * secondError s) -
         firstMean * secondMean * weight s) := by
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      rw [weightTotal, firstMeanIdentity, secondMeanIdentity]
      ring

/-- A vanishing centered covariance removes a quadrature cross term only
when the corresponding product of error means also vanishes. -/
theorem weighted_cross_moment_zero_of_covariance_and_bias_product_zero
    {Sample : Type*} (samples : Finset Sample)
    (weight firstError secondError : Sample → ℝ)
    (firstMean secondMean : ℝ)
    (weightTotal : (∑ s ∈ samples, weight s) = 1)
    (firstMeanIdentity :
      (∑ s ∈ samples, weight s * firstError s) = firstMean)
    (secondMeanIdentity :
      (∑ s ∈ samples, weight s * secondError s) = secondMean)
    (covarianceZero :
      (∑ s ∈ samples, weight s *
        (firstError s - firstMean) * (secondError s - secondMean)) = 0)
    (biasProductZero : firstMean * secondMean = 0) :
    (∑ s ∈ samples, weight s * firstError s * secondError s) = 0 := by
  rw [weighted_cross_moment_eq_covariance_plus_bias_product samples weight
    firstError secondError firstMean secondMean weightTotal
    firstMeanIdentity secondMeanIdentity, covarianceZero, biasProductZero]
  ring

noncomputable def eq7DepthSlope
    (waterDensity iceDensity snowDensity : ℝ) : ℝ :=
  snowDensity / (waterDensity - iceDensity) -
    waterDensity / (waterDensity - iceDensity)

noncomputable def eq7SnowDensitySlope
    (waterDensity iceDensity snowDepth : ℝ) : ℝ :=
  snowDepth / (waterDensity - iceDensity)

noncomputable def eq7IceDensitySlope
    (waterDensity iceDensity snowDensity snowFreeboard snowDepth : ℝ) : ℝ :=
  snowFreeboard * waterDensity / (waterDensity - iceDensity) ^ 2 +
    snowDepth * snowDensity / (waterDensity - iceDensity) ^ 2 -
    snowDepth * waterDensity / (waterDensity - iceDensity) ^ 2

/-- The last printed coefficient in Eq. (7) is the first-order ice-density
sensitivity appearing in the exact finite increment above. -/
theorem equation_7_printed_ice_density_slope
    (waterDensity iceDensity snowDensity snowFreeboard snowDepth : ℝ)
    (densityGap : waterDensity - iceDensity ≠ 0) :
    eq7IceDensitySlope waterDensity iceDensity snowDensity snowFreeboard
      snowDepth =
    (waterDensity * snowFreeboard +
      (snowDensity - waterDensity) * snowDepth) /
      (waterDensity - iceDensity) ^ 2 := by
  unfold eq7IceDensitySlope
  field_simp [densityGap]
  ring

/-- The squared systematic thickness uncertainty printed as Eq. (7).
Snow-freeboard error and cross-channel covariance are absent from this
published formula, so using it is conditional on those modeling choices. -/
noncomputable def equation7ReportedVariance
    (waterDensity iceDensity snowDensity snowFreeboard snowDepth
      depthSigma snowDensitySigma iceDensitySigma : ℝ) : ℝ :=
  depthSigma ^ 2 *
      (eq7DepthSlope waterDensity iceDensity snowDensity) ^ 2 +
  snowDensitySigma ^ 2 *
      (eq7SnowDensitySlope waterDensity iceDensity snowDepth) ^ 2 +
  iceDensitySigma ^ 2 *
      (eq7IceDensitySlope waterDensity iceDensity snowDensity
        snowFreeboard snowDepth) ^ 2

/-- Eq. (7) follows from Eq. (2)'s three retained first-order sensitivities
when their pairwise weighted cross moments vanish. The paper's treatment of
systematic spatial correlation does not itself establish these premises. -/
theorem equation_7_from_zero_cross_channel_moments
    {Sample : Type*} (samples : Finset Sample)
    (weight depthError snowDensityError iceDensityError : Sample → ℝ)
    (waterDensity iceDensity snowDensity snowFreeboard snowDepth
      depthSigma snowDensitySigma iceDensitySigma : ℝ)
    (depthMoment :
      (∑ s ∈ samples, weight s * depthError s ^ 2) = depthSigma ^ 2)
    (snowDensityMoment :
      (∑ s ∈ samples, weight s * snowDensityError s ^ 2) =
        snowDensitySigma ^ 2)
    (iceDensityMoment :
      (∑ s ∈ samples, weight s * iceDensityError s ^ 2) =
        iceDensitySigma ^ 2)
    (depthSnowCross :
      (∑ s ∈ samples, weight s * depthError s * snowDensityError s) = 0)
    (depthIceCross :
      (∑ s ∈ samples, weight s * depthError s * iceDensityError s) = 0)
    (snowIceCross :
      (∑ s ∈ samples, weight s * snowDensityError s * iceDensityError s) = 0) :
    (∑ s ∈ samples, weight s *
      (eq7DepthSlope waterDensity iceDensity snowDensity * depthError s +
        eq7SnowDensitySlope waterDensity iceDensity snowDepth *
          snowDensityError s +
        eq7IceDensitySlope waterDensity iceDensity snowDensity snowFreeboard
          snowDepth * iceDensityError s) ^ 2) =
      equation7ReportedVariance waterDensity iceDensity snowDensity
        snowFreeboard snowDepth depthSigma snowDensitySigma iceDensitySigma := by
  rw [three_channel_squared_error_decomposition,
      depthMoment, snowDensityMoment, iceDensityMoment,
      depthSnowCross, depthIceCross, snowIceCross]
  simp [equation7ReportedVariance]
  ring

/-- Eq. (7) from normalized finite-sample uncertainties and zero centered
covariances, with the additional bias-product conditions needed to make
their raw cross moments vanish. This exposes the statistical assumptions
behind the paper's quadrature instead of assuming pointwise error products
vanish. -/
theorem equation_7_from_zero_covariance_and_bias_products
    {Sample : Type*} (samples : Finset Sample)
    (weight depthError snowDensityError iceDensityError : Sample → ℝ)
    (waterDensity iceDensity snowDensity snowFreeboard snowDepth
      depthSigma snowDensitySigma iceDensitySigma
      depthMean snowDensityMean iceDensityMean : ℝ)
    (weightTotal : (∑ s ∈ samples, weight s) = 1)
    (depthMeanIdentity :
      (∑ s ∈ samples, weight s * depthError s) = depthMean)
    (snowDensityMeanIdentity :
      (∑ s ∈ samples, weight s * snowDensityError s) = snowDensityMean)
    (iceDensityMeanIdentity :
      (∑ s ∈ samples, weight s * iceDensityError s) = iceDensityMean)
    (depthMoment :
      (∑ s ∈ samples, weight s * depthError s ^ 2) = depthSigma ^ 2)
    (snowDensityMoment :
      (∑ s ∈ samples, weight s * snowDensityError s ^ 2) =
        snowDensitySigma ^ 2)
    (iceDensityMoment :
      (∑ s ∈ samples, weight s * iceDensityError s ^ 2) =
        iceDensitySigma ^ 2)
    (depthSnowCovarianceZero :
      (∑ s ∈ samples, weight s * (depthError s - depthMean) *
        (snowDensityError s - snowDensityMean)) = 0)
    (depthIceCovarianceZero :
      (∑ s ∈ samples, weight s * (depthError s - depthMean) *
        (iceDensityError s - iceDensityMean)) = 0)
    (snowIceCovarianceZero :
      (∑ s ∈ samples, weight s *
        (snowDensityError s - snowDensityMean) *
        (iceDensityError s - iceDensityMean)) = 0)
    (depthSnowBiasProductZero : depthMean * snowDensityMean = 0)
    (depthIceBiasProductZero : depthMean * iceDensityMean = 0)
    (snowIceBiasProductZero : snowDensityMean * iceDensityMean = 0) :
    (∑ s ∈ samples, weight s *
      (eq7DepthSlope waterDensity iceDensity snowDensity * depthError s +
        eq7SnowDensitySlope waterDensity iceDensity snowDepth *
          snowDensityError s +
        eq7IceDensitySlope waterDensity iceDensity snowDensity snowFreeboard
          snowDepth * iceDensityError s) ^ 2) =
      equation7ReportedVariance waterDensity iceDensity snowDensity
        snowFreeboard snowDepth depthSigma snowDensitySigma iceDensitySigma := by
  have depthSnowCross :=
    weighted_cross_moment_zero_of_covariance_and_bias_product_zero
      samples weight depthError snowDensityError depthMean snowDensityMean
      weightTotal depthMeanIdentity snowDensityMeanIdentity
      depthSnowCovarianceZero depthSnowBiasProductZero
  have depthIceCross :=
    weighted_cross_moment_zero_of_covariance_and_bias_product_zero
      samples weight depthError iceDensityError depthMean iceDensityMean
      weightTotal depthMeanIdentity iceDensityMeanIdentity
      depthIceCovarianceZero depthIceBiasProductZero
  have snowIceCross :=
    weighted_cross_moment_zero_of_covariance_and_bias_product_zero
      samples weight snowDensityError iceDensityError snowDensityMean
      iceDensityMean weightTotal snowDensityMeanIdentity
      iceDensityMeanIdentity snowIceCovarianceZero snowIceBiasProductZero
  exact equation_7_from_zero_cross_channel_moments samples weight
    depthError snowDensityError iceDensityError waterDensity iceDensity
    snowDensity snowFreeboard snowDepth depthSigma snowDensitySigma
    iceDensitySigma depthMoment snowDensityMoment iceDensityMoment
    depthSnowCross depthIceCross snowIceCross

/-- The volume product contains a second-order area-by-thickness error
term. Eq. (8) uses only the first-order fractional terms. -/
theorem equation_8_exact_volume_fractional_error
    (area thickness areaError thicknessError : ℝ)
    (areaNonzero : area ≠ 0) (thicknessNonzero : thickness ≠ 0) :
    ((area + areaError) * (thickness + thicknessError) -
        area * thickness) / (area * thickness) =
      thicknessError / thickness + areaError / area +
        areaError * thicknessError / (area * thickness) := by
  field_simp [areaNonzero, thicknessNonzero]
  ring

/-- In the physically positive area/thickness regime, the denominator
`|V|` printed in Eq. (8) equals the product `area*thickness`. -/
theorem equation_8_positive_volume_absolute_value
    (area thickness : ℝ) (areaPositive : 0 < area)
    (thicknessPositive : 0 < thickness) :
    |area * thickness| = area * thickness := by
  exact abs_of_pos (mul_pos areaPositive thicknessPositive)

/-- Exact two-channel squared-error decomposition, including covariance. -/
theorem two_channel_squared_error_decomposition
    {Sample : Type*} (samples : Finset Sample)
    (weight thicknessFractionError areaFractionError : Sample → ℝ) :
    (∑ s ∈ samples, weight s *
      (thicknessFractionError s + areaFractionError s) ^ 2) =
    (∑ s ∈ samples, weight s * thicknessFractionError s ^ 2) +
    (∑ s ∈ samples, weight s * areaFractionError s ^ 2) +
    2 * (∑ s ∈ samples,
      weight s * thicknessFractionError s * areaFractionError s) := by
  calc
    _ = ∑ s ∈ samples, (
      weight s * thicknessFractionError s ^ 2 +
      weight s * areaFractionError s ^ 2 +
      2 * weight s * thicknessFractionError s * areaFractionError s) := by
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [mul_comm 2 (∑ s ∈ samples,
        weight s * thicknessFractionError s * areaFractionError s)]
      rw [Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      ring

/-- Eq. (8) is the root mean square of *linearized* independent
fractional area and thickness errors. Pairwise zero cross moment is
required; the exact volume-product residual above remains separate. -/
theorem equation_8_from_zero_cross_fractional_errors
    {Sample : Type*} (samples : Finset Sample)
    (weight thicknessFractionError areaFractionError : Sample → ℝ)
    (thicknessFractionSigma areaFractionSigma : ℝ)
    (thicknessMoment :
      (∑ s ∈ samples, weight s * thicknessFractionError s ^ 2) =
        thicknessFractionSigma ^ 2)
    (areaMoment :
      (∑ s ∈ samples, weight s * areaFractionError s ^ 2) =
        areaFractionSigma ^ 2)
    (crossMoment :
      (∑ s ∈ samples,
        weight s * thicknessFractionError s * areaFractionError s) = 0) :
    Real.sqrt (∑ s ∈ samples, weight s *
      (thicknessFractionError s + areaFractionError s) ^ 2) =
    Real.sqrt (thicknessFractionSigma ^ 2 + areaFractionSigma ^ 2) := by
  rw [two_channel_squared_error_decomposition,
      thicknessMoment, areaMoment, crossMoment]
  simp

/-- Eq. (8)'s first-order fractional RMS from a normalized sample ensemble.
Zero centered area/thickness covariance is sufficient only together with
zero product of their fractional-error means. The second-order product
error remains an independent approximation recorded above. -/
theorem equation_8_from_zero_covariance_and_bias_product
    {Sample : Type*} (samples : Finset Sample)
    (weight thicknessFractionError areaFractionError : Sample → ℝ)
    (thicknessFractionSigma areaFractionSigma
      thicknessFractionMean areaFractionMean : ℝ)
    (weightTotal : (∑ s ∈ samples, weight s) = 1)
    (thicknessMeanIdentity :
      (∑ s ∈ samples, weight s * thicknessFractionError s) =
        thicknessFractionMean)
    (areaMeanIdentity :
      (∑ s ∈ samples, weight s * areaFractionError s) = areaFractionMean)
    (thicknessMoment :
      (∑ s ∈ samples, weight s * thicknessFractionError s ^ 2) =
        thicknessFractionSigma ^ 2)
    (areaMoment :
      (∑ s ∈ samples, weight s * areaFractionError s ^ 2) =
        areaFractionSigma ^ 2)
    (covarianceZero :
      (∑ s ∈ samples, weight s *
        (thicknessFractionError s - thicknessFractionMean) *
        (areaFractionError s - areaFractionMean)) = 0)
    (biasProductZero : thicknessFractionMean * areaFractionMean = 0) :
    Real.sqrt (∑ s ∈ samples, weight s *
      (thicknessFractionError s + areaFractionError s) ^ 2) =
    Real.sqrt (thicknessFractionSigma ^ 2 + areaFractionSigma ^ 2) := by
  have crossMoment :=
    weighted_cross_moment_zero_of_covariance_and_bias_product_zero
      samples weight thicknessFractionError areaFractionError
      thicknessFractionMean areaFractionMean weightTotal
      thicknessMeanIdentity areaMeanIdentity covarianceZero biasProductZero
  exact equation_8_from_zero_cross_fractional_errors samples weight
    thicknessFractionError areaFractionError thicknessFractionSigma
    areaFractionSigma thicknessMoment areaMoment crossMoment

/-- Physical PDF p. 8, Eq. (8) in the paper's exact printed variables.
The numerator is the quadrature of the two first-order product
sensitivities; the exact product perturbation retains a second-order term
in `equation_8_exact_volume_fractional_error`. -/
theorem equation_8_printed_fractional_volume_uncertainty
    (area thickness areaSigma thicknessSigma : ℝ)
    (areaPositive : 0 < area) (thicknessPositive : 0 < thickness) :
    Real.sqrt ((area * thicknessSigma) ^ 2 +
      (thickness * areaSigma) ^ 2) / |area * thickness| =
    Real.sqrt ((thicknessSigma / thickness) ^ 2 +
      (areaSigma / area) ^ 2) := by
  have hpositive : 0 < area * thickness :=
    mul_pos areaPositive thicknessPositive
  have hnonnegative :
      0 ≤ (area * thicknessSigma) ^ 2 +
        (thickness * areaSigma) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hratio :
      ((area * thicknessSigma) ^ 2 +
        (thickness * areaSigma) ^ 2) / (area * thickness) ^ 2 =
      (thicknessSigma / thickness) ^ 2 +
        (areaSigma / area) ^ 2 := by
    have ha : area ≠ 0 := ne_of_gt areaPositive
    have ht : thickness ≠ 0 := ne_of_gt thicknessPositive
    field_simp [ha, ht]
  calc
    _ = Real.sqrt ((area * thicknessSigma) ^ 2 +
          (thickness * areaSigma) ^ 2) /
        Real.sqrt ((area * thickness) ^ 2) := by
          rw [Real.sqrt_sq hpositive.le, abs_of_pos hpositive]
    _ = Real.sqrt (((area * thicknessSigma) ^ 2 +
          (thickness * areaSigma) ^ 2) / (area * thickness) ^ 2) := by
          rw [Real.sqrt_div hnonnegative]
    _ = _ := by rw [hratio]

#print axioms equation_1_from_conservative_mass_and_vertical_momentum
#print axioms pressure_from_static_momentum_gradient
#print axioms equation_1_from_pressure_gradient_and_static_momentum
#print axioms equation_1_ice_freeboard_from_force_balance
#print axioms equation_2_snow_freeboard_from_force_balance
#print axioms equation_3_zero_ice_freeboard
#print axioms equation_4_zero_scattering_response
#print axioms equation_4_from_serial_response_coupling
#print axioms equation_4_linear_incident_response
#print axioms equations_5_6_corrected_elevation
#print axioms seasonal_density_interpolation_endpoints
#print axioms seasonal_density_interpolation_bounds
#print axioms regional_ice_area_nonnegative
#print axioms regional_ice_area_bounded_by_grid_area
#print axioms unweighted_mean_volume_estimator_residual
#print axioms sector_volume_sum_minus_basin_product
#print axioms equation_7_snow_freeboard_increment
#print axioms equation_7_snow_depth_increment
#print axioms equation_7_snow_density_increment
#print axioms equation_7_ice_density_exact_increment
#print axioms equation_7_ice_density_linearization_residual
#print axioms three_channel_squared_error_decomposition
#print axioms equation_7_printed_ice_density_slope
#print axioms weighted_cross_moment_eq_covariance_plus_bias_product
#print axioms weighted_cross_moment_zero_of_covariance_and_bias_product_zero
#print axioms equation_7_from_zero_cross_channel_moments
#print axioms equation_7_from_zero_covariance_and_bias_products
#print axioms equation_8_exact_volume_fractional_error
#print axioms equation_8_positive_volume_absolute_value
#print axioms two_channel_squared_error_decomposition
#print axioms equation_8_from_zero_cross_fractional_errors
#print axioms equation_8_from_zero_covariance_and_bias_product
#print axioms equation_8_printed_fractional_volume_uncertainty

end GeoLean.SeaIce.Fons2023Mathematics
