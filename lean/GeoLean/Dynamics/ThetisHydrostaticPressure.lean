import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import GeoLean.Continuum.MovingUpperLimit

/-!
# Thetis hydrostatic pressure and momentum reduction

Kärnä et al., Geoscientific Model Development 11 (2018) 4359–4382,
physical PDF page 3, equations (1)–(4). The printed 3D domain spans the
seafloor `z = -h(x,y)` to the free surface `z = η(x,y)`, with reference
density `ρ₀ > 0` and density anomaly `ρ'`. Equation (3) defines the
baroclinic head as the vertical anomaly integral divided by `ρ₀`.

At fixed depth and along either horizontal coordinate, the scalar functions
below encode the vertically integrated hydrostatic pressure relation. The
derivative theorem shows equation (2) componentwise. The final theorem uses
equations (1) and (2) plus the paper's explicit neglect of atmospheric
pressure to yield the algebraic form of equation (4).

Conservative mass and vertical momentum equations are explicit core-physics
premises. Componentwise product rules prove the advective momentum form;
zero vertical material acceleration and vertical viscous force define the
exact hydrostatic model regime. Their reduction to vertical balance, and the
implication from vertical balance and surface pressure to column pressure,
are proved below.
The density column is constructed as a definite integral under continuity,
and its reference/anomaly decomposition is proved. Horizontal differentiation
of the moving-surface anomaly integral is also proved under explicit local
measurability, integrability, domination and boundary-continuity premises.
Derivation of the conservative momentum equation from a weak or microscopic
law, physical adequacy of the hydrostatic regime, tracer closure, DG spatial
operators and time-stepping error remain obligations.
-/

namespace GeoLean.Dynamics.ThetisHydrostaticPressure

noncomputable def baroclinicHead (referenceDensity : ℝ)
    (anomalyColumnIntegral : ℝ → ℝ) (x : ℝ) : ℝ :=
  anomalyColumnIntegral x / referenceDensity

noncomputable def columnPressure (referenceDensity gravity depth : ℝ)
    (surface anomalyColumnIntegral atmosphere : ℝ → ℝ) (x : ℝ) : ℝ :=
  atmosphere x + referenceDensity * gravity * (surface x - depth) +
    gravity * anomalyColumnIntegral x

/-- The density column above a fixed depth, integrated to the free surface.
This is the actual integral used in the source's Eq. (3), before its split
into constant reference density and an anomaly. -/
noncomputable def densityColumnIntegral (surface : ℝ)
    (density : ℝ → ℝ) (depth : ℝ) : ℝ :=
  ∫ z in depth..surface, density z

/-- The column integral is an analytic primitive of minus density when the
density profile is continuous. This discharges a formerly declared premise
of the vertical hydrostatic pressure argument. -/
theorem density_column_integral_derivative
    (surface depth : ℝ) (density : ℝ → ℝ)
    (hcontinuous : Continuous density) :
    HasDerivAt (densityColumnIntegral surface density)
      (-density depth) depth := by
  simpa only [densityColumnIntegral] using
    intervalIntegral.integral_hasDerivAt_left
      (hcontinuous.intervalIntegrable depth surface)
      hcontinuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hcontinuous.continuousAt

theorem density_column_integral_at_surface
    (surface : ℝ) (density : ℝ → ℝ) :
    densityColumnIntegral surface density surface = 0 := by
  simp [densityColumnIntegral]

/-- The source's density split `ρ = ρ₀ + ρ'` turns the total column
integral into a reference-depth term and the anomaly integral in Eq. (3).
The split is a composition premise; the integral identity is proved. -/
theorem density_column_integral_reference_anomaly_split
    (surface depth referenceDensity : ℝ) (anomaly : ℝ → ℝ)
    (anomalyContinuous : Continuous anomaly) :
    (∫ z in depth..surface, referenceDensity + anomaly z) =
      referenceDensity * (surface - depth) +
        ∫ z in depth..surface, anomaly z := by
  have hconst : IntervalIntegrable (fun _ : ℝ => referenceDensity)
      MeasureTheory.volume depth surface := by
    exact continuous_const.intervalIntegrable depth surface
  rw [intervalIntegral.integral_add hconst
      (anomalyContinuous.intervalIntegrable depth surface),
      intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- In the exact hydrostatic model limit, the vertical momentum equation
reduces to the vertical pressure balance. The omitted inertia and viscous
force are explicit regime premises, not identities of the full equations. -/
theorem vertical_balance_from_momentum
    (density gravity inertia verticalViscousForce pressureDerivative : ℝ)
    (verticalMomentum : density * inertia =
      -pressureDerivative - gravity * density + verticalViscousForce)
    (hydrostaticInertia : inertia = 0)
    (hydrostaticViscousForce : verticalViscousForce = 0) :
    pressureDerivative = -gravity * density := by
  rw [hydrostaticInertia, hydrostaticViscousForce] at verticalMomentum
  nlinarith

/-- Conservative mass balance removes the velocity-times-density-change
terms from conservative vertical momentum. The three product identities are
the componentwise differentiation rules for time and flux divergences.
This reusable algebra is independent of a discretization or constitutive law. -/
theorem advective_vertical_momentum_from_conservative_balances
    (density verticalVelocity densityRate horizontalMassDivergence
      verticalMassDivergence conservativeMomentumRate
      horizontalMomentumDivergence verticalMomentumDivergence
      velocityRate horizontalAdvection verticalAdvection pressureDerivative
      gravity verticalViscousForce : ℝ)
    (massConservation :
      densityRate + horizontalMassDivergence + verticalMassDivergence = 0)
    (momentumConservation :
      conservativeMomentumRate + horizontalMomentumDivergence +
        verticalMomentumDivergence =
      -pressureDerivative - gravity * density + verticalViscousForce)
    (timeProduct : conservativeMomentumRate =
      density * velocityRate + verticalVelocity * densityRate)
    (horizontalProduct : horizontalMomentumDivergence =
      density * horizontalAdvection +
        verticalVelocity * horizontalMassDivergence)
    (verticalProduct : verticalMomentumDivergence =
      density * verticalAdvection +
        verticalVelocity * verticalMassDivergence) :
    density * (velocityRate + horizontalAdvection + verticalAdvection) =
      -pressureDerivative - gravity * density + verticalViscousForce := by
  rw [timeProduct, horizontalProduct, verticalProduct] at momentumConservation
  linear_combination momentumConservation - verticalVelocity * massConservation

/-- In the exact hydrostatic limit of the conservative balances, zero
vertical material acceleration and vertical viscous force yield the vertical
pressure relation. This makes the mass-conservation step explicit. -/
theorem hydrostatic_vertical_balance_from_conservative_balances
    (density verticalVelocity densityRate horizontalMassDivergence
      verticalMassDivergence conservativeMomentumRate
      horizontalMomentumDivergence verticalMomentumDivergence
      velocityRate horizontalAdvection verticalAdvection pressureDerivative
      gravity verticalViscousForce : ℝ)
    (massConservation :
      densityRate + horizontalMassDivergence + verticalMassDivergence = 0)
    (momentumConservation :
      conservativeMomentumRate + horizontalMomentumDivergence +
        verticalMomentumDivergence =
      -pressureDerivative - gravity * density + verticalViscousForce)
    (timeProduct : conservativeMomentumRate =
      density * velocityRate + verticalVelocity * densityRate)
    (horizontalProduct : horizontalMomentumDivergence =
      density * horizontalAdvection +
        verticalVelocity * horizontalMassDivergence)
    (verticalProduct : verticalMomentumDivergence =
      density * verticalAdvection +
        verticalVelocity * verticalMassDivergence)
    (hydrostaticMaterialAcceleration :
      velocityRate + horizontalAdvection + verticalAdvection = 0)
    (hydrostaticViscousForce : verticalViscousForce = 0) :
    pressureDerivative = -gravity * density := by
  have advective := advective_vertical_momentum_from_conservative_balances
    density verticalVelocity densityRate horizontalMassDivergence
    verticalMassDivergence conservativeMomentumRate
    horizontalMomentumDivergence verticalMomentumDivergence velocityRate
    horizontalAdvection verticalAdvection pressureDerivative gravity
    verticalViscousForce massConservation momentumConservation timeProduct
    horizontalProduct verticalProduct
  rw [hydrostaticMaterialAcceleration, hydrostaticViscousForce] at advective
  nlinarith

theorem baroclinic_head_derivative
    (referenceDensity x anomalyDerivative : ℝ)
    (anomalyColumnIntegral : ℝ → ℝ)
    (anomalyDifferentiable :
      HasDerivAt anomalyColumnIntegral anomalyDerivative x) :
    deriv (baroclinicHead referenceDensity anomalyColumnIntegral) x =
      anomalyDerivative / referenceDensity := by
  have h : HasDerivAt
      (baroclinicHead referenceDensity anomalyColumnIntegral)
      (anomalyDerivative / referenceDensity) x := by
    simpa [baroclinicHead] using
      anomalyDifferentiable.div_const referenceDensity
  exact h.deriv

/-- A vertical hydrostatic balance and the free-surface pressure condition
determine the column pressure on a connected differentiability domain. The
density column integral is still a declared analytic primitive. -/
theorem column_pressure_from_vertical_balance
    (verticalDomain : Set ℝ) (pressure density columnIntegral : ℝ → ℝ)
    (gravity atmosphere surfaceLevel depth : ℝ)
    (domainOpen : IsOpen verticalDomain)
    (domainConnected : IsPreconnected verticalDomain)
    (surfaceInDomain : surfaceLevel ∈ verticalDomain)
    (depthInDomain : depth ∈ verticalDomain)
    (verticalBalance : ∀ z ∈ verticalDomain,
      HasDerivAt pressure (-gravity * density z) z)
    (columnIntegralDerivative : ∀ z ∈ verticalDomain,
      HasDerivAt columnIntegral (-density z) z)
    (surfacePressure : pressure surfaceLevel = atmosphere)
    (columnAtSurface : columnIntegral surfaceLevel = 0) :
    pressure depth = atmosphere + gravity * columnIntegral depth := by
  let model : ℝ → ℝ := fun z => atmosphere + gravity * columnIntegral z
  have modelDeriv : ∀ z ∈ verticalDomain,
      HasDerivAt model (-gravity * density z) z := by
    intro z hz
    convert ((columnIntegralDerivative z hz).const_mul gravity).const_add atmosphere using 1
    simp
  have hp : DifferentiableOn ℝ pressure verticalDomain :=
    fun z hz => (verticalBalance z hz).differentiableAt.differentiableWithinAt
  have hm : DifferentiableOn ℝ model verticalDomain :=
    fun z hz => (modelDeriv z hz).differentiableAt.differentiableWithinAt
  have derivEqual : verticalDomain.EqOn (deriv pressure) (deriv model) := by
    intro z hz
    rw [(verticalBalance z hz).deriv, (modelDeriv z hz).deriv]
  have boundaryEqual : pressure surfaceLevel = model surfaceLevel := by
    simp [model, surfacePressure, columnAtSurface]
  exact (domainOpen.eqOn_of_deriv_eq domainConnected hp hm derivEqual
    surfaceInDomain boundaryEqual) depthInDomain

/-- Field-equation-to-column chain for the exact hydrostatic regime. -/
theorem column_pressure_from_vertical_momentum
    (verticalDomain : Set ℝ)
    (pressure density columnIntegral inertia verticalViscousForce
      pressureDerivative : ℝ → ℝ)
    (gravity atmosphere surfaceLevel depth : ℝ)
    (domainOpen : IsOpen verticalDomain)
    (domainConnected : IsPreconnected verticalDomain)
    (surfaceInDomain : surfaceLevel ∈ verticalDomain)
    (depthInDomain : depth ∈ verticalDomain)
    (verticalMomentum : ∀ z ∈ verticalDomain,
      density z * inertia z =
        -pressureDerivative z - gravity * density z + verticalViscousForce z)
    (hydrostaticInertia : ∀ z ∈ verticalDomain, inertia z = 0)
    (hydrostaticViscousForce : ∀ z ∈ verticalDomain, verticalViscousForce z = 0)
    (pressureDifferentiable : ∀ z ∈ verticalDomain,
      HasDerivAt pressure (pressureDerivative z) z)
    (columnIntegralDerivative : ∀ z ∈ verticalDomain,
      HasDerivAt columnIntegral (-density z) z)
    (surfacePressure : pressure surfaceLevel = atmosphere)
    (columnAtSurface : columnIntegral surfaceLevel = 0) :
    pressure depth = atmosphere + gravity * columnIntegral depth := by
  apply column_pressure_from_vertical_balance verticalDomain pressure density
    columnIntegral gravity atmosphere surfaceLevel depth domainOpen domainConnected
    surfaceInDomain depthInDomain ?_ columnIntegralDerivative surfacePressure
    columnAtSurface
  intro z hz
  have derivativeEquation := vertical_balance_from_momentum
    (density z) gravity (inertia z) (verticalViscousForce z)
    (pressureDerivative z) (verticalMomentum z hz)
    (hydrostaticInertia z hz) (hydrostaticViscousForce z hz)
  simpa [derivativeEquation] using pressureDifferentiable z hz

/-- Vertical momentum conservation in the exact hydrostatic regime,
the free-surface pressure boundary condition, and a continuous density
profile imply the pressure column *with an actual definite integral*.
No unproved column-primitive or column-at-surface premise remains. -/
theorem column_pressure_from_vertical_momentum_and_integral
    (verticalDomain : Set ℝ)
    (pressure density inertia verticalViscousForce pressureDerivative : ℝ → ℝ)
    (gravity atmosphere surfaceLevel depth : ℝ)
    (domainOpen : IsOpen verticalDomain)
    (domainConnected : IsPreconnected verticalDomain)
    (surfaceInDomain : surfaceLevel ∈ verticalDomain)
    (depthInDomain : depth ∈ verticalDomain)
    (densityContinuous : Continuous density)
    (verticalMomentum : ∀ z ∈ verticalDomain,
      density z * inertia z =
        -pressureDerivative z - gravity * density z + verticalViscousForce z)
    (hydrostaticInertia : ∀ z ∈ verticalDomain, inertia z = 0)
    (hydrostaticViscousForce : ∀ z ∈ verticalDomain, verticalViscousForce z = 0)
    (pressureDifferentiable : ∀ z ∈ verticalDomain,
      HasDerivAt pressure (pressureDerivative z) z)
    (surfacePressure : pressure surfaceLevel = atmosphere) :
    pressure depth =
      atmosphere + gravity * ∫ z in depth..surfaceLevel, density z := by
  have result := column_pressure_from_vertical_momentum verticalDomain
    pressure density (densityColumnIntegral surfaceLevel density) inertia
    verticalViscousForce pressureDerivative gravity atmosphere surfaceLevel
    depth domainOpen domainConnected surfaceInDomain depthInDomain
    verticalMomentum hydrostaticInertia hydrostaticViscousForce
    pressureDifferentiable
    (fun z _ => density_column_integral_derivative surfaceLevel z density
      densityContinuous)
    surfacePressure (density_column_integral_at_surface surfaceLevel density)
  simpa only [densityColumnIntegral] using result

/-- Source Eq. (3)'s density decomposition now follows from the exact
hydrostatic vertical momentum regime and a continuous anomaly profile.
The reference density and anomaly relation is supplied by the paper. -/
theorem column_pressure_reference_plus_anomaly_from_momentum
    (verticalDomain : Set ℝ)
    (pressure anomaly inertia verticalViscousForce pressureDerivative : ℝ → ℝ)
    (referenceDensity gravity atmosphere surfaceLevel depth : ℝ)
    (domainOpen : IsOpen verticalDomain)
    (domainConnected : IsPreconnected verticalDomain)
    (surfaceInDomain : surfaceLevel ∈ verticalDomain)
    (depthInDomain : depth ∈ verticalDomain)
    (anomalyContinuous : Continuous anomaly)
    (verticalMomentum : ∀ z ∈ verticalDomain,
      (referenceDensity + anomaly z) * inertia z =
        -pressureDerivative z - gravity * (referenceDensity + anomaly z) +
          verticalViscousForce z)
    (hydrostaticInertia : ∀ z ∈ verticalDomain, inertia z = 0)
    (hydrostaticViscousForce : ∀ z ∈ verticalDomain, verticalViscousForce z = 0)
    (pressureDifferentiable : ∀ z ∈ verticalDomain,
      HasDerivAt pressure (pressureDerivative z) z)
    (surfacePressure : pressure surfaceLevel = atmosphere) :
    pressure depth = atmosphere +
      referenceDensity * gravity * (surfaceLevel - depth) +
      gravity * ∫ z in depth..surfaceLevel, anomaly z := by
  have densityContinuous :
      Continuous (fun z => referenceDensity + anomaly z) :=
    continuous_const.add anomalyContinuous
  have hcolumn := column_pressure_from_vertical_momentum_and_integral
    verticalDomain pressure (fun z => referenceDensity + anomaly z)
    inertia verticalViscousForce pressureDerivative gravity atmosphere
    surfaceLevel depth domainOpen domainConnected surfaceInDomain
    depthInDomain densityContinuous verticalMomentum hydrostaticInertia
    hydrostaticViscousForce pressureDifferentiable surfacePressure
  rw [density_column_integral_reference_anomaly_split surfaceLevel depth
      referenceDensity anomaly anomalyContinuous] at hcolumn
  calc
    pressure depth = atmosphere + gravity *
      (referenceDensity * (surfaceLevel - depth) +
        ∫ z in depth..surfaceLevel, anomaly z) := hcolumn
    _ = _ := by ring

/-- The complete vertical *mathematical* chain for a fixed horizontal
column: conservative mass and vertical momentum, componentwise product
rules, exact hydrostatic regime, continuous density, and surface pressure
determine the integrated pressure at any depth in the connected domain.
The physical approximation and material relation remain explicit premises. -/
theorem column_pressure_from_conservative_balances_and_integral
    (verticalDomain : Set ℝ)
    (pressure density verticalVelocity densityRate horizontalMassDivergence
      verticalMassDivergence conservativeMomentumRate
      horizontalMomentumDivergence verticalMomentumDivergence velocityRate
      horizontalAdvection verticalAdvection pressureDerivative
      verticalViscousForce : ℝ → ℝ)
    (gravity atmosphere surfaceLevel depth : ℝ)
    (domainOpen : IsOpen verticalDomain)
    (domainConnected : IsPreconnected verticalDomain)
    (surfaceInDomain : surfaceLevel ∈ verticalDomain)
    (depthInDomain : depth ∈ verticalDomain)
    (densityContinuous : Continuous density)
    (massConservation : ∀ z ∈ verticalDomain,
      densityRate z + horizontalMassDivergence z + verticalMassDivergence z = 0)
    (momentumConservation : ∀ z ∈ verticalDomain,
      conservativeMomentumRate z + horizontalMomentumDivergence z +
        verticalMomentumDivergence z =
      -pressureDerivative z - gravity * density z + verticalViscousForce z)
    (timeProduct : ∀ z ∈ verticalDomain,
      conservativeMomentumRate z =
        density z * velocityRate z + verticalVelocity z * densityRate z)
    (horizontalProduct : ∀ z ∈ verticalDomain,
      horizontalMomentumDivergence z =
        density z * horizontalAdvection z +
          verticalVelocity z * horizontalMassDivergence z)
    (verticalProduct : ∀ z ∈ verticalDomain,
      verticalMomentumDivergence z =
        density z * verticalAdvection z +
          verticalVelocity z * verticalMassDivergence z)
    (hydrostaticMaterialAcceleration : ∀ z ∈ verticalDomain,
      velocityRate z + horizontalAdvection z + verticalAdvection z = 0)
    (hydrostaticViscousForce : ∀ z ∈ verticalDomain,
      verticalViscousForce z = 0)
    (pressureDifferentiable : ∀ z ∈ verticalDomain,
      HasDerivAt pressure (pressureDerivative z) z)
    (surfacePressure : pressure surfaceLevel = atmosphere) :
    pressure depth =
      atmosphere + gravity * ∫ z in depth..surfaceLevel, density z := by
  apply column_pressure_from_vertical_balance verticalDomain pressure density
    (densityColumnIntegral surfaceLevel density) gravity atmosphere
    surfaceLevel depth domainOpen domainConnected surfaceInDomain
    depthInDomain ?_ ?_ surfacePressure ?_
  · intro z hz
    have hbalance := hydrostatic_vertical_balance_from_conservative_balances
      (density z) (verticalVelocity z) (densityRate z)
      (horizontalMassDivergence z) (verticalMassDivergence z)
      (conservativeMomentumRate z) (horizontalMomentumDivergence z)
      (verticalMomentumDivergence z) (velocityRate z)
      (horizontalAdvection z) (verticalAdvection z) (pressureDerivative z)
      gravity (verticalViscousForce z) (massConservation z hz)
      (momentumConservation z hz) (timeProduct z hz)
      (horizontalProduct z hz) (verticalProduct z hz)
      (hydrostaticMaterialAcceleration z hz) (hydrostaticViscousForce z hz)
    simpa [hbalance] using pressureDifferentiable z hz
  · intro z _
    exact density_column_integral_derivative surfaceLevel z density
      densityContinuous
  · exact density_column_integral_at_surface surfaceLevel density

theorem column_pressure_derivative
    (referenceDensity gravity depth x surfaceDerivative
      anomalyDerivative atmosphereDerivative : ℝ)
    (surface anomalyColumnIntegral atmosphere : ℝ → ℝ)
    (surfaceDifferentiable : HasDerivAt surface surfaceDerivative x)
    (anomalyDifferentiable :
      HasDerivAt anomalyColumnIntegral anomalyDerivative x)
    (atmosphereDifferentiable :
      HasDerivAt atmosphere atmosphereDerivative x) :
    deriv (columnPressure referenceDensity gravity depth surface
      anomalyColumnIntegral atmosphere) x =
      atmosphereDerivative + referenceDensity * gravity * surfaceDerivative +
        gravity * anomalyDerivative := by
  have h : HasDerivAt
      (columnPressure referenceDensity gravity depth surface
        anomalyColumnIntegral atmosphere)
      (atmosphereDerivative + referenceDensity * gravity * surfaceDerivative +
        gravity * anomalyDerivative) x := by
    convert (atmosphereDifferentiable.add
      ((surfaceDifferentiable.sub_const depth).const_mul
        (referenceDensity * gravity))).add
      (anomalyDifferentiable.const_mul gravity) using 1
  exact h.deriv

theorem horizontal_pressure_gradient_component
    (referenceDensity gravity depth x surfaceDerivative
      anomalyDerivative atmosphereDerivative : ℝ)
    (surface anomalyColumnIntegral atmosphere : ℝ → ℝ)
    (densityPositive : 0 < referenceDensity)
    (surfaceDifferentiable : HasDerivAt surface surfaceDerivative x)
    (anomalyDifferentiable :
      HasDerivAt anomalyColumnIntegral anomalyDerivative x)
    (atmosphereDifferentiable :
      HasDerivAt atmosphere atmosphereDerivative x) :
    deriv (columnPressure referenceDensity gravity depth surface
      anomalyColumnIntegral atmosphere) x / referenceDensity =
      gravity * surfaceDerivative +
      gravity * deriv (baroclinicHead referenceDensity
        anomalyColumnIntegral) x +
      atmosphereDerivative / referenceDensity := by
  rw [column_pressure_derivative referenceDensity gravity depth x
      surfaceDerivative anomalyDerivative atmosphereDerivative
      surface anomalyColumnIntegral atmosphere surfaceDifferentiable
      anomalyDifferentiable atmosphereDifferentiable,
    baroclinic_head_derivative referenceDensity x anomalyDerivative
      anomalyColumnIntegral anomalyDifferentiable]
  have densityNonzero : referenceDensity ≠ 0 := ne_of_gt densityPositive
  field_simp [densityNonzero]
  ring

/-- Eq. (2) with Eq. (3)'s anomaly column written as the actual moving
free-surface integral. The derivative of that column is proved from explicit
local regularity and domination, rather than supplied as an opaque premise. -/
theorem horizontal_pressure_gradient_component_of_moving_surface
    (lower upper referenceDensity gravity depth x radius bound surfaceRate
      atmosphereDerivative : ℝ)
    (surface atmosphere : ℝ → ℝ) (anomaly anomalyX : ℝ → ℝ → ℝ)
    (densityPositive : 0 < referenceDensity)
    (radiusPositive : 0 < radius)
    (depthMem : depth ∈ Set.Icc lower upper)
    (surfaceMem : ∀ y ∈ Metric.ball x radius, surface y ∈ Set.Icc lower upper)
    (anomalyMeasurable : ∀ y ∈ Metric.ball x radius,
      MeasureTheory.AEStronglyMeasurable (anomaly y)
        (MeasureTheory.volume.restrict (Set.Icc lower upper)))
    (anomalyIntegrable : ∀ y ∈ Metric.ball x radius,
      MeasureTheory.Integrable (anomaly y)
        (MeasureTheory.volume.restrict (Set.Icc lower upper)))
    (anomalyXMeasurable : MeasureTheory.AEStronglyMeasurable (anomalyX x)
      (MeasureTheory.volume.restrict (Set.Icc lower upper)))
    (rateBound : ∀ z ∈ Set.Icc lower upper, ∀ y ∈ Metric.ball x radius,
      ‖anomalyX y z‖ ≤ bound)
    (pointwiseDerivative : ∀ z ∈ Set.Icc lower upper,
      ∀ y ∈ Metric.ball x radius,
        HasDerivAt (fun w => anomaly w z) (anomalyX y z) y)
    (surfaceDerivative : HasDerivAt surface surfaceRate x)
    (boundaryMeasurable :
      StronglyMeasurableAtFilter (anomaly x) (nhds (surface x)))
    (boundaryContinuous : ContinuousAt (anomaly x) (surface x))
    (atmosphereDifferentiable : HasDerivAt atmosphere atmosphereDerivative x) :
    deriv (columnPressure referenceDensity gravity depth surface
      (fun y => ∫ z in depth..surface y, anomaly y z) atmosphere) x /
        referenceDensity =
      gravity * surfaceRate + gravity *
        (((∫ z in depth..surface x, anomalyX x z) +
          anomaly x (surface x) * surfaceRate) / referenceDensity) +
      atmosphereDerivative / referenceDensity := by
  have actualDerivative : HasDerivAt
      (fun y => ∫ z in depth..surface y, anomaly y z)
      ((∫ z in depth..surface x, anomalyX x z) +
        anomaly x (surface x) * surfaceRate) x :=
    GeoLean.Continuum.MovingUpperLimit.hasDerivAt_integral_moving_upper_of_dominated_loc_of_deriv_le
      lower upper depth x radius bound surfaceRate surface anomaly anomalyX
      radiusPositive depthMem surfaceMem anomalyMeasurable anomalyIntegrable
      anomalyXMeasurable rateBound pointwiseDerivative surfaceDerivative
      boundaryMeasurable boundaryContinuous
  rw [horizontal_pressure_gradient_component referenceDensity gravity depth x
      surfaceRate
      ((∫ z in depth..surface x, anomalyX x z) +
        anomaly x (surface x) * surfaceRate)
      atmosphereDerivative surface
      (fun y => ∫ z in depth..surface y, anomaly y z) atmosphere densityPositive
      surfaceDerivative actualDerivative atmosphereDifferentiable,
    baroclinic_head_derivative referenceDensity x
      ((∫ z in depth..surface x, anomalyX x z) +
        anomaly x (surface x) * surfaceRate)
      (fun y => ∫ z in depth..surface y, anomaly y z) actualDerivative]

theorem momentum_reduction_component
    (referenceDensity gravity acceleration advection verticalTransport
      coriolis surfaceGradient baroclinicGradient atmosphereGradient
      horizontalViscosity verticalViscosity pressureGradient : ℝ)
    (originalMomentum : acceleration + advection + verticalTransport +
        coriolis + pressureGradient / referenceDensity =
        horizontalViscosity + verticalViscosity)
    (hydrostaticGradient : pressureGradient / referenceDensity =
        gravity * surfaceGradient + gravity * baroclinicGradient +
          atmosphereGradient / referenceDensity)
    (atmosphereNeglected : atmosphereGradient = 0) :
    acceleration + advection + verticalTransport + coriolis +
      gravity * surfaceGradient + gravity * baroclinicGradient =
        horizontalViscosity + verticalViscosity := by
  rw [hydrostaticGradient, atmosphereNeglected] at originalMomentum
  simpa [add_assoc] using originalMomentum

/-- Source Eq. (4) on one fixed-depth horizontal slice, with the pressure
column written using the actual moving free-surface anomaly integral. The
horizontal pressure gradient is supplied by Eq. (2), including the integral
and moving-boundary contributions from Eq. (3); substituting it into the
original horizontal momentum component and neglecting atmospheric pressure
gives the surface and baroclinic gradients below. This componentwise scalar
statement is not a proof of the complete three-dimensional paper model. -/
theorem momentum_reduction_component_of_moving_surface
    (lower upper referenceDensity gravity depth x radius bound surfaceRate
      atmosphereDerivative acceleration advection verticalTransport coriolis
      horizontalViscosity verticalViscosity : ℝ)
    (surface atmosphere : ℝ → ℝ) (anomaly anomalyX : ℝ → ℝ → ℝ)
    (densityPositive : 0 < referenceDensity)
    (radiusPositive : 0 < radius)
    (depthMem : depth ∈ Set.Icc lower upper)
    (surfaceMem : ∀ y ∈ Metric.ball x radius, surface y ∈ Set.Icc lower upper)
    (anomalyMeasurable : ∀ y ∈ Metric.ball x radius,
      MeasureTheory.AEStronglyMeasurable (anomaly y)
        (MeasureTheory.volume.restrict (Set.Icc lower upper)))
    (anomalyIntegrable : ∀ y ∈ Metric.ball x radius,
      MeasureTheory.Integrable (anomaly y)
        (MeasureTheory.volume.restrict (Set.Icc lower upper)))
    (anomalyXMeasurable : MeasureTheory.AEStronglyMeasurable (anomalyX x)
      (MeasureTheory.volume.restrict (Set.Icc lower upper)))
    (rateBound : ∀ z ∈ Set.Icc lower upper, ∀ y ∈ Metric.ball x radius,
      ‖anomalyX y z‖ ≤ bound)
    (pointwiseDerivative : ∀ z ∈ Set.Icc lower upper,
      ∀ y ∈ Metric.ball x radius,
        HasDerivAt (fun w => anomaly w z) (anomalyX y z) y)
    (surfaceDerivative : HasDerivAt surface surfaceRate x)
    (boundaryMeasurable :
      StronglyMeasurableAtFilter (anomaly x) (nhds (surface x)))
    (boundaryContinuous : ContinuousAt (anomaly x) (surface x))
    (atmosphereDifferentiable : HasDerivAt atmosphere atmosphereDerivative x)
    (originalMomentum : acceleration + advection + verticalTransport +
        coriolis +
          deriv (columnPressure referenceDensity gravity depth surface
            (fun y => ∫ z in depth..surface y, anomaly y z) atmosphere) x /
            referenceDensity =
        horizontalViscosity + verticalViscosity)
    (atmosphereNeglected : atmosphereDerivative = 0) :
    acceleration + advection + verticalTransport + coriolis +
      gravity * surfaceRate + gravity *
        (((∫ z in depth..surface x, anomalyX x z) +
          anomaly x (surface x) * surfaceRate) / referenceDensity) =
        horizontalViscosity + verticalViscosity := by
  have hydrostaticGradient :=
    horizontal_pressure_gradient_component_of_moving_surface
      lower upper referenceDensity gravity depth x radius bound surfaceRate
      atmosphereDerivative surface atmosphere anomaly anomalyX densityPositive
      radiusPositive depthMem surfaceMem anomalyMeasurable anomalyIntegrable
      anomalyXMeasurable rateBound pointwiseDerivative surfaceDerivative
      boundaryMeasurable boundaryContinuous atmosphereDifferentiable
  exact momentum_reduction_component referenceDensity gravity acceleration
    advection verticalTransport coriolis surfaceRate
    (((∫ z in depth..surface x, anomalyX x z) +
      anomaly x (surface x) * surfaceRate) / referenceDensity)
    atmosphereDerivative horizontalViscosity verticalViscosity
    (deriv (columnPressure referenceDensity gravity depth surface
      (fun y => ∫ z in depth..surface y, anomaly y z) atmosphere) x)
    originalMomentum hydrostaticGradient atmosphereNeglected

/-- On one fixed-depth horizontal component, the exact hydrostatic vertical
momentum regime identifies pressure locally with its moving-surface column.
Equality on a ball identifies their horizontal derivatives at `x`, so the
actual moving-integral Eq. (4) reduction applies directly to the derivative
of `fun y => pressure y depth`. This statement is limited to that scalar
component and does not extend beyond the exact hydrostatic regime. -/
theorem momentum_reduction_component_of_vertical_and_moving_surface
    (verticalDomain : Set ℝ)
    (lower upper referenceDensity gravity depth x radius bound surfaceRate
      atmosphereDerivative acceleration advection verticalTransport coriolis
      horizontalViscosity verticalViscosity : ℝ)
    (surface atmosphere : ℝ → ℝ)
    (pressure inertia verticalViscousForce pressureDerivative anomaly anomalyX :
      ℝ → ℝ → ℝ)
    (domainOpen : IsOpen verticalDomain)
    (domainConnected : IsPreconnected verticalDomain)
    (densityPositive : 0 < referenceDensity)
    (radiusPositive : 0 < radius)
    (depthMem : depth ∈ Set.Icc lower upper)
    (surfaceMem : ∀ y ∈ Metric.ball x radius, surface y ∈ Set.Icc lower upper)
    (surfaceInDomain : ∀ y ∈ Metric.ball x radius, surface y ∈ verticalDomain)
    (depthInDomain : ∀ y ∈ Metric.ball x radius, depth ∈ verticalDomain)
    (anomalyContinuous : ∀ y ∈ Metric.ball x radius, Continuous (anomaly y))
    (verticalMomentum : ∀ y ∈ Metric.ball x radius, ∀ z ∈ verticalDomain,
      (referenceDensity + anomaly y z) * inertia y z =
        -pressureDerivative y z - gravity * (referenceDensity + anomaly y z) +
          verticalViscousForce y z)
    (hydrostaticInertia : ∀ y ∈ Metric.ball x radius, ∀ z ∈ verticalDomain,
      inertia y z = 0)
    (hydrostaticViscousForce : ∀ y ∈ Metric.ball x radius,
      ∀ z ∈ verticalDomain, verticalViscousForce y z = 0)
    (pressureDifferentiable : ∀ y ∈ Metric.ball x radius,
      ∀ z ∈ verticalDomain,
        HasDerivAt (pressure y) (pressureDerivative y z) z)
    (surfacePressure : ∀ y ∈ Metric.ball x radius,
      pressure y (surface y) = atmosphere y)
    (anomalyMeasurable : ∀ y ∈ Metric.ball x radius,
      MeasureTheory.AEStronglyMeasurable (anomaly y)
        (MeasureTheory.volume.restrict (Set.Icc lower upper)))
    (anomalyIntegrable : ∀ y ∈ Metric.ball x radius,
      MeasureTheory.Integrable (anomaly y)
        (MeasureTheory.volume.restrict (Set.Icc lower upper)))
    (anomalyXMeasurable : MeasureTheory.AEStronglyMeasurable (anomalyX x)
      (MeasureTheory.volume.restrict (Set.Icc lower upper)))
    (rateBound : ∀ z ∈ Set.Icc lower upper, ∀ y ∈ Metric.ball x radius,
      ‖anomalyX y z‖ ≤ bound)
    (pointwiseDerivative : ∀ z ∈ Set.Icc lower upper,
      ∀ y ∈ Metric.ball x radius,
        HasDerivAt (fun w => anomaly w z) (anomalyX y z) y)
    (surfaceDerivative : HasDerivAt surface surfaceRate x)
    (boundaryMeasurable :
      StronglyMeasurableAtFilter (anomaly x) (nhds (surface x)))
    (boundaryContinuous : ContinuousAt (anomaly x) (surface x))
    (atmosphereDifferentiable : HasDerivAt atmosphere atmosphereDerivative x)
    (originalMomentum : acceleration + advection + verticalTransport +
        coriolis + deriv (fun y => pressure y depth) x / referenceDensity =
        horizontalViscosity + verticalViscosity)
    (atmosphereNeglected : atmosphereDerivative = 0) :
    acceleration + advection + verticalTransport + coriolis +
      gravity * surfaceRate + gravity *
        (((∫ z in depth..surface x, anomalyX x z) +
          anomaly x (surface x) * surfaceRate) / referenceDensity) =
        horizontalViscosity + verticalViscosity := by
  have pressureEq : Set.EqOn (fun y => pressure y depth)
      (columnPressure referenceDensity gravity depth surface
        (fun y => ∫ z in depth..surface y, anomaly y z) atmosphere)
      (Metric.ball x radius) := by
    intro y hy
    have verticalPressure :=
      column_pressure_reference_plus_anomaly_from_momentum
        verticalDomain (pressure y) (anomaly y) (inertia y)
        (verticalViscousForce y) (pressureDerivative y) referenceDensity gravity
        (atmosphere y) (surface y) depth domainOpen domainConnected
        (surfaceInDomain y hy) (depthInDomain y hy) (anomalyContinuous y hy)
        (verticalMomentum y hy) (hydrostaticInertia y hy)
        (hydrostaticViscousForce y hy) (pressureDifferentiable y hy)
        (surfacePressure y hy)
    simpa only [columnPressure] using verticalPressure
  have derivativeEquality : deriv (fun y => pressure y depth) x =
      deriv (columnPressure referenceDensity gravity depth surface
        (fun y => ∫ z in depth..surface y, anomaly y z) atmosphere) x := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.ball_mem_nhds x radiusPositive] with y hy
    exact pressureEq hy
  have originalColumnMomentum : acceleration + advection + verticalTransport +
      coriolis +
        deriv (columnPressure referenceDensity gravity depth surface
          (fun y => ∫ z in depth..surface y, anomaly y z) atmosphere) x /
            referenceDensity =
        horizontalViscosity + verticalViscosity := by
    rw [← derivativeEquality]
    exact originalMomentum
  exact momentum_reduction_component_of_moving_surface
    lower upper referenceDensity gravity depth x radius bound surfaceRate
    atmosphereDerivative acceleration advection verticalTransport coriolis
    horizontalViscosity verticalViscosity surface atmosphere anomaly anomalyX
    densityPositive radiusPositive depthMem surfaceMem anomalyMeasurable
    anomalyIntegrable anomalyXMeasurable rateBound pointwiseDerivative
    surfaceDerivative boundaryMeasurable boundaryContinuous
    atmosphereDifferentiable originalColumnMomentum atmosphereNeglected

/-- On one fixed-depth horizontal component, conservative mass and vertical
momentum balances together with the componentwise product rules imply the
advective vertical momentum premise of the moving-surface reduction. In the
exact hydrostatic regime, composing these results yields Eq. (4) directly
from the conservative balances, without a separate vertical momentum premise. -/
theorem momentum_reduction_component_of_conservative_balances_and_moving_surface
    (verticalDomain : Set ℝ)
    (lower upper referenceDensity gravity depth x radius bound surfaceRate
      atmosphereDerivative acceleration advection verticalTransport coriolis
      horizontalViscosity verticalViscosity : ℝ)
    (surface atmosphere : ℝ → ℝ)
    (pressure verticalVelocity densityRate horizontalMassDivergence
      verticalMassDivergence conservativeMomentumRate
      horizontalMomentumDivergence verticalMomentumDivergence velocityRate
      horizontalAdvection verticalAdvection verticalViscousForce
      pressureDerivative anomaly anomalyX : ℝ → ℝ → ℝ)
    (domainOpen : IsOpen verticalDomain)
    (domainConnected : IsPreconnected verticalDomain)
    (densityPositive : 0 < referenceDensity)
    (radiusPositive : 0 < radius)
    (depthMem : depth ∈ Set.Icc lower upper)
    (surfaceMem : ∀ y ∈ Metric.ball x radius, surface y ∈ Set.Icc lower upper)
    (surfaceInDomain : ∀ y ∈ Metric.ball x radius, surface y ∈ verticalDomain)
    (depthInDomain : ∀ y ∈ Metric.ball x radius, depth ∈ verticalDomain)
    (anomalyContinuous : ∀ y ∈ Metric.ball x radius, Continuous (anomaly y))
    (massConservation : ∀ y ∈ Metric.ball x radius, ∀ z ∈ verticalDomain,
      densityRate y z + horizontalMassDivergence y z +
        verticalMassDivergence y z = 0)
    (momentumConservation : ∀ y ∈ Metric.ball x radius, ∀ z ∈ verticalDomain,
      conservativeMomentumRate y z + horizontalMomentumDivergence y z +
        verticalMomentumDivergence y z =
      -pressureDerivative y z - gravity * (referenceDensity + anomaly y z) +
        verticalViscousForce y z)
    (timeProduct : ∀ y ∈ Metric.ball x radius, ∀ z ∈ verticalDomain,
      conservativeMomentumRate y z =
        (referenceDensity + anomaly y z) * velocityRate y z +
          verticalVelocity y z * densityRate y z)
    (horizontalProduct : ∀ y ∈ Metric.ball x radius, ∀ z ∈ verticalDomain,
      horizontalMomentumDivergence y z =
        (referenceDensity + anomaly y z) * horizontalAdvection y z +
          verticalVelocity y z * horizontalMassDivergence y z)
    (verticalProduct : ∀ y ∈ Metric.ball x radius, ∀ z ∈ verticalDomain,
      verticalMomentumDivergence y z =
        (referenceDensity + anomaly y z) * verticalAdvection y z +
          verticalVelocity y z * verticalMassDivergence y z)
    (hydrostaticMaterialAcceleration : ∀ y ∈ Metric.ball x radius,
      ∀ z ∈ verticalDomain,
        velocityRate y z + horizontalAdvection y z + verticalAdvection y z = 0)
    (hydrostaticViscousForce : ∀ y ∈ Metric.ball x radius,
      ∀ z ∈ verticalDomain, verticalViscousForce y z = 0)
    (pressureDifferentiable : ∀ y ∈ Metric.ball x radius,
      ∀ z ∈ verticalDomain,
        HasDerivAt (pressure y) (pressureDerivative y z) z)
    (surfacePressure : ∀ y ∈ Metric.ball x radius,
      pressure y (surface y) = atmosphere y)
    (anomalyMeasurable : ∀ y ∈ Metric.ball x radius,
      MeasureTheory.AEStronglyMeasurable (anomaly y)
        (MeasureTheory.volume.restrict (Set.Icc lower upper)))
    (anomalyIntegrable : ∀ y ∈ Metric.ball x radius,
      MeasureTheory.Integrable (anomaly y)
        (MeasureTheory.volume.restrict (Set.Icc lower upper)))
    (anomalyXMeasurable : MeasureTheory.AEStronglyMeasurable (anomalyX x)
      (MeasureTheory.volume.restrict (Set.Icc lower upper)))
    (rateBound : ∀ z ∈ Set.Icc lower upper, ∀ y ∈ Metric.ball x radius,
      ‖anomalyX y z‖ ≤ bound)
    (pointwiseDerivative : ∀ z ∈ Set.Icc lower upper,
      ∀ y ∈ Metric.ball x radius,
        HasDerivAt (fun w => anomaly w z) (anomalyX y z) y)
    (surfaceDerivative : HasDerivAt surface surfaceRate x)
    (boundaryMeasurable :
      StronglyMeasurableAtFilter (anomaly x) (nhds (surface x)))
    (boundaryContinuous : ContinuousAt (anomaly x) (surface x))
    (atmosphereDifferentiable : HasDerivAt atmosphere atmosphereDerivative x)
    (originalMomentum : acceleration + advection + verticalTransport +
        coriolis + deriv (fun y => pressure y depth) x / referenceDensity =
        horizontalViscosity + verticalViscosity)
    (atmosphereNeglected : atmosphereDerivative = 0) :
    acceleration + advection + verticalTransport + coriolis +
      gravity * surfaceRate + gravity *
        (((∫ z in depth..surface x, anomalyX x z) +
          anomaly x (surface x) * surfaceRate) / referenceDensity) =
        horizontalViscosity + verticalViscosity := by
  have verticalMomentum : ∀ y ∈ Metric.ball x radius, ∀ z ∈ verticalDomain,
      (referenceDensity + anomaly y z) *
          (velocityRate y z + horizontalAdvection y z + verticalAdvection y z) =
        -pressureDerivative y z - gravity * (referenceDensity + anomaly y z) +
          verticalViscousForce y z := by
    intro y hy z hz
    exact advective_vertical_momentum_from_conservative_balances
      (referenceDensity + anomaly y z) (verticalVelocity y z) (densityRate y z)
      (horizontalMassDivergence y z) (verticalMassDivergence y z)
      (conservativeMomentumRate y z) (horizontalMomentumDivergence y z)
      (verticalMomentumDivergence y z) (velocityRate y z)
      (horizontalAdvection y z) (verticalAdvection y z) (pressureDerivative y z)
      gravity (verticalViscousForce y z) (massConservation y hy z hz)
      (momentumConservation y hy z hz) (timeProduct y hy z hz)
      (horizontalProduct y hy z hz) (verticalProduct y hy z hz)
  exact momentum_reduction_component_of_vertical_and_moving_surface
    verticalDomain lower upper referenceDensity gravity depth x radius bound
    surfaceRate atmosphereDerivative acceleration advection verticalTransport
    coriolis horizontalViscosity verticalViscosity surface atmosphere pressure
    (fun y z => velocityRate y z + horizontalAdvection y z + verticalAdvection y z)
    verticalViscousForce pressureDerivative anomaly anomalyX domainOpen
    domainConnected densityPositive radiusPositive depthMem surfaceMem
    surfaceInDomain depthInDomain anomalyContinuous verticalMomentum
    hydrostaticMaterialAcceleration hydrostaticViscousForce
    pressureDifferentiable surfacePressure anomalyMeasurable anomalyIntegrable
    anomalyXMeasurable rateBound pointwiseDerivative surfaceDerivative
    boundaryMeasurable boundaryContinuous atmosphereDifferentiable
    originalMomentum atmosphereNeglected

#print axioms momentum_reduction_component_of_conservative_balances_and_moving_surface
#print axioms momentum_reduction_component_of_vertical_and_moving_surface
#print axioms momentum_reduction_component_of_moving_surface
#print axioms baroclinic_head_derivative
#print axioms vertical_balance_from_momentum
#print axioms advective_vertical_momentum_from_conservative_balances
#print axioms hydrostatic_vertical_balance_from_conservative_balances
#print axioms column_pressure_from_vertical_balance
#print axioms column_pressure_from_vertical_momentum
#print axioms density_column_integral_derivative
#print axioms density_column_integral_at_surface
#print axioms density_column_integral_reference_anomaly_split
#print axioms column_pressure_from_vertical_momentum_and_integral
#print axioms column_pressure_reference_plus_anomaly_from_momentum
#print axioms column_pressure_from_conservative_balances_and_integral
#print axioms column_pressure_derivative
#print axioms horizontal_pressure_gradient_component
#print axioms horizontal_pressure_gradient_component_of_moving_surface
#print axioms momentum_reduction_component

end GeoLean.Dynamics.ThetisHydrostaticPressure
