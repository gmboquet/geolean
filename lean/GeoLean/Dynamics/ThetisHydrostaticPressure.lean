import Mathlib.Tactic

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

The vertical momentum equation is an explicit core-physics premise; zero
vertical inertia and zero vertical viscous force define the exact hydrostatic
model regime. Their reduction to vertical balance, and the implication from
vertical balance and surface pressure to column pressure, are proved below.
Derivation of the momentum equation from conservation, validity of the
hydrostatic approximation for an observed regime, density regularity and the
column-integral primitive, tracer closure, DG spatial operators and
time-stepping error remain separate obligations.
-/

namespace GeoLean.Dynamics.ThetisHydrostaticPressure

noncomputable def baroclinicHead (referenceDensity : ℝ)
    (anomalyColumnIntegral : ℝ → ℝ) (x : ℝ) : ℝ :=
  anomalyColumnIntegral x / referenceDensity

noncomputable def columnPressure (referenceDensity gravity depth : ℝ)
    (surface anomalyColumnIntegral atmosphere : ℝ → ℝ) (x : ℝ) : ℝ :=
  atmosphere x + referenceDensity * gravity * (surface x - depth) +
    gravity * anomalyColumnIntegral x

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

#print axioms baroclinic_head_derivative
#print axioms vertical_balance_from_momentum
#print axioms column_pressure_from_vertical_balance
#print axioms column_pressure_from_vertical_momentum
#print axioms column_pressure_derivative
#print axioms horizontal_pressure_gradient_component
#print axioms momentum_reduction_component

end GeoLean.Dynamics.ThetisHydrostaticPressure
