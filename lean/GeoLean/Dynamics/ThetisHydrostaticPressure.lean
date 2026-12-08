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

Vertical hydrostatic balance, density regularity, the column integral,
boundary conditions, tracer closure, DG spatial operators and time-stepping
error are premises or separate obligations; they are not proved here.
-/

namespace GeoLean.Dynamics.ThetisHydrostaticPressure

noncomputable def baroclinicHead (referenceDensity : ℝ)
    (anomalyColumnIntegral : ℝ → ℝ) (x : ℝ) : ℝ :=
  anomalyColumnIntegral x / referenceDensity

noncomputable def columnPressure (referenceDensity gravity depth : ℝ)
    (surface anomalyColumnIntegral atmosphere : ℝ → ℝ) (x : ℝ) : ℝ :=
  atmosphere x + referenceDensity * gravity * (surface x - depth) +
    gravity * anomalyColumnIntegral x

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
#print axioms column_pressure_derivative
#print axioms horizontal_pressure_gradient_component
#print axioms momentum_reduction_component

end GeoLean.Dynamics.ThetisHydrostaticPressure
