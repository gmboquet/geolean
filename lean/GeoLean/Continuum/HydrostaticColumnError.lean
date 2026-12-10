import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Vertical momentum and hydrostatic pressure error

Integration of the vertical momentum balance identifies the error of a
hydrostatic pressure column with the integrated imbalance of vertical inertia
and viscous force. The two columns share the same surface pressure.
-/

namespace GeoLean.Continuum.HydrostaticColumnError

open MeasureTheory Set

/-- Exact pressure defect at a fixed depth when the density and the surface
pressure are shared by the full and hydrostatic columns. The upward vertical
coordinate gives the residual `density * acceleration - viscousForce`. -/
theorem pressure_sub_hydrostatic_eq_integral
    {depth surface gravity surfacePressure : ℝ} (hdepth : depth ≤ surface)
    {pressure pressureDerivative density acceleration viscousForce : ℝ → ℝ}
    (hpressure : ∀ z ∈ Icc depth surface, HasDerivAt pressure (pressureDerivative z) z)
    (hboundary : pressure surface = surfacePressure)
    (hdensity : IntervalIntegrable density volume depth surface)
    (hresidual : IntervalIntegrable (fun z => density z * acceleration z - viscousForce z)
      volume depth surface)
    (hmomentum : ∀ z ∈ Icc depth surface,
      density z * acceleration z =
        -pressureDerivative z - gravity * density z + viscousForce z) :
    pressure depth - (surfacePressure + gravity * ∫ z in depth..surface, density z) =
      ∫ z in depth..surface, (density z * acceleration z - viscousForce z) := by
  have hderivative : ∀ z ∈ uIcc depth surface,
      HasDerivAt pressure
        (-gravity * density z - (density z * acceleration z - viscousForce z)) z := by
    intro z hz
    rw [uIcc_of_le hdepth] at hz
    convert hpressure z hz using 1
    linarith [hmomentum z hz]
  have hintegral := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivative
    ((hdensity.const_mul (-gravity)).sub hresidual)
  rw [intervalIntegral.integral_sub (hdensity.const_mul (-gravity)) hresidual,
    intervalIntegral.integral_const_mul, hboundary] at hintegral
  linarith

/-- A uniform force-density residual bound gives a pressure-error bound
linear in the height above the evaluation depth. -/
theorem abs_pressure_sub_hydrostatic_le
    {depth surface gravity surfacePressure residualBound : ℝ} (hdepth : depth ≤ surface)
    {pressure pressureDerivative density acceleration viscousForce : ℝ → ℝ}
    (hpressure : ∀ z ∈ Icc depth surface, HasDerivAt pressure (pressureDerivative z) z)
    (hboundary : pressure surface = surfacePressure)
    (hdensity : IntervalIntegrable density volume depth surface)
    (hresidual : IntervalIntegrable (fun z => density z * acceleration z - viscousForce z)
      volume depth surface)
    (hmomentum : ∀ z ∈ Icc depth surface,
      density z * acceleration z =
        -pressureDerivative z - gravity * density z + viscousForce z)
    (hbound : ∀ z ∈ Ioc depth surface,
      |density z * acceleration z - viscousForce z| ≤ residualBound) :
    |pressure depth - (surfacePressure + gravity * ∫ z in depth..surface, density z)| ≤
      residualBound * (surface - depth) := by
  rw [pressure_sub_hydrostatic_eq_integral hdepth hpressure hboundary hdensity hresidual
    hmomentum]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hdepth)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := depth) (b := surface)
      (f := fun z => density z * acceleration z - viscousForce z)
      (fun z hz => by
        rw [uIoc_of_le hdepth] at hz
        simpa only [Real.norm_eq_abs] using hbound z hz))

#print axioms pressure_sub_hydrostatic_eq_integral
#print axioms abs_pressure_sub_hydrostatic_le

end GeoLean.Continuum.HydrostaticColumnError
