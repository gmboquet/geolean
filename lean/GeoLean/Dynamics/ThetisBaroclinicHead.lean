import GeoLean.Dynamics.ThetisHydrostaticPressure

/-!
# Thetis baroclinic-head vertical derivative

Kärnä et al. (2018), Eq. (3), uses a positive integral from the evaluation
depth to the free surface in an upward vertical coordinate. At a fixed
horizontal location and time its vertical derivative has the opposite sign
to the formula printed in Section 3.7 immediately before Eq. (32).
The theorem comparing the two signs concerns the printed formulas.
-/

namespace GeoLean.Dynamics.ThetisBaroclinicHead

open GeoLean.Dynamics.ThetisHydrostaticPressure

/-- The vertical derivative of Eq. (3) on a fixed physical column. -/
theorem vertical_derivative_from_equation_three
    (surface depth referenceDensity : ℝ) (anomaly : ℝ → ℝ)
    (hcontinuous : Continuous anomaly) :
    HasDerivAt (fun d => densityColumnIntegral surface anomaly d / referenceDensity)
      (-(anomaly depth / referenceDensity)) depth := by
  simpa only [neg_div] using
    (density_column_integral_derivative surface depth anomaly hcontinuous).div_const
      referenceDensity

/-- The positive-sign derivative printed before Eq. (32) can agree with
the derivative of Eq. (3) only at a depth where the anomaly vanishes. -/
theorem printed_positive_derivative_requires_zero_anomaly
    (surface depth referenceDensity : ℝ) (hreference : 0 < referenceDensity)
    (anomaly : ℝ → ℝ) (hcontinuous : Continuous anomaly)
    (hprinted : HasDerivAt
      (fun d => densityColumnIntegral surface anomaly d / referenceDensity)
      (anomaly depth / referenceDensity) depth) :
    anomaly depth = 0 := by
  have hagree := (vertical_derivative_from_equation_three surface depth
    referenceDensity anomaly hcontinuous).unique hprinted
  have hratio : anomaly depth / referenceDensity = 0 := by linarith
  exact (div_eq_zero_iff.mp hratio).resolve_right hreference.ne'

/-- The paper-cited implementation integrates the density anomaly using
an auxiliary field with zero surface data, then multiplies by `-1/ρ₀`.
When the auxiliary solve satisfies its continuous equation, the rescaled
field is exactly Eq. (3). -/
theorem rescaled_auxiliary_solution_eq_equation_three
    (surface depth referenceDensity : ℝ) (auxiliary anomaly : ℝ → ℝ)
    (hderivative : ∀ z ∈ Set.uIcc depth surface,
      HasDerivAt auxiliary (anomaly z) z)
    (hanomaly : IntervalIntegrable anomaly MeasureTheory.volume depth surface)
    (hboundary : auxiliary surface = 0) :
    -auxiliary depth / referenceDensity =
      densityColumnIntegral surface anomaly depth / referenceDensity := by
  rw [densityColumnIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt
    hderivative hanomaly, hboundary, zero_sub]

#print axioms rescaled_auxiliary_solution_eq_equation_three
#print axioms vertical_derivative_from_equation_three
#print axioms printed_positive_derivative_requires_zero_anomaly

end GeoLean.Dynamics.ThetisBaroclinicHead
