import GeoLean.Dynamics.GeomagneticStormSensitivity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Geomagnetic-storm WCL dynamic-pressure sensitivity

This module extends the source-faithful Eq. (8) analysis in
`GeoLean.Dynamics.GeomagneticStormClosure` and
`GeoLean.Dynamics.GeomagneticStormSensitivity` for Zhao, Le, and Lu (2022),
DOI `10.3847/1538-4357/ac50a8`, physical page 3. The electric field `Ey` and
threshold `0.49` are in mV m^-1, dynamic pressure `Pd` is in nPa, the
denominator `3` denotes 3 nPa, and the coefficient `-4.4` carries the
conversion needed for an nT min^-1 injection tendency. The exponent `gamma`
is dimensionless, positive in the sensitivity theorems, and remains an
explicit event-specific argument.

For fixed `Ey > 0.49`, the prescribed injection is strictly negative and
strictly antitone on the positive-pressure domain. Its pressure derivative at
a positive pressure is also given explicitly. The sign and strict-antitonicity
results reuse the already checked closure theorems; the derivative is the new
calculus result in this module. These are properties of the printed empirical
injection closure only. No universal or fitted `gamma`, unprinted decay term,
calibration, numerical replay, predictive accuracy, causal interpretation, or
full-paper proof is asserted.
-/

namespace GeoLean.Dynamics.GeomagneticStormPressureSensitivity

open GeomagneticStormClosure

/-- Above the electric-field threshold, the prescribed WCL injection is
strictly negative at positive dynamic pressure. Positive event-specific
`gamma` is retained as part of the source-domain assumptions. -/
theorem wclInjection_negative_above_threshold
    (gamma electricField dynamicPressure : ℝ)
    (pressurePositive : 0 < dynamicPressure)
    (gammaPositive : 0 < gamma)
    (aboveThreshold : electricFieldThreshold < electricField) :
    wclInjection gamma electricField dynamicPressure < 0 := by
  exact wclInjection_neg_of_above_threshold gamma electricField dynamicPressure
    pressurePositive gammaPositive aboveThreshold

/-- For fixed above-threshold electric field and fixed positive event-specific
`gamma`, increasing positive dynamic pressure makes the signed WCL injection
strictly more negative. -/
theorem wclInjection_strictAntiOn_dynamicPressure
    (gamma electricField : ℝ)
    (gammaPositive : 0 < gamma)
    (aboveThreshold : electricFieldThreshold < electricField) :
    StrictAntiOn (fun dynamicPressure =>
      wclInjection gamma electricField dynamicPressure) (Set.Ioi 0) := by
  exact wclInjection_strictAntiOn_positive_pressure gamma electricField
    gammaPositive aboveThreshold

/-- At positive dynamic pressure and for fixed above-threshold electric field,
the pressure derivative of Eq. (8) is
`(-4.4 * (Ey - 0.49)) * ((1 / 3) * gamma * (Pd / 3) ^ (gamma - 1))`.
The proof uses `Pd / 3 ≠ 0`, obtained from `Pd > 0`; no premise `gamma ≥ 1`
is needed at a nonzero real-power base. Positive event-specific `gamma` is
retained as a source-domain premise although the derivative formula itself
only consumes the nonzero-base alternative. -/
theorem hasDerivAt_wclInjection_dynamicPressure
    (gamma electricField dynamicPressure : ℝ)
    (pressurePositive : 0 < dynamicPressure)
    (_gammaPositive : 0 < gamma)
    (aboveThreshold : electricFieldThreshold < electricField) :
    HasDerivAt (fun pressure : ℝ =>
      wclInjection gamma electricField pressure)
      ((-(4.4 : ℝ) * (electricField - electricFieldThreshold)) *
        ((1 / 3 : ℝ) * gamma *
          Real.rpow (dynamicPressure / 3) (gamma - 1)))
      dynamicPressure := by
  have basePositive : 0 < dynamicPressure / 3 :=
    div_pos pressurePositive (by norm_num)
  have normalizedDerivative : HasDerivAt (fun pressure : ℝ => pressure / 3)
      (1 / 3 : ℝ) dynamicPressure := by
    simpa using (hasDerivAt_id dynamicPressure).div_const (3 : ℝ)
  have powerDerivative : HasDerivAt
      (fun pressure : ℝ => Real.rpow (pressure / 3) gamma)
      ((1 / 3 : ℝ) * gamma *
        Real.rpow (dynamicPressure / 3) (gamma - 1)) dynamicPressure :=
    normalizedDerivative.rpow_const (Or.inl (ne_of_gt basePositive))
  simp only [wclInjection, aboveThreshold, if_true]
  exact powerDerivative.const_mul
    (-(4.4 : ℝ) * (electricField - electricFieldThreshold))

#print axioms wclInjection_negative_above_threshold
#print axioms wclInjection_strictAntiOn_dynamicPressure
#print axioms hasDerivAt_wclInjection_dynamicPressure

end GeoLean.Dynamics.GeomagneticStormPressureSensitivity
