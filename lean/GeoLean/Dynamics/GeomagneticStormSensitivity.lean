import GeoLean.Dynamics.GeomagneticStormClosure

/-!
# Geomagnetic-storm WCL electric-field sensitivity

This module extends the source-faithful Eq. (8) analysis in
`GeoLean.Dynamics.GeomagneticStormClosure` for Zhao, Le, and Lu (2022), DOI
`10.3847/1538-4357/ac50a8`, physical page 3. The electric field `Ey` and
threshold `0.49` are in mV m^-1, dynamic pressure is in nPa, the denominator
`3` denotes 3 nPa, and the coefficient `-4.4` carries the conversion needed
for an nT min^-1 injection tendency. The exponent `gamma` is dimensionless,
positive in the sensitivity theorems, and remains an explicit event-specific
argument.

For fixed positive pressure and positive `gamma`, the prescribed WCL injection
is strictly antitone in `Ey` above threshold, is zero exactly on the at/below
threshold region, and is antitone in `Ey` over the full real domain. These are
mathematical properties of the printed empirical injection closure only. No
universal or fitted `gamma`, unprinted decay term, calibration, numerical
replay, predictive accuracy, or causal interpretation is asserted.
-/

namespace GeoLean.Dynamics.GeomagneticStormSensitivity

open GeomagneticStormClosure

/-- For fixed positive pressure and fixed positive event-specific `gamma`,
Eq. (8) is strictly antitone in electric field on the above-threshold region:
increasing `Ey` makes the signed injection strictly more negative. -/
theorem wclInjection_strictAntiOn_electricField_above_threshold
    (gamma dynamicPressure : ℝ)
    (pressurePositive : 0 < dynamicPressure)
    (_gammaPositive : 0 < gamma) :
    StrictAntiOn (fun electricField =>
      wclInjection gamma electricField dynamicPressure)
      (Set.Ioi electricFieldThreshold) := by
  intro lowerField lowerAbove upperField upperAbove fieldOrder
  change wclInjection gamma upperField dynamicPressure <
    wclInjection gamma lowerField dynamicPressure
  rw [wclInjection_of_above_threshold gamma lowerField dynamicPressure lowerAbove,
    wclInjection_of_above_threshold gamma upperField dynamicPressure upperAbove]
  have powerPositive : 0 < Real.rpow (dynamicPressure / 3) gamma :=
    Real.rpow_pos_of_pos (div_pos pressurePositive (by norm_num)) gamma
  have linearOrder :
      -(4.4 : ℝ) * (upperField - electricFieldThreshold) <
        -(4.4 : ℝ) * (lowerField - electricFieldThreshold) := by
    nlinarith
  exact mul_lt_mul_of_pos_right linearOrder powerPositive

/-- For fixed positive pressure and positive event-specific `gamma`, the
prescribed injection vanishes exactly when `Ey ≤ 0.49`. Above threshold it is
strictly negative, so the lower branch contains all zeros. -/
theorem wclInjection_eq_zero_iff_le_threshold
    (gamma electricField dynamicPressure : ℝ)
    (pressurePositive : 0 < dynamicPressure)
    (gammaPositive : 0 < gamma) :
    wclInjection gamma electricField dynamicPressure = 0 ↔
      electricField ≤ electricFieldThreshold := by
  constructor
  · intro injectionZero
    by_contra notAtOrBelow
    have aboveThreshold : electricFieldThreshold < electricField :=
      lt_of_not_ge notAtOrBelow
    have injectionNegative := wclInjection_neg_of_above_threshold
      gamma electricField dynamicPressure pressurePositive gammaPositive aboveThreshold
    linarith
  · exact wclInjection_of_le_threshold gamma electricField dynamicPressure

/-- For fixed positive pressure and positive event-specific `gamma`, Eq. (8)
is antitone in electric field over the full real domain. The zero plateau and
the strictly decreasing upper branch compose without a jump at threshold. -/
theorem wclInjection_antitone_electricField
    (gamma dynamicPressure : ℝ)
    (pressurePositive : 0 < dynamicPressure)
    (gammaPositive : 0 < gamma) :
    Antitone (fun electricField =>
      wclInjection gamma electricField dynamicPressure) := by
  intro lowerField upperField fieldOrder
  change wclInjection gamma upperField dynamicPressure ≤
    wclInjection gamma lowerField dynamicPressure
  rcases fieldOrder.eq_or_lt with fieldEquality | fieldStrictOrder
  · subst upperField
    exact le_rfl
  · by_cases lowerAbove : electricFieldThreshold < lowerField
    · have upperAbove : electricFieldThreshold < upperField :=
        lt_trans lowerAbove fieldStrictOrder
      exact (wclInjection_strictAntiOn_electricField_above_threshold
        gamma dynamicPressure pressurePositive gammaPositive
        lowerAbove upperAbove fieldStrictOrder).le
    · rw [wclInjection_of_le_threshold gamma lowerField dynamicPressure
        (le_of_not_gt lowerAbove)]
      by_cases upperAbove : electricFieldThreshold < upperField
      · exact (wclInjection_neg_of_above_threshold gamma upperField dynamicPressure
          pressurePositive gammaPositive upperAbove).le
      · rw [wclInjection_of_le_threshold gamma upperField dynamicPressure
          (le_of_not_gt upperAbove)]

#print axioms wclInjection_strictAntiOn_electricField_above_threshold
#print axioms wclInjection_eq_zero_iff_le_threshold
#print axioms wclInjection_antitone_electricField

end GeoLean.Dynamics.GeomagneticStormSensitivity
