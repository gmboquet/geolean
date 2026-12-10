import Mathlib.Tactic

/-!
# Geomagnetic-storm WCL closure and signed residuals

Zhao, Le, and Lu, *Can We Estimate the Intensities of Great Geomagnetic
Storms (ΔSYM-H ≤ −200 nT) with the Burton Equation or the O’Brien and
McPherron Equation?*, The Astrophysical Journal 928:18 (2022), DOI
`10.3847/1538-4357/ac50a8`; original PDF SHA-256
`5d116b2fb311d8de142a00411e3a1e6ca19322355f184007b15800bda1b21275`.
The source anchors are physical page 3, Eq. (8), and the unnumbered residual
definitions on physical page 4.

Equation (8) is an empirical WCL injection closure, not a derivation of the
complete WCL model. The threshold `0.49` is in mV m^-1, pressure is in nPa,
the denominator `3` denotes 3 nPa, and the coefficient `4.4` carries the
conversion needed for an nT min^-1 tendency. The exponent `γ` remains an
explicit event-specific argument; this module neither fits a universal `γ`
nor supplies the unprinted WCL decay term.

Only threshold algebra, one-sided continuity, sign, strict pressure response,
and observed-minus-estimated residual bookkeeping are proved. In particular,
no relative-error convention, numerical replay, predictive validation, or
causal interpretation is asserted.
-/

namespace GeoLean.Dynamics.GeomagneticStormClosure

/-- The electric-field threshold in Eq. (8), exactly `0.49`. -/
noncomputable def electricFieldThreshold : ℝ := 49 / 100

/-- The WCL injection term in printed Eq. (8). `Real.rpow` is used for the
real exponent; the positive-pressure premises below keep its base positive. -/
noncomputable def wclInjection (gamma electricField dynamicPressure : ℝ) : ℝ :=
  if electricFieldThreshold < electricField then
    -(4.4 : ℝ) * (electricField - electricFieldThreshold) *
      Real.rpow (dynamicPressure / 3) gamma
  else
    0

/-- The upper branch of Eq. (8), including its negative coefficient. -/
theorem wclInjection_of_above_threshold
    (gamma electricField dynamicPressure : ℝ)
    (aboveThreshold : electricFieldThreshold < electricField) :
    wclInjection gamma electricField dynamicPressure =
      -(4.4 : ℝ) * (electricField - electricFieldThreshold) *
        Real.rpow (dynamicPressure / 3) gamma := by
  simp [wclInjection, aboveThreshold]

/-- The lower branch of Eq. (8) is zero throughout `Ey ≤ 0.49`. -/
theorem wclInjection_of_le_threshold
    (gamma electricField dynamicPressure : ℝ)
    (atOrBelowThreshold : electricField ≤ electricFieldThreshold) :
    wclInjection gamma electricField dynamicPressure = 0 := by
  simp [wclInjection, not_lt_of_ge atOrBelowThreshold]

/-- Eq. (8) vanishes exactly at its electric-field threshold. -/
theorem wclInjection_at_threshold (gamma dynamicPressure : ℝ) :
    wclInjection gamma electricFieldThreshold dynamicPressure = 0 := by
  exact wclInjection_of_le_threshold gamma electricFieldThreshold dynamicPressure le_rfl

/-- Eq. (8) vanishes strictly below its electric-field threshold. -/
theorem wclInjection_of_below_threshold
    (gamma electricField dynamicPressure : ℝ)
    (belowThreshold : electricField < electricFieldThreshold) :
    wclInjection gamma electricField dynamicPressure = 0 := by
  exact wclInjection_of_le_threshold gamma electricField dynamicPressure
    belowThreshold.le

/-- Above threshold, the prescribed WCL injection is strictly negative for
positive dynamic pressure. Positive `gamma` is retained as an explicit
source-domain premise, although positivity of a positive-base real power does
not itself depend on the exponent's sign. -/
theorem wclInjection_neg_of_above_threshold
    (gamma electricField dynamicPressure : ℝ)
    (pressurePositive : 0 < dynamicPressure)
    (_gammaPositive : 0 < gamma)
    (aboveThreshold : electricFieldThreshold < electricField) :
    wclInjection gamma electricField dynamicPressure < 0 := by
  rw [wclInjection_of_above_threshold gamma electricField dynamicPressure aboveThreshold]
  have basePositive : 0 < dynamicPressure / 3 := div_pos pressurePositive (by norm_num)
  have powerPositive : 0 < Real.rpow (dynamicPressure / 3) gamma :=
    Real.rpow_pos_of_pos basePositive gamma
  have fieldFactorPositive : 0 < electricField - electricFieldThreshold :=
    sub_pos.mpr aboveThreshold
  have productPositive :
      0 < (4.4 : ℝ) * (electricField - electricFieldThreshold) *
        Real.rpow (dynamicPressure / 3) gamma :=
    mul_pos (mul_pos (by norm_num) fieldFactorPositive) powerPositive
  nlinarith

/-- Eq. (8) is continuous in electric field at `Ey = 0.49`: the left side is
identically zero and the upper branch also tends to zero. -/
theorem wclInjection_continuousAt_threshold
    (gamma dynamicPressure : ℝ)
    (_pressurePositive : 0 < dynamicPressure)
    (_gammaPositive : 0 < gamma) :
    ContinuousAt (fun electricField =>
      wclInjection gamma electricField dynamicPressure) electricFieldThreshold := by
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · refine ContinuousWithinAt.congr (f := fun _ : ℝ => (0 : ℝ))
      continuousWithinAt_const ?_ ?_
    · intro electricField atOrBelow
      exact wclInjection_of_le_threshold gamma electricField dynamicPressure
        (Set.mem_Iic.mp atOrBelow)
    · exact wclInjection_at_threshold gamma dynamicPressure
  · have upperContinuous : ContinuousAt (fun electricField : ℝ =>
        -(4.4 : ℝ) * (electricField - electricFieldThreshold) *
          Real.rpow (dynamicPressure / 3) gamma) electricFieldThreshold :=
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
        continuousAt_const
    refine ContinuousWithinAt.congr upperContinuous.continuousWithinAt ?_ ?_
    · intro electricField atOrAbove
      rcases eq_or_lt_of_le (Set.mem_Ici.mp atOrAbove) with atThreshold | aboveThreshold
      · subst electricField
        simp [wclInjection]
      · exact wclInjection_of_above_threshold gamma electricField dynamicPressure
          aboveThreshold
    · simp [wclInjection]

/-- For fixed above-threshold electric field and fixed positive `gamma`, the
WCL injection is strictly decreasing (strictly more negative) as positive
dynamic pressure increases. -/
theorem wclInjection_strictAntiOn_positive_pressure
    (gamma electricField : ℝ)
    (gammaPositive : 0 < gamma)
    (aboveThreshold : electricFieldThreshold < electricField) :
    StrictAntiOn (fun dynamicPressure =>
      wclInjection gamma electricField dynamicPressure) (Set.Ioi 0) := by
  intro lowerPressure lowerPositive upperPressure upperPositive pressureOrder
  change wclInjection gamma electricField upperPressure <
    wclInjection gamma electricField lowerPressure
  rw [wclInjection_of_above_threshold gamma electricField lowerPressure aboveThreshold,
    wclInjection_of_above_threshold gamma electricField upperPressure aboveThreshold]
  have normalizedOrder : lowerPressure / 3 < upperPressure / 3 :=
    div_lt_div_of_pos_right pressureOrder (by norm_num)
  have lowerPressurePositive : 0 < lowerPressure := lowerPositive
  have powerOrder :
      Real.rpow (lowerPressure / 3) gamma < Real.rpow (upperPressure / 3) gamma :=
    Real.rpow_lt_rpow (le_of_lt (div_pos lowerPressurePositive (by norm_num)))
      normalizedOrder gammaPositive
  have fieldFactorPositive : 0 < electricField - electricFieldThreshold :=
    sub_pos.mpr aboveThreshold
  have scaledOrder :
      (4.4 : ℝ) * (electricField - electricFieldThreshold) *
          Real.rpow (lowerPressure / 3) gamma <
        (4.4 : ℝ) * (electricField - electricFieldThreshold) *
          Real.rpow (upperPressure / 3) gamma :=
    mul_lt_mul_of_pos_left powerOrder
      (mul_pos (by norm_num) fieldFactorPositive)
  nlinarith

/-- Signed OM residual from physical page 4: observed change minus estimated
change. No division or relative-error convention is included. -/
def omResidual (observedChange estimatedChange : ℝ) : ℝ :=
  observedChange - estimatedChange

/-- Signed Burton residual from physical page 4. -/
def burtonResidual (observedChange estimatedChange : ℝ) : ℝ :=
  observedChange - estimatedChange

/-- Signed WCL residual from physical page 4. -/
def wclResidual (observedChange estimatedChange : ℝ) : ℝ :=
  observedChange - estimatedChange

/-- The signed OM residual plus its estimated change reconstructs observation. -/
theorem omResidual_add_estimated (observedChange estimatedChange : ℝ) :
    omResidual observedChange estimatedChange + estimatedChange = observedChange := by
  simp [omResidual]

/-- The signed Burton residual plus its estimated change reconstructs observation. -/
theorem burtonResidual_add_estimated (observedChange estimatedChange : ℝ) :
    burtonResidual observedChange estimatedChange + estimatedChange = observedChange := by
  simp [burtonResidual]

/-- The signed WCL residual plus its estimated change reconstructs observation. -/
theorem wclResidual_add_estimated (observedChange estimatedChange : ℝ) :
    wclResidual observedChange estimatedChange + estimatedChange = observedChange := by
  simp [wclResidual]

#print axioms wclInjection_of_above_threshold
#print axioms wclInjection_of_le_threshold
#print axioms wclInjection_at_threshold
#print axioms wclInjection_of_below_threshold
#print axioms wclInjection_neg_of_above_threshold
#print axioms wclInjection_continuousAt_threshold
#print axioms wclInjection_strictAntiOn_positive_pressure
#print axioms omResidual_add_estimated
#print axioms burtonResidual_add_estimated
#print axioms wclResidual_add_estimated

end GeoLean.Dynamics.GeomagneticStormClosure
