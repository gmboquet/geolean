import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Isotope exchange and methane clumped-isotope calibration

The exchange result uses a common temperature, positive isotope ratios and
reduced partition function ratios, and equality of isotope exchange chemical
potentials from the ideal mixing model. The calibration comparison concerns
the printed expressions with temperature in kelvin.
-/

namespace GeoLean.Geochemistry.StableIsotopeFractionation

/-- In the ideal mixing model, the heavy-minus-light chemical potential is
`RT * log (isotopeRatio / reducedPartitionRatio)` on the shared reference
basis. At exchange equilibrium the two chemical potential differences agree. -/
theorem exchange_fractionation
    {thermalEnergy ratioA ratioB partitionA partitionB : ℝ}
    (thermal : 0 < thermalEnergy) (positiveRatioA : 0 < ratioA)
    (positiveRatioB : 0 < ratioB) (positivePartitionA : 0 < partitionA)
    (positivePartitionB : 0 < partitionB)
    (equilibrium : thermalEnergy * Real.log (ratioA / partitionA) =
      thermalEnergy * Real.log (ratioB / partitionB)) :
    ratioA / ratioB = partitionA / partitionB := by
  have logEqual := mul_left_cancel₀ thermal.ne' equilibrium
  have ratiosEqual : ratioA / partitionA = ratioB / partitionB := by
    simpa only [Real.exp_log (div_pos positiveRatioA positivePartitionA),
      Real.exp_log (div_pos positiveRatioB positivePartitionB)] using
      congrArg Real.exp logEqual
  rw [div_eq_div_iff positiveRatioB.ne' positivePartitionB.ne']
  exact ((div_eq_div_iff positivePartitionA.ne' positivePartitionB.ne').mp ratiosEqual).trans
    (mul_comm ratioB partitionA)

/-- Convert the measured isotope ratio to per mille relative to a standard. -/
noncomputable def delta (value reference : ℝ) : ℝ :=
  1000 * (value / reference - 1)

/-- Exact fractionation from two delta values on the same standard. -/
theorem fractionation_from_delta {ratioA ratioB reference : ℝ}
    (positiveB : 0 < ratioB) (positiveReference : 0 < reference) :
    ratioA / ratioB = (1000 + delta ratioA reference) / (1000 + delta ratioB reference) := by
  have scaled (ratio : ℝ) : 1000 + delta ratio reference = (1000 / reference) * ratio := by
    unfold delta
    ring
  rw [scaled, scaled]
  have scaledDenominator : 0 < (1000 / reference) * ratioB :=
    mul_pos (div_pos (by norm_num) positiveReference) positiveB
  apply (div_eq_div_iff positiveB.ne' scaledDenominator.ne').mpr
  ring

/-- The random mass-18 to mass-16 ratio is the sum of contributions from
    two D substitutions and from one D substitution with a ¹³C nucleus.
    The binomial factors select positions among methane's four H sites. -/
theorem methane_random_mass18 (deuterium carbon13 : ℝ) :
    (Nat.choose 4 2 : ℝ) * deuterium ^ 2 +
      (Nat.choose 4 1 : ℝ) * deuterium * carbon13 =
      6 * deuterium ^ 2 + 4 * deuterium * carbon13 := by
  norm_num [Nat.choose]

noncomputable def reciprocalKelvinSquared (temperature : ℝ) : ℝ :=
  10^6 / temperature^2

/-- Thiagarajan et al. (2020), Materials and Methods, p. 3994, as printed. -/
noncomputable def printedDelta18 (temperature : ℝ) : ℝ :=
  let x := reciprocalKelvinSquared temperature
  0.708 * x - 0.0117 * x - 0.337

/-- Stolper et al.'s quadratic in reciprocal temperature squared. -/
noncomputable def calibratedDelta18 (temperature : ℝ) : ℝ :=
  let x := reciprocalKelvinSquared temperature
  0.708 * x - 0.0117 * x^2 - 0.337

theorem printed_calibration_difference (temperature : ℝ) :
    printedDelta18 temperature - calibratedDelta18 temperature =
      0.0117 * (reciprocalKelvinSquared temperature^2 -
        reciprocalKelvinSquared temperature) := by
  unfold printedDelta18 calibratedDelta18
  ring

/-- On 100–250 °C the omitted term changes the predicted clumping by more
    than 0.1 per mille throughout the interval. -/
theorem printed_calibration_disagrees_on_100_to_250_C {temperature : ℝ}
    (lower : 373.15 ≤ temperature) (upper : temperature ≤ 523.15) :
    0.1 < printedDelta18 temperature - calibratedDelta18 temperature := by
  have positive : 0 < temperature := by linarith
  have xLower : (3.6 : ℝ) ≤ reciprocalKelvinSquared temperature := by
    unfold reciprocalKelvinSquared
    apply (le_div_iff₀ (sq_pos_of_pos positive)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr upper) (show 0 ≤ (523.15 : ℝ) + temperature by linarith)]
  rw [printed_calibration_difference]
  nlinarith [mul_nonneg (sub_nonneg.mpr xLower)
    (show 0 ≤ reciprocalKelvinSquared temperature + 2.6 by linarith)]

theorem printed_calibration_at_400_K :
    printedDelta18 400 = 4.014875 ∧ calibratedDelta18 400 = 3.63096875 := by
  norm_num [printedDelta18, calibratedDelta18, reciprocalKelvinSquared]

/-- Turner et al. (2025), equation (3), 1000 log α for propane relative to ethane. -/
noncomputable def propaneEthaneFit (temperature : ℝ) : ℝ :=
  316090000000000 / temperature^5 - 3840400000000 / temperature^4 +
    17776000000 / temperature^3 - 36683000 / temperature^2 + 31792 / temperature - 8.82

/-- Turner et al. (2025), equation (6), 1000 log α for ethane relative to methane. -/
noncomputable def ethaneMethaneFit (temperature : ℝ) : ℝ :=
  -172990000000000 / temperature^5 + 1931000000000 / temperature^4 -
    9196200000 / temperature^3 + 31871000 / temperature^2 - 31557 / temperature + 20.35

/-- Range of the later experimental fits at 150 °C, using the printed
    coefficients. Measurement and fit uncertainty are separate. -/
theorem later_hydrogen_fits_at_150_C :
    (-0.43 : ℝ) < propaneEthaneFit 423.15 ∧ propaneEthaneFit 423.15 < -0.42 ∧
      49.87 < ethaneMethaneFit 423.15 ∧ ethaneMethaneFit 423.15 < 49.88 := by
  norm_num [propaneEthaneFit, ethaneMethaneFit]

#print axioms exchange_fractionation
#print axioms fractionation_from_delta
#print axioms methane_random_mass18
#print axioms printed_calibration_difference
#print axioms printed_calibration_disagrees_on_100_to_250_C
#print axioms printed_calibration_at_400_K
#print axioms later_hydrogen_fits_at_150_C

end GeoLean.Geochemistry.StableIsotopeFractionation
