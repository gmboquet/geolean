import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
Ideal isotope-exchange equilibrium at a common temperature and isotope ratios relative to a
shared measurement standard.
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

#print axioms exchange_fractionation
#print axioms fractionation_from_delta

end GeoLean.Geochemistry.StableIsotopeFractionation
