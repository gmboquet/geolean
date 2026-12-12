import GeoLean.Hydrology.ElGafy2017NexusIndicators
import Mathlib.Tactic

/-!
# Bounded footprint and pumping algebra for El-Gafy (2017)

This module covers printed Eqs. (9)--(12) of DOI
`10.1007/s13201-017-0551-3`, under explicit finite-set, nonnegativity,
nonzero-denominator, and conversion premises.  `Fin v` and `Fin r` bind the crop
and pump sets without instantiating the case study's counts or data.

The area unit, annualization, raw crop inputs, and energy coefficients are not
inferred.  `pumpingEnergyPrinted` preserves each printed summand
`P_j * k * h / eff_j`; its value remains in the scale induced by `k`.
`convertedPumpingEnergy` takes a separate conversion factor, so the missing
MJ-to-J step is never inserted silently.  Annual hours are likewise supplied
rather than derived by inventing a days-per-year convention.  This is bounded
algebra only, not a numerical replay, whole-paper proof, or certificate.
-/

namespace GeoLean.Hydrology.ElGafy2017FootprintAccounting

open scoped BigOperators

/-- Printed Eq. (9): finite cultivated-area-weighted annual water footprint.
The caller must supply area in a unit coherent with the per-area water intensity. -/
noncomputable def totalWaterFootprint {v : ℕ} (area waterPerArea : Fin v → ℝ) : ℝ :=
  ∑ c, area c * waterPerArea c

/-- Printed Eq. (10): finite cultivated-area-weighted annual energy footprint. -/
noncomputable def totalEnergyFootprint {v : ℕ} (area energyPerArea : Fin v → ℝ) : ℝ :=
  ∑ c, area c * energyPerArea c

/-- Eq. (9) is nonnegative for nonnegative supplied areas and water intensities. -/
theorem totalWaterFootprint_nonneg {v : ℕ} (area waterPerArea : Fin v → ℝ)
    (harea : ∀ c, 0 ≤ area c) (hwater : ∀ c, 0 ≤ waterPerArea c) :
    0 ≤ totalWaterFootprint area waterPerArea := by
  exact Finset.sum_nonneg fun c _ => mul_nonneg (harea c) (hwater c)

/-- Eq. (10) is nonnegative for nonnegative supplied areas and energy intensities. -/
theorem totalEnergyFootprint_nonneg {v : ℕ} (area energyPerArea : Fin v → ℝ)
    (harea : ∀ c, 0 ≤ area c) (henergy : ∀ c, 0 ≤ energyPerArea c) :
    0 ≤ totalEnergyFootprint area energyPerArea := by
  exact Finset.sum_nonneg fun c _ => mul_nonneg (harea c) (henergy c)

/-- A common explicit area-unit scale factors out of Eq. (9) exactly. -/
theorem totalWaterFootprint_common_area_scale {v : ℕ}
    (scale : ℝ) (area waterPerArea : Fin v → ℝ) :
    totalWaterFootprint (fun c => scale * area c) waterPerArea =
      scale * totalWaterFootprint area waterPerArea := by
  unfold totalWaterFootprint
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- A common explicit area-unit scale factors out of Eq. (10) exactly. -/
theorem totalEnergyFootprint_common_area_scale {v : ℕ}
    (scale : ℝ) (area energyPerArea : Fin v → ℝ) :
    totalEnergyFootprint (fun c => scale * area c) energyPerArea =
      scale * totalEnergyFootprint area energyPerArea := by
  unfold totalEnergyFootprint
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Printed Eq. (11): irrigation-water energy equivalent. -/
noncomputable def irrigationEnergyEquivalent (pumpingEnergy totalWater : ℝ) : ℝ :=
  pumpingEnergy / totalWater

/-- Eq. (11) cross-multiplies under the source's nonzero-total-water premise. -/
theorem irrigationEnergyEquivalent_mul_water {pumpingEnergy totalWater : ℝ}
    (hwater : totalWater ≠ 0) :
    irrigationEnergyEquivalent pumpingEnergy totalWater * totalWater = pumpingEnergy := by
  exact div_mul_cancel₀ pumpingEnergy hwater

/-- Printed Eq. (12): finite pump-fleet energy sum in the scale induced by `k`.
The division by `eff_j` is inside each summand. -/
noncomputable def pumpingEnergyPrinted {r : ℕ}
    (power : Fin r → ℝ) (k annualHours : ℝ) (efficiency : Fin r → ℝ) : ℝ :=
  ∑ j, power j * k * annualHours / efficiency j

/-- Eq. (12) is nonnegative for nonnegative powers, factor and annual hours and
strictly positive efficiencies. -/
theorem pumpingEnergyPrinted_nonneg {r : ℕ}
    (power : Fin r → ℝ) (k annualHours : ℝ) (efficiency : Fin r → ℝ)
    (hpower : ∀ j, 0 ≤ power j) (hk : 0 ≤ k) (hhours : 0 ≤ annualHours)
    (hefficiency : ∀ j, 0 < efficiency j) :
    0 ≤ pumpingEnergyPrinted power k annualHours efficiency := by
  exact Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (mul_nonneg (hpower j) hk) hhours) (hefficiency j).le

/-- An explicit conversion from the printed `k`-induced scale to a target energy
scale.  The source does not print this conversion, so it remains a parameter. -/
noncomputable def convertedPumpingEnergy {r : ℕ}
    (targetUnitsPerPrintedUnit : ℝ) (power : Fin r → ℝ)
    (k annualHours : ℝ) (efficiency : Fin r → ℝ) : ℝ :=
  targetUnitsPerPrintedUnit * pumpingEnergyPrinted power k annualHours efficiency

/-- Conversion preserves nonnegativity when its explicit factor is nonnegative. -/
theorem convertedPumpingEnergy_nonneg {r : ℕ}
    {targetUnitsPerPrintedUnit : ℝ} {power : Fin r → ℝ}
    {k annualHours : ℝ} {efficiency : Fin r → ℝ}
    (hconversion : 0 ≤ targetUnitsPerPrintedUnit)
    (hpower : ∀ j, 0 ≤ power j) (hk : 0 ≤ k) (hhours : 0 ≤ annualHours)
    (hefficiency : ∀ j, 0 < efficiency j) :
    0 ≤ convertedPumpingEnergy targetUnitsPerPrintedUnit power k annualHours efficiency := by
  exact mul_nonneg hconversion
    (pumpingEnergyPrinted_nonneg power k annualHours efficiency hpower hk hhours hefficiency)

/-- Eq. (11) applied to an explicitly converted Eq. (12).  This exposes, rather
than resolves, the separate conversion and nonzero-water premises. -/
theorem irrigationEnergyEquivalent_of_convertedPumpingEnergy {r : ℕ}
    (targetUnitsPerPrintedUnit : ℝ) (power : Fin r → ℝ)
    (k annualHours : ℝ) (efficiency : Fin r → ℝ) (totalWater : ℝ) :
    irrigationEnergyEquivalent
      (convertedPumpingEnergy targetUnitsPerPrintedUnit power k annualHours efficiency)
      totalWater =
    targetUnitsPerPrintedUnit * pumpingEnergyPrinted power k annualHours efficiency /
      totalWater := rfl

#print axioms totalWaterFootprint
#print axioms totalEnergyFootprint
#print axioms totalWaterFootprint_nonneg
#print axioms totalEnergyFootprint_nonneg
#print axioms totalWaterFootprint_common_area_scale
#print axioms totalEnergyFootprint_common_area_scale
#print axioms irrigationEnergyEquivalent
#print axioms irrigationEnergyEquivalent_mul_water
#print axioms pumpingEnergyPrinted
#print axioms pumpingEnergyPrinted_nonneg
#print axioms convertedPumpingEnergy
#print axioms convertedPumpingEnergy_nonneg
#print axioms irrigationEnergyEquivalent_of_convertedPumpingEnergy

end GeoLean.Hydrology.ElGafy2017FootprintAccounting
