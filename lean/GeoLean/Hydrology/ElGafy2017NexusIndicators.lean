import GeoLean.Statistics.WeightedArithmeticIndexError
import Mathlib.Tactic

/-!
# Bounded indicator algebra for El-Gafy's water--food--energy nexus index

Source: Inas El-Gafy, *Water--food--energy nexus index: analysis of
water--energy--food nexus of crop's production system applying the indicators
approach*, DOI `10.1007/s13201-017-0551-3`.  The normalized review is
`original_workflow_review.json`, SHA-256
`0ae7ea9b2779fa65b3c03011ed21a71edd8221c34dc832babce5d9588d485211`.

This module covers only exactly justified finite algebra in printed Eqs. (1)--(8),
(15), and (16).  The unindexed summation in Eq. (1) is an unspecified value:
`energy_eq_of_unindexed_sum` requires both its seven-term reading and its equality
to energy as premises.  It does not invent an index or add electricity.  Eqs. (4)--(5)
retain ordinary precedence in `N - C / denominator`; no net-return parentheses are
inserted.  Printed labels (15) and (16) are retained despite the prose references to
Eqs. 13 and 14, and the Eq. (15) left side remains an unconstrained printed value.

The source's J/MJ/TJ, mass, economic-unit, HP, LF, normalization-population,
missing-input, and replay issues are outside these algebraic identities.  No published
number is reproduced and no whole-paper or certificate claim is made.
-/

namespace GeoLean.Hydrology.ElGafy2017NexusIndicators

open scoped BigOperators
open GeoLean.Statistics.WeightedArithmeticIndex
open GeoLean.Statistics.WeightedArithmeticIndexError

/-- The seven printed product terms on the right of Eq. (1), without assigning a
meaning to its unindexed summation sign and without adding an electricity term. -/
noncomputable def printedEnergyTerms
    (q_h q_m q_d q_f q_p q_s q_w h m d f p s w : ℝ) : ℝ :=
  q_h * h + q_m * m + q_d * d + q_f * f + q_p * p + q_s * s + q_w * w

/-- A seven-term interpretation of Eq. (1) is available only when the otherwise
unspecified unindexed sum and its equality to energy are supplied explicitly. -/
theorem energy_eq_of_unindexed_sum
    {E unindexedSum q_h q_m q_d q_f q_p q_s q_w h m d f p s w : ℝ}
    (hsum : unindexedSum = printedEnergyTerms q_h q_m q_d q_f q_p q_s q_w h m d f p s w)
    (henergy : E = unindexedSum) :
    E = printedEnergyTerms q_h q_m q_d q_f q_p q_s q_w h m d f p s w :=
  henergy.trans hsum

/-- Printed Eq. (2): water mass productivity. -/
noncomputable def waterMassProductivity (yieldPerArea waterPerArea : ℝ) : ℝ :=
  yieldPerArea / waterPerArea

/-- Eq. (2) cross-multiplies under the source's nonzero-water premise. -/
theorem waterMassProductivity_mul_water {yieldPerArea waterPerArea : ℝ}
    (hwater : waterPerArea ≠ 0) :
    waterMassProductivity yieldPerArea waterPerArea * waterPerArea = yieldPerArea := by
  exact div_mul_cancel₀ yieldPerArea hwater

/-- Printed Eq. (3): energy mass productivity. -/
noncomputable def energyMassProductivity (yieldPerArea energyPerArea : ℝ) : ℝ :=
  yieldPerArea / energyPerArea

/-- Eq. (3) cross-multiplies under the source's nonzero-energy premise. -/
theorem energyMassProductivity_mul_energy {yieldPerArea energyPerArea : ℝ}
    (henergy : energyPerArea ≠ 0) :
    energyMassProductivity yieldPerArea energyPerArea * energyPerArea = yieldPerArea := by
  exact div_mul_cancel₀ yieldPerArea henergy

/-- Printed Eq. (4), preserving `N - C / w` rather than `(N - C) / w`. -/
noncomputable def economicWaterProductivityPrinted (netReturn cost waterPerArea : ℝ) : ℝ :=
  netReturn - cost / waterPerArea

/-- The printed Eq. (4) is not the parenthesized net-return ratio when return is
nonzero and water is neither zero nor one.  This distinguishes, not repairs, the source. -/
theorem economicWaterProductivityPrinted_ne_netReturn
    {netReturn cost waterPerArea : ℝ}
    (hreturn : netReturn ≠ 0) (hwater : waterPerArea ≠ 0) (hwaterOne : waterPerArea ≠ 1) :
    economicWaterProductivityPrinted netReturn cost waterPerArea ≠
      (netReturn - cost) / waterPerArea := by
  intro heq
  have hmul := congrArg (fun x : ℝ => x * waterPerArea) heq
  unfold economicWaterProductivityPrinted at hmul
  field_simp [hwater] at hmul
  have hfactor : netReturn * (waterPerArea - 1) = 0 := by
    nlinarith
  have hone : waterPerArea - 1 = 0 := (mul_eq_zero.mp hfactor).resolve_left hreturn
  exact hwaterOne (sub_eq_zero.mp hone)

/-- Printed Eq. (5), preserving `N - C / E` rather than `(N - C) / E`. -/
noncomputable def economicEnergyProductivityPrinted (netReturn cost energyPerArea : ℝ) : ℝ :=
  netReturn - cost / energyPerArea

/-- The printed Eq. (5) is distinct from the parenthesized net-return ratio under
nonzero return and energy different from zero and one. -/
theorem economicEnergyProductivityPrinted_ne_netReturn
    {netReturn cost energyPerArea : ℝ}
    (hreturn : netReturn ≠ 0) (henergy : energyPerArea ≠ 0) (henergyOne : energyPerArea ≠ 1) :
    economicEnergyProductivityPrinted netReturn cost energyPerArea ≠
      (netReturn - cost) / energyPerArea := by
  intro heq
  have hmul := congrArg (fun x : ℝ => x * energyPerArea) heq
  unfold economicEnergyProductivityPrinted at hmul
  field_simp [henergy] at hmul
  have hfactor : netReturn * (energyPerArea - 1) = 0 := by
    nlinarith
  have hone : energyPerArea - 1 = 0 := (mul_eq_zero.mp hfactor).resolve_left hreturn
  exact henergyOne (sub_eq_zero.mp hone)

/-- Printed Eq. (6): the finite weighted arithmetic mean.  This reuses the shared
weighted-mean core, not the separate Patel-specific outer-sum aggregate. -/
noncomputable def wefni {Index : Type*} [Fintype Index]
    (weight normalized : Index → ℝ) : ℝ :=
  printedSubindex weight normalized

/-- Eq. (6) reduces to the weighted sum when weights sum to one. -/
theorem wefni_of_weights_sum_one {Index : Type*} [Fintype Index]
    (weight normalized : Index → ℝ) (hweights : ∑ i, weight i = 1) :
    wefni weight normalized = ∑ i, weight i * normalized i := by
  exact printedSubindex_of_weights_sum_one weight normalized hweights

/-- Eq. (6) lies in `[0,1]` for normalized scores in `[0,1]`, nonnegative weights,
and a strictly positive weight sum. -/
theorem wefni_mem_Icc {Index : Type*} [Fintype Index]
    (weight normalized : Index → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hsum : 0 < ∑ i, weight i)
    (hnormalized : ∀ i, normalized i ∈ Set.Icc 0 1) :
    wefni weight normalized ∈ Set.Icc 0 1 := by
  exact printedSubindex_mem_Icc weight normalized hweight hsum hnormalized

/-- A uniform normalized-score error is preserved by Eq. (6) under nonnegative
weights with positive sum.  No paper-specific uncertainty magnitude is supplied. -/
theorem abs_wefni_sub_le {Index : Type*} [Fintype Index]
    (weight normalized reference : Index → ℝ) (tolerance : ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hsum : 0 < ∑ i, weight i)
    (herror : ∀ i, |normalized i - reference i| ≤ tolerance) :
    |wefni weight normalized - wefni weight reference| ≤ tolerance := by
  exact abs_printedSubindex_sub_le weight normalized reference tolerance hweight hsum herror

/-- Printed Eq. (7): min--max normalization when the maximum is preferred. -/
noncomputable def maximumPreferred (value minimum maximum : ℝ) : ℝ :=
  (value - minimum) / (maximum - minimum)

/-- Printed Eq. (8): inverse min--max normalization when the minimum is preferred. -/
noncomputable def minimumPreferred (value minimum maximum : ℝ) : ℝ :=
  (maximum - value) / (maximum - minimum)

/-- Eq. (7) maps the supplied minimum to zero. -/
theorem maximumPreferred_at_minimum (minimum maximum : ℝ) :
    maximumPreferred minimum minimum maximum = 0 := by
  simp [maximumPreferred]

/-- Eq. (7) maps the supplied maximum to one when the extrema differ. -/
theorem maximumPreferred_at_maximum {minimum maximum : ℝ} (hmax : maximum ≠ minimum) :
    maximumPreferred maximum minimum maximum = 1 := by
  exact div_self (sub_ne_zero.mpr hmax)

/-- Eq. (8) maps the supplied minimum to one when the extrema differ. -/
theorem minimumPreferred_at_minimum {minimum maximum : ℝ} (hmax : maximum ≠ minimum) :
    minimumPreferred minimum minimum maximum = 1 := by
  exact div_self (sub_ne_zero.mpr hmax)

/-- Eq. (8) maps the supplied maximum to zero. -/
theorem minimumPreferred_at_maximum (minimum maximum : ℝ) :
    minimumPreferred maximum minimum maximum = 0 := by
  simp [minimumPreferred]

/-- The two printed normalizations sum to one for nonconstant extrema. -/
theorem maximumPreferred_add_minimumPreferred {value minimum maximum : ℝ}
    (hmax : maximum ≠ minimum) :
    maximumPreferred value minimum maximum + minimumPreferred value minimum maximum = 1 := by
  unfold maximumPreferred minimumPreferred
  rw [← add_div, show value - minimum + (maximum - value) = maximum - minimum by ring]
  exact div_self (sub_ne_zero.mpr hmax)

/-- Eq. (7) is in `[0,1]` when the value lies between strictly ordered extrema. -/
theorem maximumPreferred_mem_Icc {value minimum maximum : ℝ}
    (hextrema : minimum < maximum) (hvalue : value ∈ Set.Icc minimum maximum) :
    maximumPreferred value minimum maximum ∈ Set.Icc 0 1 := by
  have hdenominator : 0 < maximum - minimum := sub_pos.mpr hextrema
  exact ⟨div_nonneg (sub_nonneg.mpr hvalue.1) hdenominator.le,
    (div_le_one hdenominator).mpr (sub_le_sub_right hvalue.2 minimum)⟩

/-- Eq. (8) is in `[0,1]` when the value lies between strictly ordered extrema. -/
theorem minimumPreferred_mem_Icc {value minimum maximum : ℝ}
    (hextrema : minimum < maximum) (hvalue : value ∈ Set.Icc minimum maximum) :
    minimumPreferred value minimum maximum ∈ Set.Icc 0 1 := by
  have hdenominator : 0 < maximum - minimum := sub_pos.mpr hextrema
  exact ⟨div_nonneg (sub_nonneg.mpr hvalue.2) hdenominator.le,
    (div_le_one hdenominator).mpr (sub_le_sub_left hvalue.1 maximum)⟩

/-- Right side of printed Eq. (15), whose prose calls it Eq. 13.  The source's
`d(d)` left side is deliberately not renamed to `d(c)` here. -/
noncomputable def dieselPerHectarePrintedRhs (machineHours hourlyFuel : ℝ) : ℝ :=
  machineHours * hourlyFuel

/-- Printed Eq. (16), whose prose calls it Eq. 14; the denominator is `KPL` only.
HP's unit and LF's percent convention remain external premises. -/
noncomputable def hourlyFuelPrinted (K HP LF KPL : ℝ) : ℝ :=
  K * HP * LF / KPL

/-- Eq. (16) cross-multiplies by nonzero `KPL`, without choosing an HP/LF convention. -/
theorem hourlyFuelPrinted_mul_KPL {K HP LF KPL : ℝ} (hKPL : KPL ≠ 0) :
    hourlyFuelPrinted K HP LF KPL * KPL = K * HP * LF := by
  exact div_mul_cancel₀ (K * HP * LF) hKPL

/-- Substitution of separately supplied printed Eqs. (15) and (16), retaining the
unspecified Eq. (15) left side and requiring no silent notation repair. -/
theorem diesel_eq_expanded_of_printed_equations
    {printedLeft machineHours hourlyFuel K HP LF KPL : ℝ}
    (h15 : printedLeft = dieselPerHectarePrintedRhs machineHours hourlyFuel)
    (h16 : hourlyFuel = hourlyFuelPrinted K HP LF KPL) :
    printedLeft = machineHours * (K * HP * LF / KPL) := by
  rw [h15, dieselPerHectarePrintedRhs, h16, hourlyFuelPrinted]

#print axioms printedEnergyTerms
#print axioms energy_eq_of_unindexed_sum
#print axioms waterMassProductivity
#print axioms waterMassProductivity_mul_water
#print axioms energyMassProductivity
#print axioms energyMassProductivity_mul_energy
#print axioms economicWaterProductivityPrinted
#print axioms economicWaterProductivityPrinted_ne_netReturn
#print axioms economicEnergyProductivityPrinted
#print axioms economicEnergyProductivityPrinted_ne_netReturn
#print axioms wefni
#print axioms wefni_of_weights_sum_one
#print axioms wefni_mem_Icc
#print axioms abs_wefni_sub_le
#print axioms maximumPreferred
#print axioms minimumPreferred
#print axioms maximumPreferred_at_minimum
#print axioms maximumPreferred_at_maximum
#print axioms minimumPreferred_at_minimum
#print axioms minimumPreferred_at_maximum
#print axioms maximumPreferred_add_minimumPreferred
#print axioms maximumPreferred_mem_Icc
#print axioms minimumPreferred_mem_Icc
#print axioms dieselPerHectarePrintedRhs
#print axioms hourlyFuelPrinted
#print axioms hourlyFuelPrinted_mul_KPL
#print axioms diesel_eq_expanded_of_printed_equations

end GeoLean.Hydrology.ElGafy2017NexusIndicators
