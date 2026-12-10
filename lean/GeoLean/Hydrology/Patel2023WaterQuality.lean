import GeoLean.Statistics.WeightedArithmeticIndex

/-!
# Patel et al. (2023) weighted arithmetic groundwater-quality index

DOI `10.3390/w15193512`, publisher PDF marked corrected 18 February 2025.
Physical page 5 states Eqs. (1)–(5) and Table 1.  This module checks the
printed equations and exposes numerical inconsistencies rather than replacing
them by a conventional WQI formula.  In particular, Eq. (3) has no factor of
100 and Eq. (5) sums a common weighted mean over all eleven parameters.
-/

namespace GeoLean.Hydrology.Patel2023WaterQuality

open scoped BigOperators
open GeoLean.Statistics.WeightedArithmeticIndex

/-- The eleven standards in Table 1.  The pH upper acceptable limit 8.5 is the
value consistent with the printed pH unit weight. -/
noncomputable def tableStandards : Fin 11 → ℝ :=
  ![17 / 2, 1, 500, 200, 75, 30, 250, 200, 45, 1, 200]

/-- Table 1's displayed normalization constant, represented exactly as the
printed six-decimal rational rather than as an unrounded computed constant. -/
noncomputable def printedTableK : ℝ := 710461 / 1000000

/-- Table 1's displayed turbidity unit weight. -/
noncomputable def printedTurbidityWeight : ℝ := 83584 / 1000000

/-- The Table 1 standards with turbidity replaced by five.  The source does
not print five in Table 1; this alternative is used only to diagnose `K`. -/
noncomputable def standardsWithTurbidityFive : Fin 11 → ℝ :=
  ![17 / 2, 5, 500, 200, 75, 30, 250, 200, 45, 1, 200]

/-- The printed turbidity weight does not follow Eq. (1) from the same row's
`K = 0.710461` and `S = 1`. -/
theorem turbidity_weight_disagrees_with_equation_one :
    unitWeight printedTableK 1 ≠ printedTurbidityWeight := by
  norm_num [unitWeight, printedTableK, printedTurbidityWeight]

/-- The printed `K` agrees to six-place rounding with Eq. (2) if turbidity's
printed standard one is replaced by five.  The source does not state that
replacement, so this is a discrepancy diagnostic, not a repaired model. -/
theorem turbidity_five_reproduces_printed_K_to_rounding :
    7104605 / 10000000 < normalizationConstant standardsWithTurbidityFive ∧
      normalizationConstant standardsWithTurbidityFive < 7104615 / 10000000 := by
  norm_num [normalizationConstant, standardsWithTurbidityFive, Fin.sum_univ_succ]

/-- Using all eleven standards exactly as listed in Table 1 gives a strictly
smaller constant than Table 1 prints. -/
theorem all_eleven_standards_give_smaller_K :
    normalizationConstant tableStandards < printedTableK := by
  norm_num [normalizationConstant, tableStandards, printedTableK, Fin.sum_univ_succ]

/-- Eq. (3) maps an observation halfway from ideal zero to standard 100 to
one half, not to fifty.  No percentage factor is present in the source. -/
theorem equation_three_is_not_a_percentage :
    qualityRating 50 0 100 = 1 / 2 := by
  norm_num [qualityRating, GeoLean.Statistics.NormalizedDeparture.departure]

/-- For the eleven Table 1 parameters, the two printed lines of Eq. (5) give
eleven copies of the common subindex. -/
theorem equation_five_repeats_common_subindex (weight quality : Fin 11 → ℝ) :
    printedWqi weight quality = 11 * printedSubindex weight quality := by
  rw [printedWqi_eq_card]
  norm_num

/-- Even with qualities confined to `[0,1]`, the outer sum in printed Eq. (5)
can produce an aggregate greater than one. -/
theorem printed_equation_five_can_exceed_one :
    printedWqi (![1, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) = 2 := by
  norm_num [printedWqi, printedSubindex, Fin.sum_univ_two]

/-- On a two-parameter example the printed aggregate is one while the single
weighted average is one half. -/
theorem printed_aggregate_differs_from_single_weighted_mean :
    printedWqi (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) = 1 ∧
      (∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (![0, 1] : Fin 2 → ℝ) i) = 1 / 2 := by
  norm_num [printedWqi, printedSubindex, Fin.sum_univ_two]

#print axioms tableStandards
#print axioms printedTableK
#print axioms printedTurbidityWeight
#print axioms standardsWithTurbidityFive
#print axioms turbidity_weight_disagrees_with_equation_one
#print axioms turbidity_five_reproduces_printed_K_to_rounding
#print axioms all_eleven_standards_give_smaller_K
#print axioms equation_three_is_not_a_percentage
#print axioms equation_five_repeats_common_subindex
#print axioms printed_equation_five_can_exceed_one
#print axioms printed_aggregate_differs_from_single_weighted_mean

end GeoLean.Hydrology.Patel2023WaterQuality
