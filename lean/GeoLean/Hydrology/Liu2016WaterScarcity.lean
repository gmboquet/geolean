import GeoLean.Hydrology.QQEAlgebra

/-!
# Source-bound synthetic checks for Liu, Liu and Yang (2016)

DOI `10.1016/j.ecolind.2015.07.019`, publisher version of record,
*Ecological Indicators* 60 (2016), 434--441.  The general source-anchored
claims are in `GeoLean.Hydrology.QQEAlgebra`.

Table 1 on physical page 3 (printed page 436) gives the Good habitat row as
20 percent for October--March and 40 percent for April--September.  These
checks convert those percentage numbers to fractions before applying Eq. (5).
The grey-water checks use Eq. (6) on physical page 3 and the printed units on
physical page 4 (printed page 437).  They are synthetic unit checks, not the
paper's rounded Huangqihai results and not an APEX or data replay.
-/

namespace GeoLean.Hydrology.Liu2016WaterScarcity

open GeoLean.Hydrology.QQEAlgebra

/-- Table 1, Good habitat, October--March: percentage number 20. -/
noncomputable def goodHabitatOctoberMarchPercentage : ℝ := 20

/-- Table 1, Good habitat, April--September: percentage number 40. -/
noncomputable def goodHabitatAprilSeptemberPercentage : ℝ := 40

/-- The October--March Good allocation is the fraction `1/5`. -/
theorem goodHabitatOctoberMarchFraction :
    percentageFraction goodHabitatOctoberMarchPercentage = 1 / 5 := by
  norm_num [percentageFraction, goodHabitatOctoberMarchPercentage]

/-- The April--September Good allocation is the fraction `2/5`. -/
theorem goodHabitatAprilSeptemberFraction :
    percentageFraction goodHabitatAprilSeptemberPercentage = 2 / 5 := by
  norm_num [percentageFraction, goodHabitatAprilSeptemberPercentage]

/-- Synthetic one-day, unit-flow October--March check: `86400*(1/5)` `m³`. -/
theorem octoberMarch_oneDay_unitFlow_check :
    monthlyTennantVolume 1 1
      (percentageFraction goodHabitatOctoberMarchPercentage) = 17280 := by
  norm_num [monthlyTennantVolume, percentageFraction,
    goodHabitatOctoberMarchPercentage]

/-- Synthetic one-day, unit-flow April--September check: `86400*(2/5)` `m³`. -/
theorem aprilSeptember_oneDay_unitFlow_check :
    monthlyTennantVolume 1 1
      (percentageFraction goodHabitatAprilSeptemberPercentage) = 34560 := by
  norm_num [monthlyTennantVolume, percentageFraction,
    goodHabitatAprilSeptemberPercentage]

/-- Twelve identical synthetic April--September unit-flow days sum to
`12*34560 = 414720`; this checks the finite `Fin 12` aggregation only. -/
theorem twelveMonth_synthetic_sum_check :
    annualTennantVolume (fun _ => 1) (fun _ => 1)
      (fun _ => percentageFraction goodHabitatAprilSeptemberPercentage) = 414720 := by
  norm_num [annualTennantVolume, monthlyTennantVolume, percentageFraction,
    goodHabitatAprilSeptemberPercentage, Fin.sum_univ_succ]

/-- A synthetic Eq. (2) threshold check, unrelated to the rounded case-study
values: `W*R=8`, `BWR-EFR=5`, hence the quantity index is `8/5>1`. -/
theorem synthetic_quantity_threshold_check :
    quantityIndex 10 5 4 2 = 8 / 5 ∧ 1 < quantityIndex 10 5 4 2 := by
  norm_num [quantityIndex, blueWaterFootprint, blueWaterAvailability]

/-- A synthetic Eq. (3) threshold check: `GWF/BWR=20/10=2>1`. -/
theorem synthetic_quality_threshold_check :
    qualityIndex 10 20 = 2 ∧ 1 < qualityIndex 10 20 := by
  norm_num [qualityIndex]

/-- Synthetic printed-unit Eq. (6) check: with `L=1 kg/yr`,
`Cmax=1 mg/L`, and `Cnat=0 mg/L`, the coherent result is `1000 m³/yr`;
raising `Cnat` to `1/2 mg/L` gives `2000 m³/yr`. -/
theorem synthetic_printedUnit_greyWater_check :
    printedUnitGreyWaterVolume 1 1 0 = 1000 ∧
      printedUnitGreyWaterVolume 1 1 (1 / 2) = 2000 ∧
      printedUnitGreyWaterVolume 1 1 0 < printedUnitGreyWaterVolume 1 1 (1 / 2) := by
  norm_num [printedUnitGreyWaterVolume, unitConvertedGreyWaterQuotient,
    printedGreyWaterConversion, greyWaterQuotient]

#print axioms goodHabitatOctoberMarchPercentage
#print axioms goodHabitatAprilSeptemberPercentage
#print axioms goodHabitatOctoberMarchFraction
#print axioms goodHabitatAprilSeptemberFraction
#print axioms octoberMarch_oneDay_unitFlow_check
#print axioms aprilSeptember_oneDay_unitFlow_check
#print axioms twelveMonth_synthetic_sum_check
#print axioms synthetic_quantity_threshold_check
#print axioms synthetic_quality_threshold_check
#print axioms synthetic_printedUnit_greyWater_check

end GeoLean.Hydrology.Liu2016WaterScarcity
