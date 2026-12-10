import Mathlib

/-!
# Bounded algebra for quantity--quality--EFR water-scarcity accounting

Source: Liu, Liu and Yang, *Ecological Indicators* 60 (2016), 434--441,
DOI `10.1016/j.ecolind.2015.07.019`, publisher version of record.
Physical page 2 (printed page 435), Section 2.2, prints Eqs. (1)--(3).
Physical page 3 (printed page 436), Section 2.4, Table 1 and Eqs. (4)--(5),
and Section 2.5, Eq. (6), supply the remaining closures.  Physical page 4
(printed page 437) states `GWF (m³)`, `L (kg/yr)`, and concentrations in
`mg/L`.

This module proves only denominator-aware real algebra.  It does not execute
APEX, supply raw data, validate rounded reported values, or prove the full
paper.  Equation (1)'s vertical bar is structured display notation and is not
encoded as an arithmetic operation.

Equation (5) prints a percentage `Pij`.  The formal argument `p` is instead a
fraction, with `percentageFraction P = P/100`.  Equation (6) is transcribed by
`greyWaterQuotient`; `printedUnitGreyWaterVolume` separately makes the
coherent `kg/yr`, `mg/L` to `m³/yr` conversion factor `1000` explicit.
-/

namespace GeoLean.Hydrology.QQEAlgebra

open scoped BigOperators

/-- Blue-water availability after environmental allocation, Eq. (2). -/
noncomputable def blueWaterAvailability (BWR EFR : ℝ) : ℝ := BWR - EFR

/-- Consumptive blue-water footprint, Eq. (2). -/
noncomputable def blueWaterFootprint (W R : ℝ) : ℝ := W * R

/-- Quantity-scarcity index, Eq. (2).  Real division requires the positive
availability hypothesis supplied by each theorem that uses the ratio. -/
noncomputable def quantityIndex (BWR EFR W R : ℝ) : ℝ :=
  blueWaterFootprint W R / blueWaterAvailability BWR EFR

/-- Quality-scarcity index, Eq. (3). -/
noncomputable def qualityIndex (BWR GWF : ℝ) : ℝ := GWF / BWR

/-- Convert a percentage number to the fractional multiplier required by the
unit-coherent reading of Eq. (5). -/
noncomputable def percentageFraction (P : ℝ) : ℝ := P / 100

/-- Monthly Tennant allocation with `n` days, mean daily flow `Q` in `m³/s`,
and a fractional (not percentage-number) habitat allocation `p`. -/
noncomputable def monthlyTennantVolume (n Q p : ℝ) : ℝ := 86400 * n * Q * p

/-- Annual river allocation at fixed habitat level `j`, represented by the
sum over the twelve calendar months in Eq. (4).  The fixed `j` is implicit in
the three monthly input functions. -/
noncomputable def annualTennantVolume (n Q p : Fin 12 → ℝ) : ℝ :=
  ∑ i, monthlyTennantVolume (n i) (Q i) (p i)

/-- Dilution quotient transcribed from Eq. (6), in already coherent units. -/
noncomputable def greyWaterQuotient (L Cmax Cnat : ℝ) : ℝ := L / (Cmax - Cnat)

/-- Eq. (6) after multiplication by an explicit unit-conversion factor. -/
noncomputable def unitConvertedGreyWaterQuotient (conversion L Cmax Cnat : ℝ) : ℝ :=
  conversion * greyWaterQuotient L Cmax Cnat

/-- Numeric conversion from `(kg/yr)/(mg/L)` to `m³/yr`:
`1 kg = 10^6 mg` and `1 m³ = 1000 L`, hence the factor is `1000`. -/
noncomputable def printedGreyWaterConversion : ℝ := 1000

/-- Unit-coherent Eq. (6) for the printed `L (kg/yr)`, `Cmax`, `Cnat (mg/L)`
and output `GWF (m³)`; with annual inputs the output is `m³/yr`. -/
noncomputable def printedUnitGreyWaterVolume (L Cmax Cnat : ℝ) : ℝ :=
  unitConvertedGreyWaterQuotient printedGreyWaterConversion L Cmax Cnat

/-- Positive blue-water availability is exactly the denominator guard used
for Eq. (2). -/
theorem blueWaterAvailability_pos {BWR EFR : ℝ} (hBWR : 0 < BWR)
    (hEFR : EFR < BWR) : 0 < blueWaterAvailability BWR EFR := by
  unfold blueWaterAvailability
  have hBWR' := hBWR
  linarith

/-- QQE-LEAN-1, nonnegativity: `BWR>0`, `W,R>=0`, and `EFR<BWR`
make the quantity index nonnegative. -/
theorem quantityIndex_nonneg {BWR EFR W R : ℝ} (hBWR : 0 < BWR)
    (hW : 0 ≤ W) (hR : 0 ≤ R) (hEFR : EFR < BWR) :
    0 ≤ quantityIndex BWR EFR W R := by
  exact div_nonneg (mul_nonneg hW hR)
    (blueWaterAvailability_pos hBWR hEFR).le

/-- QQE-LEAN-1, threshold: under the same denominator guard, the quantity
index exceeds one exactly when consumptive use exceeds available water. -/
theorem quantityIndex_gt_one_iff {BWR EFR W R : ℝ} (hBWR : 0 < BWR)
    (hW : 0 ≤ W) (hR : 0 ≤ R) (hEFR : EFR < BWR) :
    1 < quantityIndex BWR EFR W R ↔ W * R > BWR - EFR := by
  have hden := blueWaterAvailability_pos hBWR hEFR
  have _hWR : 0 ≤ W * R := mul_nonneg hW hR
  simpa [quantityIndex, blueWaterFootprint, blueWaterAvailability] using
    (lt_div_iff₀ hden : (1 : ℝ) < W * R / (BWR - EFR) ↔ 1 * (BWR - EFR) < W * R)

/-- QQE-LEAN-2: with positive consumptive use, increasing EFR strictly
increases the quantity index while both allocations remain below `BWR`. -/
theorem quantityIndex_strictMono {BWR W R EFR₁ EFR₂ : ℝ} (hBWR : 0 < BWR)
    (hWR : 0 < W * R) (hEFR : EFR₁ < EFR₂) (hEFR₂ : EFR₂ < BWR) :
    quantityIndex BWR EFR₁ W R < quantityIndex BWR EFR₂ W R := by
  have hEFR₁ : EFR₁ < BWR := hEFR.trans hEFR₂
  have hden₁ := blueWaterAvailability_pos hBWR hEFR₁
  have hden₂ := blueWaterAvailability_pos hBWR hEFR₂
  unfold quantityIndex blueWaterFootprint blueWaterAvailability
  apply (div_lt_div_iff₀ hden₁ hden₂).2
  simpa [mul_comm] using
    mul_lt_mul_of_pos_left (show BWR - EFR₂ < BWR - EFR₁ by linarith) hWR

/-- Strict monotonicity on the complete physically meaningful denominator
 domain `EFR < BWR`. -/
theorem quantityIndex_strictMonoOn (BWR W R : ℝ) (hBWR : 0 < BWR)
    (hWR : 0 < W * R) :
    StrictMonoOn (fun EFR : ℝ => quantityIndex BWR EFR W R) (Set.Iio BWR) := by
  intro EFR₁ _hEFR₁ EFR₂ hEFR₂ hEFR
  exact quantityIndex_strictMono hBWR hWR hEFR hEFR₂

/-- QQE-LEAN-3, nonnegativity of Eq. (3). -/
theorem qualityIndex_nonneg {BWR GWF : ℝ} (hBWR : 0 < BWR) (hGWF : 0 ≤ GWF) :
    0 ≤ qualityIndex BWR GWF := by
  exact div_nonneg hGWF hBWR.le

/-- QQE-LEAN-3, threshold of Eq. (3). -/
theorem qualityIndex_gt_one_iff {BWR GWF : ℝ} (hBWR : 0 < BWR)
    (hGWF : 0 ≤ GWF) : 1 < qualityIndex BWR GWF ↔ GWF > BWR := by
  have _hGWF := hGWF
  simpa [qualityIndex] using
    (lt_div_iff₀ hBWR : (1 : ℝ) < GWF / BWR ↔ 1 * BWR < GWF)

/-- Percentage conversion preserves nonnegativity. -/
theorem percentageFraction_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ percentageFraction P := by
  exact div_nonneg hP (by norm_num)

/-- QQE-LEAN-4: a monthly term is nonnegative for nonnegative days, flow,
and fractional habitat allocation. -/
theorem monthlyTennantVolume_nonneg {n Q p : ℝ}
    (hn : 0 ≤ n) (hQ : 0 ≤ Q) (hp : 0 ≤ p) :
    0 ≤ monthlyTennantVolume n Q p := by
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn) hQ) hp

/-- Monthly terms are monotone in the fractional habitat allocation. -/
theorem monthlyTennantVolume_mono {n Q p₁ p₂ : ℝ}
    (hn : 0 ≤ n) (hQ : 0 ≤ Q) (hp : p₁ ≤ p₂) :
    monthlyTennantVolume n Q p₁ ≤ monthlyTennantVolume n Q p₂ := by
  exact mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg (by norm_num) hn) hQ)

/-- The percentage-aware form of Eq. (5) is the printed `3600 × 24` formula
with `P/100`, not with the percentage number `P` itself. -/
theorem monthlyTennantVolume_percentage (n Q P : ℝ) :
    monthlyTennantVolume n Q (percentageFraction P) =
      (3600 * 24 * n * Q * P) / 100 := by
  unfold monthlyTennantVolume percentageFraction
  ring

/-- QQE-LEAN-4: the twelve-month sum is nonnegative. -/
theorem annualTennantVolume_nonneg {n Q p : Fin 12 → ℝ}
    (hn : ∀ i, 0 ≤ n i) (hQ : ∀ i, 0 ≤ Q i) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ annualTennantVolume n Q p := by
  exact Finset.sum_nonneg fun i _ => monthlyTennantVolume_nonneg (hn i) (hQ i) (hp i)

/-- The twelve-month sum is monotone under a pointwise increase in fractional
habitat allocation. -/
theorem annualTennantVolume_mono {n Q p₁ p₂ : Fin 12 → ℝ}
    (hn : ∀ i, 0 ≤ n i) (hQ : ∀ i, 0 ≤ Q i) (hp : ∀ i, p₁ i ≤ p₂ i) :
    annualTennantVolume n Q p₁ ≤ annualTennantVolume n Q p₂ := by
  exact Finset.sum_le_sum fun i _ => monthlyTennantVolume_mono (hn i) (hQ i) (hp i)

/-- QQE-LEAN-5: positive load and `Cnat<Cmax` make Eq. (6) positive. -/
theorem greyWaterQuotient_pos {L Cmax Cnat : ℝ} (hL : 0 < L)
    (hC : Cnat < Cmax) : 0 < greyWaterQuotient L Cmax Cnat := by
  exact div_pos hL (sub_pos.mpr hC)

/-- At fixed positive load and fixed `Cmax`, Eq. (6) strictly increases with
natural background concentration on `Cnat<Cmax`. -/
theorem greyWaterQuotient_strictMono {L Cmax Cnat₁ Cnat₂ : ℝ} (hL : 0 < L)
    (hC₁ : Cnat₁ < Cmax) (hC₂ : Cnat₂ < Cmax) (hC : Cnat₁ < Cnat₂) :
    greyWaterQuotient L Cmax Cnat₁ < greyWaterQuotient L Cmax Cnat₂ := by
  have hden₁ : 0 < Cmax - Cnat₁ := sub_pos.mpr hC₁
  have hden₂ : 0 < Cmax - Cnat₂ := sub_pos.mpr hC₂
  unfold greyWaterQuotient
  apply (div_lt_div_iff₀ hden₁ hden₂).2
  simpa [mul_comm] using
    mul_lt_mul_of_pos_left (show Cmax - Cnat₂ < Cmax - Cnat₁ by linarith) hL

/-- Strict monotonicity of Eq. (6) on its full denominator-safe domain. -/
theorem greyWaterQuotient_strictMonoOn (L Cmax : ℝ) (hL : 0 < L) :
    StrictMonoOn (fun Cnat : ℝ => greyWaterQuotient L Cmax Cnat) (Set.Iio Cmax) := by
  intro Cnat₁ hC₁ Cnat₂ hC₂ hC
  exact greyWaterQuotient_strictMono hL hC₁ hC₂ hC

/-- Any fixed positive unit-conversion factor preserves positivity. -/
theorem unitConvertedGreyWaterQuotient_pos {conversion L Cmax Cnat : ℝ}
    (hconversion : 0 < conversion) (hL : 0 < L) (hC : Cnat < Cmax) :
    0 < unitConvertedGreyWaterQuotient conversion L Cmax Cnat := by
  exact mul_pos hconversion (greyWaterQuotient_pos hL hC)

/-- Any fixed positive unit-conversion factor preserves strict monotonicity
in `Cnat`. -/
theorem unitConvertedGreyWaterQuotient_strictMono
    {conversion L Cmax Cnat₁ Cnat₂ : ℝ} (hconversion : 0 < conversion)
    (hL : 0 < L) (hC₁ : Cnat₁ < Cmax) (hC₂ : Cnat₂ < Cmax)
    (hC : Cnat₁ < Cnat₂) :
    unitConvertedGreyWaterQuotient conversion L Cmax Cnat₁ <
      unitConvertedGreyWaterQuotient conversion L Cmax Cnat₂ := by
  exact mul_lt_mul_of_pos_left
    (greyWaterQuotient_strictMono hL hC₁ hC₂ hC) hconversion

/-- Strict monotonicity after conversion on the full `Cnat<Cmax` domain. -/
theorem unitConvertedGreyWaterQuotient_strictMonoOn (conversion L Cmax : ℝ)
    (hconversion : 0 < conversion) (hL : 0 < L) :
    StrictMonoOn
      (fun Cnat : ℝ => unitConvertedGreyWaterQuotient conversion L Cmax Cnat)
      (Set.Iio Cmax) := by
  intro Cnat₁ hC₁ Cnat₂ hC₂ hC
  exact unitConvertedGreyWaterQuotient_strictMono hconversion hL hC₁ hC₂ hC

/-- The coherent printed-unit conversion is exactly `1000`, not an inferred
 empirical calibration constant. -/
theorem printedGreyWaterConversion_eq_1000 : printedGreyWaterConversion = 1000 := rfl

/-- The factor required by the printed units is positive. -/
theorem printedGreyWaterConversion_pos : 0 < printedGreyWaterConversion := by
  norm_num [printedGreyWaterConversion]

/-- Positivity of Eq. (6) with the printed-unit conversion made explicit. -/
theorem printedUnitGreyWaterVolume_pos {L Cmax Cnat : ℝ} (hL : 0 < L)
    (hC : Cnat < Cmax) : 0 < printedUnitGreyWaterVolume L Cmax Cnat := by
  exact unitConvertedGreyWaterQuotient_pos printedGreyWaterConversion_pos hL hC

/-- The printed-unit conversion preserves strict monotonicity in `Cnat`. -/
theorem printedUnitGreyWaterVolume_strictMonoOn (L Cmax : ℝ) (hL : 0 < L) :
    StrictMonoOn (fun Cnat : ℝ => printedUnitGreyWaterVolume L Cmax Cnat)
      (Set.Iio Cmax) := by
  exact unitConvertedGreyWaterQuotient_strictMonoOn
    printedGreyWaterConversion L Cmax printedGreyWaterConversion_pos hL

#print axioms blueWaterAvailability
#print axioms blueWaterFootprint
#print axioms quantityIndex
#print axioms qualityIndex
#print axioms percentageFraction
#print axioms monthlyTennantVolume
#print axioms annualTennantVolume
#print axioms greyWaterQuotient
#print axioms unitConvertedGreyWaterQuotient
#print axioms printedGreyWaterConversion
#print axioms printedUnitGreyWaterVolume
#print axioms blueWaterAvailability_pos
#print axioms quantityIndex_nonneg
#print axioms quantityIndex_gt_one_iff
#print axioms quantityIndex_strictMono
#print axioms quantityIndex_strictMonoOn
#print axioms qualityIndex_nonneg
#print axioms qualityIndex_gt_one_iff
#print axioms percentageFraction_nonneg
#print axioms monthlyTennantVolume_nonneg
#print axioms monthlyTennantVolume_mono
#print axioms monthlyTennantVolume_percentage
#print axioms annualTennantVolume_nonneg
#print axioms annualTennantVolume_mono
#print axioms greyWaterQuotient_pos
#print axioms greyWaterQuotient_strictMono
#print axioms greyWaterQuotient_strictMonoOn
#print axioms unitConvertedGreyWaterQuotient_pos
#print axioms unitConvertedGreyWaterQuotient_strictMono
#print axioms unitConvertedGreyWaterQuotient_strictMonoOn
#print axioms printedGreyWaterConversion_eq_1000
#print axioms printedGreyWaterConversion_pos
#print axioms printedUnitGreyWaterVolume_pos
#print axioms printedUnitGreyWaterVolume_strictMonoOn

end GeoLean.Hydrology.QQEAlgebra
