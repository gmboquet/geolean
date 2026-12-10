import Mathlib.Tactic

/-!
# Bounded deep-soil restoration inventory algebra

Lan et al., *Long-term vegetation restoration increases deep soil carbon
storage in the Northern Loess Plateau*, Scientific Reports 11, 13758 (2021),
DOI `10.1038/s41598-021-93157-0`; original PDF SHA-256
`b44771465906f66e35bcfb913e45bb3cc8d853b22cfb3459e7482f363148eb11`.
The equation anchors are physical page 3, Eqs. (1)-(4). Displayed-value anchors
are physical page 5, Table 2 and total-carbon prose, physical page 6, Figure 4
and water/ratio prose, and physical page 9, trade-off discussion.

Only DRS-PD1 through DRS-PD5 and the displayed-arithmetic part of DRS-PD6 are
formalized. Rational scalars use the source's fixed units; Lean does not infer
physical dimensions. Eq. (1) uses `gravelPercent / 100` for the printed `δ%`
and retains the printed final division by 100. Eq. (2) uses fresh mass and the
printed gravimetric-percent correction. Eq. (3) retains the printed denominator
`waterDensity * 10`; its conversion theorem separates percent-to-fraction and
cm-to-mm factors without rescaling any source observation.

Eq. (4) is preserved as forestry `A` minus farmland `F`. The separately named
`positiveSWSDepletion` is `F - A`, not a restatement of the printed sign.
Table 2 checks use displayed decimals as exact rational review inputs. They do
not reconstruct unrounded profiles, infer an aggregation rule, or reconcile the
17.6 m and 15.4 m truncated profiles. The twelve sublayer sums disagree with
the printed 0-20 m means; the water prose also has unresolved sign and scale
differences. No complete-paper, statistical-replay, or causal claim is made.
-/

namespace GeoLean.Dynamics.DeepSoilRestorationInventory

/-- Eq. (2): fresh-mass to dry bulk-density correction. With mass in g and
volume in cm³, the numerical result is in g cm^-3. -/
def dryBulkDensity (freshMass gravimetricWaterPercent volume : ℚ) : ℚ :=
  freshMass / ((1 + gravimetricWaterPercent / 100) * volume)

/-- Eq. (2) is fresh mass corrected to dry mass, then divided by volume. -/
theorem dry_bulk_density_eq_dry_mass_div_volume
    (freshMass gravimetricWaterPercent volume : ℚ) :
    dryBulkDensity freshMass gravimetricWaterPercent volume =
      (freshMass / (1 + gravimetricWaterPercent / 100)) / volume := by
  rw [dryBulkDensity, div_div]

/-- Eq. (2) clears its complete denominator exactly. Both printed denominator
factors are explicitly nonzero. -/
theorem dry_bulk_density_mass_balance
    (freshMass gravimetricWaterPercent volume : ℚ)
    (correctionNonzero : 1 + gravimetricWaterPercent / 100 ≠ 0)
    (volumeNonzero : volume ≠ 0) :
    dryBulkDensity freshMass gravimetricWaterPercent volume *
        ((1 + gravimetricWaterPercent / 100) * volume) = freshMass := by
  unfold dryBulkDensity
  exact div_mul_cancel₀ freshMass (mul_ne_zero correctionNonzero volumeNonzero)

/-- Positive fresh mass, volume, and gravimetric correction factor give the
strictly positive physical dry-bulk-density branch. -/
theorem dry_bulk_density_positive
    (freshMass gravimetricWaterPercent volume : ℚ)
    (freshMassPositive : 0 < freshMass)
    (correctionPositive : 0 < 1 + gravimetricWaterPercent / 100)
    (volumePositive : 0 < volume) :
    0 < dryBulkDensity freshMass gravimetricWaterPercent volume := by
  unfold dryBulkDensity
  exact div_pos freshMassPositive (mul_pos correctionPositive volumePositive)

/-- Eq. (1), used for either SOC or SIC layer inventory. Carbon content is in
g kg^-1, thickness in cm, bulk density in g cm^-3, and the result in kg m^-2. -/
def carbonInventory
    (gravelPercent carbonContent thicknessCm bulkDensity : ℚ) : ℚ :=
  ((1 - gravelPercent / 100) * carbonContent * thicknessCm * bulkDensity) / 100

/-- Multiplication by 100 exposes Eq. (1)'s printed unit-conversion coefficient
without any denominator premise. -/
theorem carbon_inventory_scaled_by_100
    (gravelPercent carbonContent thicknessCm bulkDensity : ℚ) :
    100 * carbonInventory gravelPercent carbonContent thicknessCm bulkDensity =
      (1 - gravelPercent / 100) * carbonContent * thicknessCm * bulkDensity := by
  unfold carbonInventory
  ring

/-- The source-stated zero-gravel branch of Eq. (1), retaining the printed
final division by 100. -/
theorem carbon_inventory_zero_gravel
    (carbonContent thicknessCm bulkDensity : ℚ) :
    carbonInventory 0 carbonContent thicknessCm bulkDensity =
      carbonContent * thicknessCm * bulkDensity / 100 := by
  unfold carbonInventory
  ring

/-- Physical nonnegative inputs and gravel percentage between 0 and 100 give a
nonnegative layer carbon inventory. -/
theorem carbon_inventory_nonneg
    (gravelPercent carbonContent thicknessCm bulkDensity : ℚ)
    (_gravelNonnegative : 0 ≤ gravelPercent)
    (gravelLeHundred : gravelPercent ≤ 100)
    (carbonNonnegative : 0 ≤ carbonContent)
    (thicknessNonnegative : 0 ≤ thicknessCm)
    (densityNonnegative : 0 ≤ bulkDensity) :
    0 ≤ carbonInventory gravelPercent carbonContent thicknessCm bulkDensity := by
  have nonGravelNonnegative : 0 ≤ 1 - gravelPercent / 100 := by
    linarith
  unfold carbonInventory
  exact div_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg nonGravelNonnegative carbonNonnegative)
        thicknessNonnegative)
      densityNonnegative)
    (by norm_num)

/-- Eq. (3): equivalent soil-water depth in mm from gravimetric percent,
thickness in cm, and matching bulk/water densities in g cm^-3. -/
def soilWaterStorage
    (gravimetricWaterPercent thicknessCm bulkDensity waterDensity : ℚ) : ℚ :=
  gravimetricWaterPercent * thicknessCm * bulkDensity / (waterDensity * 10)

/-- Eq. (3) is exactly percent-to-fraction conversion, the bulk/water density
ratio, and conversion from cm to 10 mm. No numerical water-density value is
assumed. -/
theorem water_storage_percent_cm_conversion
    (gravimetricWaterPercent thicknessCm bulkDensity waterDensity : ℚ)
    (waterDensityNonzero : waterDensity ≠ 0) :
    soilWaterStorage gravimetricWaterPercent thicknessCm bulkDensity waterDensity =
      (gravimetricWaterPercent / 100) * thicknessCm *
        (bulkDensity / waterDensity) * 10 := by
  unfold soilWaterStorage
  field_simp [waterDensityNonzero]
  ring

/-- Eq. (3) clears its printed denominator when water density is nonzero. -/
theorem water_storage_mass_balance
    (gravimetricWaterPercent thicknessCm bulkDensity waterDensity : ℚ)
    (waterDensityNonzero : waterDensity ≠ 0) :
    soilWaterStorage gravimetricWaterPercent thicknessCm bulkDensity waterDensity *
        (waterDensity * 10) =
      gravimetricWaterPercent * thicknessCm * bulkDensity := by
  unfold soilWaterStorage
  field_simp [waterDensityNonzero]

/-- Positive water content, thickness, bulk density, and water density give the
strictly positive physical water-depth branch. -/
theorem water_storage_positive
    (gravimetricWaterPercent thicknessCm bulkDensity waterDensity : ℚ)
    (waterContentPositive : 0 < gravimetricWaterPercent)
    (thicknessPositive : 0 < thicknessCm)
    (bulkDensityPositive : 0 < bulkDensity)
    (waterDensityPositive : 0 < waterDensity) :
    0 < soilWaterStorage gravimetricWaterPercent thicknessCm bulkDensity
      waterDensity := by
  unfold soilWaterStorage
  exact div_pos
    (mul_pos (mul_pos waterContentPositive thicknessPositive) bulkDensityPositive)
    (mul_pos waterDensityPositive (by norm_num))

/-- Printed Eq. (4): finite-sum forestry-minus-farmland signed difference over
one common layer set with matching depth intervals and mm units. -/
def signedSWSDifference {ι : Type} (layers : Finset ι)
    (forestry farmland : ι → ℚ) : ℚ :=
  (∑ i ∈ layers, forestry i) - ∑ i ∈ layers, farmland i

/-- Separately named positive-depletion convention: farmland minus forestry.
This is the negative of printed Eq. (4), not a silent sign replacement. -/
def positiveSWSDepletion {ι : Type} (layers : Finset ι)
    (forestry farmland : ι → ℚ) : ℚ :=
  (∑ i ∈ layers, farmland i) - ∑ i ∈ layers, forestry i

/-- Printed Eq. (4) equals the finite sum of layerwise `A - F` differences. -/
theorem signed_sws_difference_eq_sum_differences {ι : Type}
    (layers : Finset ι) (forestry farmland : ι → ℚ) :
    signedSWSDifference layers forestry farmland =
      ∑ i ∈ layers, (forestry i - farmland i) := by
  unfold signedSWSDifference
  rw [Finset.sum_sub_distrib]

/-- The separately named `F - A` depletion convention is exactly `- (A - F)`. -/
theorem positive_sws_depletion_eq_neg_signed {ι : Type}
    (layers : Finset ι) (forestry farmland : ι → ℚ) :
    positiveSWSDepletion layers forestry farmland =
      -signedSWSDifference layers forestry farmland := by
  unfold positiveSWSDepletion signedSWSDifference
  ring

/-- The `F - A` depletion convention equals the sum of layerwise differences. -/
theorem positive_sws_depletion_eq_sum_differences {ι : Type}
    (layers : Finset ι) (forestry farmland : ι → ℚ) :
    positiveSWSDepletion layers forestry farmland =
      ∑ i ∈ layers, (farmland i - forestry i) := by
  unfold positiveSWSDepletion
  rw [Finset.sum_sub_distrib]

/-- If forestry storage is no greater than farmland storage at every common
layer, printed Eq. (4) is nonpositive. -/
theorem signed_sws_difference_nonpos_of_pointwise_le {ι : Type}
    (layers : Finset ι) (forestry farmland : ι → ℚ)
    (pointwise : ∀ i ∈ layers, forestry i ≤ farmland i) :
    signedSWSDifference layers forestry farmland ≤ 0 := by
  rw [signed_sws_difference_eq_sum_differences]
  exact Finset.sum_nonpos fun i hi => sub_nonpos.mpr (pointwise i hi)

/-- Under the same pointwise ordering, the separately named `F - A` positive
depletion convention is nonnegative. -/
theorem positive_sws_depletion_nonneg_of_pointwise_le {ι : Type}
    (layers : Finset ι) (forestry farmland : ι → ℚ)
    (pointwise : ∀ i ∈ layers, forestry i ≤ farmland i) :
    0 ≤ positiveSWSDepletion layers forestry farmland := by
  rw [positive_sws_depletion_eq_sum_differences]
  exact Finset.sum_nonneg fun i hi => sub_nonneg.mpr (pointwise i hi)

/-- Pointwise `A_i ≤ F_i` gives the two sign consequences together while keeping
printed `A - F` and positive `F - A` depletion distinct. -/
theorem sws_pointwise_sign_consequences {ι : Type}
    (layers : Finset ι) (forestry farmland : ι → ℚ)
    (pointwise : ∀ i ∈ layers, forestry i ≤ farmland i) :
    signedSWSDifference layers forestry farmland ≤ 0 ∧
      0 ≤ positiveSWSDepletion layers forestry farmland := by
  exact ⟨signed_sws_difference_nonpos_of_pointwise_le layers forestry farmland pointwise,
    positive_sws_depletion_nonneg_of_pointwise_le layers forestry farmland pointwise⟩

/-- Whole-profile total carbon is displayed SOC plus SIC in kg m^-2. -/
def totalCarbon (soc sic : ℚ) : ℚ := soc + sic

/-- SIC/SOC ratio; every use requiring ordinary quotient arithmetic must supply
nonzero SOC. -/
def sicToSOCRatio (soc sic : ℚ) : ℚ := sic / soc

/-- Nonzero SOC makes the SIC/SOC quotient recover SIC after multiplication. -/
theorem sic_ratio_reconstructs_sic (soc sic : ℚ) (socNonzero : soc ≠ 0) :
    soc * sicToSOCRatio soc sic = sic := by
  unfold sicToSOCRatio
  field_simp [socNonzero]

/-- With nonzero SOC, the ratio can equivalently be computed from total carbon
as `totalCarbon / SOC - 1`. -/
theorem sic_ratio_from_total_carbon (soc sic : ℚ) (socNonzero : soc ≠ 0) :
    sicToSOCRatio soc sic = totalCarbon soc sic / soc - 1 := by
  unfold sicToSOCRatio totalCarbon
  field_simp [socNonzero]
  ring

/-- Positive SOC and SIC give a strictly positive physical ratio. -/
theorem sic_ratio_positive (soc sic : ℚ)
    (socPositive : 0 < soc) (sicPositive : 0 < sic) :
    0 < sicToSOCRatio soc sic := by
  unfold sicToSOCRatio
  exact div_pos sicPositive socPositive

/-- All four printed whole-profile total-carbon values equal displayed Table 2
SOC plus SIC exactly: FL, PO, PT, and AO respectively. -/
theorem displayed_total_carbon_checks :
    totalCarbon ((3354 : ℚ) / 100) (34284 / 100) = 37638 / 100 ∧
    totalCarbon ((3574 : ℚ) / 100) (36112 / 100) = 39686 / 100 ∧
    totalCarbon ((3987 : ℚ) / 100) (35086 / 100) = 39073 / 100 ∧
    totalCarbon ((3444 : ℚ) / 100) (33957 / 100) = 37401 / 100 := by
  norm_num [totalCarbon]

/-- Exact displayed-mean SIC/SOC quotients for FL, PO, PT, and AO. These are
not claims about unavailable unrounded profile-level ratios. -/
theorem displayed_sic_to_soc_ratio_checks :
    sicToSOCRatio ((3354 : ℚ) / 100) (34284 / 100) = 34284 / 3354 ∧
    sicToSOCRatio ((3574 : ℚ) / 100) (36112 / 100) = 36112 / 3574 ∧
    sicToSOCRatio ((3987 : ℚ) / 100) (35086 / 100) = 35086 / 3987 ∧
    sicToSOCRatio ((3444 : ℚ) / 100) (33957 / 100) = 33957 / 3444 := by
  norm_num [sicToSOCRatio]

/-- In particular, the displayed AO means do not yield the printed 10.05 ratio.
This preserves the source discrepancy rather than repairing it. -/
theorem displayed_AO_ratio_discrepancy :
    sicToSOCRatio ((3444 : ℚ) / 100) (33957 / 100) ≠ 1005 / 100 := by
  norm_num [sicToSOCRatio]

/-- DRS-PD6, SOC: printed 0-20 m mean minus the four displayed sublayer means.
The exact discrepancies for FL, PO, PT, and AO are -2.01, -1.32, -3.12, and
-3.22 kg m^-2. -/
theorem displayed_SOC_sublayer_discrepancies :
    (3354 : ℚ) / 100 - (356 / 100 + 737 / 100 + 910 / 100 + 1552 / 100) =
        -201 / 100 ∧
    (3574 : ℚ) / 100 - (398 / 100 + 824 / 100 + 904 / 100 + 1580 / 100) =
        -132 / 100 ∧
    (3987 : ℚ) / 100 - (348 / 100 + 1055 / 100 + 1109 / 100 + 1787 / 100) =
        -312 / 100 ∧
    (3444 : ℚ) / 100 - (325 / 100 + 824 / 100 + 1058 / 100 + 1559 / 100) =
        -322 / 100 := by
  norm_num

/-- DRS-PD6, SIC: printed 0-20 m mean minus the four displayed sublayer means.
The exact discrepancies for FL, PO, PT, and AO are 0.41, 15.24, -4.86, and
5.97 kg m^-2. -/
theorem displayed_SIC_sublayer_discrepancies :
    (34284 : ℚ) / 100 - (1395 / 100 + 7241 / 100 + 8756 / 100 + 16851 / 100) =
        41 / 100 ∧
    (36112 : ℚ) / 100 - (1512 / 100 + 6989 / 100 + 8574 / 100 + 17513 / 100) =
        1524 / 100 ∧
    (35086 : ℚ) / 100 - (1603 / 100 + 7882 / 100 + 8574 / 100 + 17513 / 100) =
        -486 / 100 ∧
    (33957 : ℚ) / 100 - (1395 / 100 + 7231 / 100 + 8235 / 100 + 16499 / 100) =
        597 / 100 := by
  norm_num

/-- DRS-PD6, SWS: printed 0-20 m mean minus the four displayed sublayer means.
The exact discrepancies for FL, PO, PT, and AO are 13.02, 36.81, 12.38, and
33.92 mm. -/
theorem displayed_SWS_sublayer_discrepancies :
    (30244 : ℚ) / 100 - (1105 / 100 + 6009 / 100 + 7261 / 100 + 14567 / 100) =
        1302 / 100 ∧
    (18551 : ℚ) / 100 - (792 / 100 + 2629 / 100 + 2869 / 100 + 8580 / 100) =
        3681 / 100 ∧
    (18628 : ℚ) / 100 - (1229 / 100 + 3530 / 100 + 3820 / 100 + 8811 / 100) =
        1238 / 100 ∧
    (18844 : ℚ) / 100 - (534 / 100 + 2812 / 100 + 3370 / 100 + 8736 / 100) =
        3392 / 100 := by
  norm_num

/-- Applying printed Eq. (4)'s `A - F` sign to the displayed whole-profile
water totals gives negative values for PO, PT, and AO. -/
theorem displayed_water_signed_differences :
    (18551 : ℚ) / 100 - 30244 / 100 = -11693 / 100 ∧
    (18628 : ℚ) / 100 - 30244 / 100 = -11616 / 100 ∧
    (18844 : ℚ) / 100 - 30244 / 100 = -11400 / 100 := by
  norm_num

/-- The separate positive `F - A` depletion convention gives 116.93, 116.16,
and 114.00 mm from the displayed Table 2 totals. -/
theorem displayed_water_positive_depletion :
    (30244 : ℚ) / 100 - 18551 / 100 = 11693 / 100 ∧
    (30244 : ℚ) / 100 - 18628 / 100 = 11616 / 100 ∧
    (30244 : ℚ) / 100 - 18844 / 100 = 11400 / 100 := by
  norm_num

/-- Prose decrease minus ten times the displayed `F - A` difference is exactly
0.02, 0.00, and -0.37 mm for PO, PT, and AO. Thus the prose values are not all
identical to tenfold Table 2 differences, and no reconciliation is inferred. -/
theorem displayed_water_scale_discrepancies :
    (116932 : ℚ) / 100 - 10 * (30244 / 100 - 18551 / 100) = 2 / 100 ∧
    (116160 : ℚ) / 100 - 10 * (30244 / 100 - 18628 / 100) = 0 ∧
    (113963 : ℚ) / 100 - 10 * (30244 / 100 - 18844 / 100) = -37 / 100 := by
  norm_num

#print axioms dryBulkDensity
#print axioms carbonInventory
#print axioms soilWaterStorage
#print axioms signedSWSDifference
#print axioms positiveSWSDepletion
#print axioms totalCarbon
#print axioms sicToSOCRatio

#print axioms dry_bulk_density_eq_dry_mass_div_volume
#print axioms dry_bulk_density_mass_balance
#print axioms dry_bulk_density_positive
#print axioms carbon_inventory_scaled_by_100
#print axioms carbon_inventory_zero_gravel
#print axioms carbon_inventory_nonneg
#print axioms water_storage_percent_cm_conversion
#print axioms water_storage_mass_balance
#print axioms water_storage_positive
#print axioms signed_sws_difference_eq_sum_differences
#print axioms positive_sws_depletion_eq_neg_signed
#print axioms positive_sws_depletion_eq_sum_differences
#print axioms signed_sws_difference_nonpos_of_pointwise_le
#print axioms positive_sws_depletion_nonneg_of_pointwise_le
#print axioms sws_pointwise_sign_consequences
#print axioms sic_ratio_reconstructs_sic
#print axioms sic_ratio_from_total_carbon
#print axioms sic_ratio_positive
#print axioms displayed_total_carbon_checks
#print axioms displayed_sic_to_soc_ratio_checks
#print axioms displayed_AO_ratio_discrepancy
#print axioms displayed_SOC_sublayer_discrepancies
#print axioms displayed_SIC_sublayer_discrepancies
#print axioms displayed_SWS_sublayer_discrepancies
#print axioms displayed_water_signed_differences
#print axioms displayed_water_positive_depletion
#print axioms displayed_water_scale_discrepancies

end GeoLean.Dynamics.DeepSoilRestorationInventory
