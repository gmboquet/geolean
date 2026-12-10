import Mathlib.Tactic

/-!
# Bounded single-layer equivalent-mineral-mass correction

Fowler, Basso, Millar, and Brinton, *A simple soil mass correction for a more
accurate determination of soil carbon stock changes*, Scientific Reports 13,
2242 (2023), DOI `10.1038/s41598-023-29289-2`; original PDF SHA-256
`1eba3232725dfc57342d28d0715010649b2a4d32358e54924acdc219901253c0`.
The source anchors are physical page 3, Eq. (1) and Table 1, physical page 4,
Eqs. (2a)–(3), and physical page 6, Table 3.

Only the reviewed homogeneous Scenario 1 route is formalized. `SOC` is always
a decimal mass fraction, and `kVB` is the dimensionless van Bemmelen factor;
it is not the depth-decay rate reused as `k` in the paper's Eq. (4). The value
`19 / 10` is the prescribed rounded factor, not an exact reciprocal of `53%`.
With depth in cm and volumetric bulk density in g cm^-3, native stock has units
g cm^-2. The explicit conversion to Mg ha^-1 is 100, using
`1 g cm^-2 = 100 Mg ha^-1`.

Eqs. (6)–(7) and Scenario 2 are deliberately absent. Their printed unit and
parenthesis discrepancies, profile conflicts, and unrecovered supplementary
code remain unresolved; no silent repair or whole-workflow claim is made.
All numerical checks below are exact rational identities or explicitly
half-open nearest-value rounding intervals. In particular, Table 3's printed
corrected stock-change percentages are checked from its displayed one-decimal
stocks, rather than by incorrectly rerounding the unrounded rational changes.
-/

namespace GeoLean.Dynamics.SoilMassCorrection

/-- The paper's prescribed, rounded van Bemmelen factor. -/
def vanBemmelenFactor : ℚ := 19 / 10

/-- Conversion from g cm^-2 to Mg ha^-1 for the stated input units. -/
def stockConversionMgHaPerGCm2 : ℚ := 100

/-- Mineral mass fraction `1 - kVB * SOC` from Eq. (1). -/
def mineralFraction (kVB soc : ℚ) : ℚ := 1 - kVB * soc

/-- Soil organic-matter mass represented by the empirical conversion premise. -/
def organicMatterMass (totalMass kVB soc : ℚ) : ℚ := totalMass * (kVB * soc)

/-- Mineral mass from Eq. (1), in the same mass or mass-per-area units as the
input total mass. -/
def mineralMass (totalMass kVB soc : ℚ) : ℚ :=
  totalMass * mineralFraction kVB soc

/-- Eq. (1) is exactly the total-minus-organic-matter complement. -/
theorem mineral_mass_eq_total_sub_organic (totalMass kVB soc : ℚ) :
    mineralMass totalMass kVB soc =
      totalMass - organicMatterMass totalMass kVB soc := by
  unfold mineralMass organicMatterMass mineralFraction
  ring

/-- Mineral and organic matter masses sum to total dry soil mass. -/
theorem mineral_mass_complement (totalMass kVB soc : ℚ) :
    mineralMass totalMass kVB soc + organicMatterMass totalMass kVB soc =
      totalMass := by
  rw [mineral_mass_eq_total_sub_organic]
  ring

/-- The physical fraction premise gives mineral fraction in the unit interval. -/
theorem mineral_fraction_bounds (kVB soc : ℚ)
    (organicFractionNonnegative : 0 ≤ kVB * soc)
    (organicFractionLeOne : kVB * soc ≤ 1) :
    0 ≤ mineralFraction kVB soc ∧ mineralFraction kVB soc ≤ 1 := by
  unfold mineralFraction
  constructor <;> linarith

/-- Nonnegative total mass and physical composition imply
`0 <= M_M <= M_T`. -/
theorem mineral_mass_bounds (totalMass kVB soc : ℚ)
    (totalMassNonnegative : 0 ≤ totalMass)
    (organicFractionNonnegative : 0 ≤ kVB * soc)
    (organicFractionLeOne : kVB * soc ≤ 1) :
    0 ≤ mineralMass totalMass kVB soc ∧ mineralMass totalMass kVB soc ≤ totalMass := by
  obtain ⟨mineralNonnegative, mineralLeOne⟩ :=
    mineral_fraction_bounds kVB soc organicFractionNonnegative organicFractionLeOne
  constructor
  · exact mul_nonneg totalMassNonnegative mineralNonnegative
  · calc
      mineralMass totalMass kVB soc ≤ totalMass * 1 :=
        mul_le_mul_of_nonneg_left mineralLeOne totalMassNonnegative
      _ = totalMass := mul_one totalMass

/-- Single-layer adjusted depth from Eqs. (2a)–(2c). Depth is in cm in the
numerical scenario; bulk densities and SOC values must use consistent units. -/
def adjustedDepth (kVB initialDepth initialBulkDensity initialSOC
    newBulkDensity newSOC : ℚ) : ℚ :=
  initialDepth * (initialBulkDensity / newBulkDensity) *
    (mineralFraction kVB initialSOC / mineralFraction kVB newSOC)

/-- The Eq. (2c) definition conserves mineral mass per area exactly, Eq. (2b).
The new bulk density and new mineral fraction denominators are explicit. -/
theorem adjusted_depth_mineral_mass_balance
    (kVB initialDepth initialBulkDensity initialSOC newBulkDensity newSOC : ℚ)
    (newBulkDensityNonzero : newBulkDensity ≠ 0)
    (newMineralFractionNonzero : mineralFraction kVB newSOC ≠ 0) :
    adjustedDepth kVB initialDepth initialBulkDensity initialSOC newBulkDensity newSOC *
        newBulkDensity * mineralFraction kVB newSOC =
      initialDepth * initialBulkDensity * mineralFraction kVB initialSOC := by
  unfold adjustedDepth
  field_simp [newBulkDensityNonzero, newMineralFractionNonzero] <;> ring

/-- Positive physical inputs give strictly positive adjusted depth. -/
theorem adjusted_depth_positive
    (kVB initialDepth initialBulkDensity initialSOC newBulkDensity newSOC : ℚ)
    (initialDepthPositive : 0 < initialDepth)
    (initialBulkDensityPositive : 0 < initialBulkDensity)
    (newBulkDensityPositive : 0 < newBulkDensity)
    (initialMineralFractionPositive : 0 < mineralFraction kVB initialSOC)
    (newMineralFractionPositive : 0 < mineralFraction kVB newSOC) :
    0 < adjustedDepth kVB initialDepth initialBulkDensity initialSOC
      newBulkDensity newSOC := by
  unfold adjustedDepth
  exact mul_pos
    (mul_pos initialDepthPositive
      (div_pos initialBulkDensityPositive newBulkDensityPositive))
    (div_pos initialMineralFractionPositive newMineralFractionPositive)

/-- Any depth satisfying the equivalent-mineral-mass balance Eq. (2b) is the
Eq. (2c) adjusted depth, with both printed denominators nonzero. -/
theorem adjusted_depth_of_mineral_mass_balance
    (kVB candidateDepth initialDepth initialBulkDensity initialSOC
      newBulkDensity newSOC : ℚ)
    (newBulkDensityNonzero : newBulkDensity ≠ 0)
    (newMineralFractionNonzero : mineralFraction kVB newSOC ≠ 0)
    (equivalentMineralMass :
      candidateDepth * newBulkDensity * mineralFraction kVB newSOC =
        initialDepth * initialBulkDensity * mineralFraction kVB initialSOC) :
    candidateDepth = adjustedDepth kVB initialDepth initialBulkDensity initialSOC
      newBulkDensity newSOC := by
  apply mul_right_cancel₀ (mul_ne_zero newBulkDensityNonzero newMineralFractionNonzero)
  calc
    candidateDepth * (newBulkDensity * mineralFraction kVB newSOC) =
        initialDepth * initialBulkDensity * mineralFraction kVB initialSOC := by
      simpa only [mul_assoc] using equivalentMineralMass
    _ = adjustedDepth kVB initialDepth initialBulkDensity initialSOC
        newBulkDensity newSOC * (newBulkDensity * mineralFraction kVB newSOC) := by
      symm
      simpa only [mul_assoc] using
        adjusted_depth_mineral_mass_balance kVB initialDepth initialBulkDensity
          initialSOC newBulkDensity newSOC newBulkDensityNonzero
          newMineralFractionNonzero

/-- Native Eq. (3) corrected stock, using new-state bulk density and SOC. With
cm and g cm^-3 inputs its unit is g cm^-2. -/
def correctedStockNative (kVB initialDepth initialBulkDensity initialSOC
    newBulkDensity newSOC : ℚ) : ℚ :=
  adjustedDepth kVB initialDepth initialBulkDensity initialSOC newBulkDensity newSOC *
    newBulkDensity * newSOC

/-- Corrected Eq. (3) stock after explicit conversion to Mg ha^-1. -/
def correctedStockMgHa (kVB initialDepth initialBulkDensity initialSOC
    newBulkDensity newSOC : ℚ) : ℚ :=
  stockConversionMgHaPerGCm2 *
    correctedStockNative kVB initialDepth initialBulkDensity initialSOC
      newBulkDensity newSOC

/-- Eq. (3) substitution and cancellation in native g cm^-2 units. -/
theorem corrected_stock_native_algebra
    (kVB initialDepth initialBulkDensity initialSOC newBulkDensity newSOC : ℚ)
    (newBulkDensityNonzero : newBulkDensity ≠ 0)
    (newMineralFractionNonzero : mineralFraction kVB newSOC ≠ 0) :
    correctedStockNative kVB initialDepth initialBulkDensity initialSOC
        newBulkDensity newSOC =
      initialDepth * initialBulkDensity * newSOC * mineralFraction kVB initialSOC /
        mineralFraction kVB newSOC := by
  unfold correctedStockNative adjustedDepth
  field_simp [newBulkDensityNonzero, newMineralFractionNonzero] <;> ring

/-- Unit-explicit Eq. (3) formula in Mg ha^-1. -/
theorem corrected_stock_mg_ha_algebra
    (kVB initialDepth initialBulkDensity initialSOC newBulkDensity newSOC : ℚ)
    (newBulkDensityNonzero : newBulkDensity ≠ 0)
    (newMineralFractionNonzero : mineralFraction kVB newSOC ≠ 0) :
    correctedStockMgHa kVB initialDepth initialBulkDensity initialSOC
        newBulkDensity newSOC =
      100 * initialDepth * initialBulkDensity * newSOC *
        mineralFraction kVB initialSOC / mineralFraction kVB newSOC := by
  unfold correctedStockMgHa stockConversionMgHaPerGCm2
  rw [corrected_stock_native_algebra kVB initialDepth initialBulkDensity initialSOC
    newBulkDensity newSOC newBulkDensityNonzero newMineralFractionNonzero]
  ring

/-- Fixed-depth stock with the same explicit cm and g cm^-3 to Mg ha^-1
conversion; SOC remains a decimal fraction. -/
def fixedStockMgHa (depth bulkDensity soc : ℚ) : ℚ :=
  stockConversionMgHaPerGCm2 * depth * bulkDensity * soc

/-- Percent change relative to a nonzero baseline stock. The baseline is
nonzero in every numerical check below. -/
def stockChangePercent (baselineStock newStock : ℚ) : ℚ :=
  100 * (newStock / baselineStock - 1)

/-- Membership of the half-open interval represented by nearest-hundredth
printing, away from a tie. -/
def InHundredthRoundingInterval (value printed : ℚ) : Prop :=
  printed - 1 / 200 ≤ value ∧ value < printed + 1 / 200

/-- Membership of the half-open interval represented by nearest-tenth
printing, away from a tie. -/
def InTenthRoundingInterval (value printed : ℚ) : Prop :=
  printed - 1 / 20 ≤ value ∧ value < printed + 1 / 20

/-- Exact Scenario 1 mineral fractions at t0, t1, and t2. -/
theorem scenario1_mineral_fraction_checks :
    mineralFraction vanBemmelenFactor (14 / 1000) = 4867 / 5000 ∧
      mineralFraction vanBemmelenFactor (15 / 1000) = 1943 / 2000 ∧
        mineralFraction vanBemmelenFactor (16 / 1000) = 606 / 625 := by
  norm_num [mineralFraction, vanBemmelenFactor]

/-- The t0 adjustment is the identity and its native converted stock is
exactly Table 3's 63.0 Mg ha^-1. -/
theorem scenario1_t0_checks :
    adjustedDepth vanBemmelenFactor 30 (3 / 2) (14 / 1000)
        (3 / 2) (14 / 1000) = 30 ∧
      correctedStockMgHa vanBemmelenFactor 30 (3 / 2) (14 / 1000)
        (3 / 2) (14 / 1000) = 63 := by
  norm_num [adjustedDepth, correctedStockMgHa, correctedStockNative,
    mineralFraction, vanBemmelenFactor, stockConversionMgHaPerGCm2]

/-- Exact unrounded t1 adjusted depth from Eq. (2c). -/
theorem scenario1_t1_adjusted_depth_exact :
    adjustedDepth vanBemmelenFactor 30 (3 / 2) (14 / 1000)
      (13 / 10) (15 / 1000) = 876060 / 25259 := by
  norm_num [adjustedDepth, mineralFraction, vanBemmelenFactor]

/-- Exact unrounded t2 adjusted depth from Eq. (2c). -/
theorem scenario1_t2_adjusted_depth_exact :
    adjustedDepth vanBemmelenFactor 30 (3 / 2) (14 / 1000)
      (11 / 10) (16 / 1000) = 365025 / 8888 := by
  norm_num [adjustedDepth, mineralFraction, vanBemmelenFactor]

/-- Exact unrounded t1 corrected stock from Eqs. (2c)–(3). -/
theorem scenario1_t1_corrected_stock_exact :
    correctedStockMgHa vanBemmelenFactor 30 (3 / 2) (14 / 1000)
      (13 / 10) (15 / 1000) = 131409 / 1943 := by
  norm_num [correctedStockMgHa, correctedStockNative, adjustedDepth,
    mineralFraction, vanBemmelenFactor, stockConversionMgHaPerGCm2]

/-- Exact unrounded t2 corrected stock from Eqs. (2c)–(3). -/
theorem scenario1_t2_corrected_stock_exact :
    correctedStockMgHa vanBemmelenFactor 30 (3 / 2) (14 / 1000)
      (11 / 10) (16 / 1000) = 14601 / 202 := by
  norm_num [correctedStockMgHa, correctedStockNative, adjustedDepth,
    mineralFraction, vanBemmelenFactor, stockConversionMgHaPerGCm2]

/-- The exact adjusted depths have Table 3's printed two-decimal values. -/
theorem scenario1_adjusted_depth_printed_rounding :
    InHundredthRoundingInterval
        (adjustedDepth vanBemmelenFactor 30 (3 / 2) (14 / 1000)
          (13 / 10) (15 / 1000)) (3468 / 100) ∧
      InHundredthRoundingInterval
        (adjustedDepth vanBemmelenFactor 30 (3 / 2) (14 / 1000)
          (11 / 10) (16 / 1000)) (4107 / 100) := by
  norm_num [InHundredthRoundingInterval, adjustedDepth, mineralFraction,
    vanBemmelenFactor]

/-- The exact corrected stocks have Table 3's printed one-decimal values. -/
theorem scenario1_corrected_stock_printed_rounding :
    InTenthRoundingInterval
        (correctedStockMgHa vanBemmelenFactor 30 (3 / 2) (14 / 1000)
          (13 / 10) (15 / 1000)) (676 / 10) ∧
      InTenthRoundingInterval
        (correctedStockMgHa vanBemmelenFactor 30 (3 / 2) (14 / 1000)
          (11 / 10) (16 / 1000)) (723 / 10) := by
  norm_num [InTenthRoundingInterval, correctedStockMgHa, correctedStockNative,
    adjustedDepth, mineralFraction, vanBemmelenFactor, stockConversionMgHaPerGCm2]

/-- Fixed-depth stocks at t0, t1, and t2 are exactly the displayed Table 3
values 63.0, 58.5, and 52.8 Mg ha^-1. -/
theorem scenario1_fixed_stock_checks :
    fixedStockMgHa 30 (3 / 2) (14 / 1000) = 63 ∧
      fixedStockMgHa 30 (13 / 10) (15 / 1000) = 117 / 2 ∧
        fixedStockMgHa 30 (11 / 10) (16 / 1000) = 264 / 5 := by
  norm_num [fixedStockMgHa, stockConversionMgHaPerGCm2]

/-- Exact fixed-depth stock changes from the rational input stocks. -/
theorem scenario1_fixed_stock_change_exact :
    stockChangePercent 63 (117 / 2) = -50 / 7 ∧
      stockChangePercent 63 (264 / 5) = -340 / 21 := by
  norm_num [stockChangePercent]

/-- The fixed-depth changes have Table 3's printed -7.1% and -16.2%. -/
theorem scenario1_fixed_stock_change_printed_rounding :
    InTenthRoundingInterval (stockChangePercent 63 (117 / 2)) (-71 / 10) ∧
      InTenthRoundingInterval (stockChangePercent 63 (264 / 5)) (-162 / 10) := by
  norm_num [InTenthRoundingInterval, stockChangePercent]

/-- Table 3's corrected changes are calculated here from its displayed stocks
67.6 and 72.3 Mg ha^-1. These are not assertions about rerounding the fully
unrounded corrected-stock changes. -/
theorem scenario1_printed_corrected_stock_change_exact :
    stockChangePercent 63 (676 / 10) = 460 / 63 ∧
      stockChangePercent 63 (723 / 10) = 310 / 21 := by
  norm_num [stockChangePercent]

/-- The displayed-stock calculations have Table 3's printed +7.3% and +14.8%. -/
theorem scenario1_printed_corrected_stock_change_rounding :
    InTenthRoundingInterval (stockChangePercent 63 (676 / 10)) (73 / 10) ∧
      InTenthRoundingInterval (stockChangePercent 63 (723 / 10)) (148 / 10) := by
  norm_num [InTenthRoundingInterval, stockChangePercent]

#print axioms mineral_mass_eq_total_sub_organic
#print axioms mineral_mass_complement
#print axioms mineral_fraction_bounds
#print axioms mineral_mass_bounds
#print axioms adjusted_depth_mineral_mass_balance
#print axioms adjusted_depth_positive
#print axioms adjusted_depth_of_mineral_mass_balance
#print axioms corrected_stock_native_algebra
#print axioms corrected_stock_mg_ha_algebra
#print axioms scenario1_mineral_fraction_checks
#print axioms scenario1_t0_checks
#print axioms scenario1_t1_adjusted_depth_exact
#print axioms scenario1_t2_adjusted_depth_exact
#print axioms scenario1_t1_corrected_stock_exact
#print axioms scenario1_t2_corrected_stock_exact
#print axioms scenario1_adjusted_depth_printed_rounding
#print axioms scenario1_corrected_stock_printed_rounding
#print axioms scenario1_fixed_stock_checks
#print axioms scenario1_fixed_stock_change_exact
#print axioms scenario1_fixed_stock_change_printed_rounding
#print axioms scenario1_printed_corrected_stock_change_exact
#print axioms scenario1_printed_corrected_stock_change_rounding

end GeoLean.Dynamics.SoilMassCorrection
