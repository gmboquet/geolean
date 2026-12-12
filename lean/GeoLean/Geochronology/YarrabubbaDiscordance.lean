import GeoLean.Geochronology.PercentageDiscordance

/-!
# Yarrabubba supplementary signed percentage discordance

Source: Erickson et al., *Precise radiometric age establishes Yarrabubba,
Western Australia, as Earth's oldest recognised meteorite impact structure*,
Nature Communications 11, 300 (2020), DOI `10.1038/s41467-019-13985-7`.
Normalized review SHA-256:
`fb825a920e1bfabfaa97930a26569496c6360ef0389c1d569b7469a236b51287`.
Original supplement SHA-256:
`6b59fe4aafab9aaa49fc50a2d4f4ad6eb60fd547d62ff620fe593df2f4343dfb`.

Supplement physical pages 2 and 3 print, in the Table 1 and Table 2 footnotes:
`Disc (%) = [(207Pb/206Pb age - 238U/206Pb age) / 207Pb/206Pb age] x 100`.
The same footnotes state that starred ratios and ages are corrected for common
Pb.  The date columns are `238U/206Pb* date (Ma) ±1σ` and
`207Pb*/206Pb* date (Ma) ±1σ`.

`RowBinding` explicitly requires same-row and same-unit coherence, Ma units,
common-Pb-corrected inputs, and a nonzero `T76`.  It binds only point estimates.
The separate `Disc. % 2σ lim.` column, input uncertainties, isotope-ratio
reduction, regression, weighted means, concordia calculations, and iSALE are
outside this module.

The concrete checks use the displayed integer-Ma point estimates from Table 1
row `14YB07-z1.1` and Table 2 row `14YB07-m3.2`.  They are exact arithmetic and
sign checks on those displayed inputs, not a numerical replay of the rounded
printed `Disc. (%)` entries or of the hidden-precision dates.
-/

namespace GeoLean.Geochronology.YarrabubbaDiscordance

open GeoLean.Geochronology

/-- The two source tables covered by the bounded formula. -/
inductive SupplementTable where
  | table1Zircon
  | table2Monazite
  deriving DecidableEq, Repr

/-- The unit printed for both input date columns. -/
inductive DateUnit where
  | Ma
  deriving DecidableEq, Repr

/-- A source row identified by its supplement table and grain-spot label. -/
structure RowKey where
  table : SupplementTable
  grainSpot : String
  deriving DecidableEq, Repr

/-- Explicit source premises for applying the scalar formula to one row.
The two copies of row and unit metadata make coherence an auditable assumption,
rather than silently identifying unrelated inputs. -/
structure RowBinding where
  row76 : RowKey
  row86 : RowKey
  unit76 : DateUnit
  unit86 : DateUnit
  commonPbCorrected76 : Bool
  commonPbCorrected86 : Bool
  t76 : ℝ
  t86 : ℝ
  coherent : DatesCoherent unit76 unit86 row76 row86
  unitsMa : unit76 = DateUnit.Ma ∧ unit86 = DateUnit.Ma
  commonPb : commonPbCorrected76 = true ∧ commonPbCorrected86 = true
  denominatorNonzero : t76 ≠ 0

/-- The signed percentage discordance bound to a coherent source row. -/
noncomputable def discordance (row : RowBinding) : ℝ :=
  signedPercentageDiscordance row.t76 row.t86

/-- The row value is definitionally the supplement's formula. -/
theorem discordance_eq_formula (row : RowBinding) :
    discordance row = (row.t76 - row.t86) / row.t76 * 100 := rfl

/-- Denominator-guarded equivalent form for a bound source row. -/
theorem discordance_eq_alternative (row : RowBinding) :
    discordance row = 100 * (1 - row.t86 / row.t76) :=
  signedPercentageDiscordance_eq_alternative row.t76 row.t86 row.denominatorNonzero

/-- Zero-discordance criterion for a bound source row. -/
theorem discordance_eq_zero_iff (row : RowBinding) :
    discordance row = 0 ↔ row.t86 = row.t76 :=
  signedPercentageDiscordance_eq_zero_iff row.t76 row.t86 row.denominatorNonzero

/-- Positive-discordance characterization for a positive source denominator. -/
theorem discordance_pos_iff (row : RowBinding) (hT76 : 0 < row.t76) :
    0 < discordance row ↔ row.t86 < row.t76 :=
  signedPercentageDiscordance_pos_iff row.t76 row.t86 hT76

/-- Negative-discordance characterization for a positive source denominator. -/
theorem discordance_neg_iff (row : RowBinding) (hT76 : 0 < row.t76) :
    discordance row < 0 ↔ row.t76 < row.t86 :=
  signedPercentageDiscordance_neg_iff row.t76 row.t86 hT76

/-- Supplement physical page 2, Table 1, sample 14YB07, grain spot
`14YB07-z1.1`: `T86 = 2230 Ma` and `T76 = 2539 Ma`. -/
noncomputable def zircon14YB07_z1_1 : RowBinding where
  row76 := ⟨SupplementTable.table1Zircon, "14YB07-z1.1"⟩
  row86 := ⟨SupplementTable.table1Zircon, "14YB07-z1.1"⟩
  unit76 := DateUnit.Ma
  unit86 := DateUnit.Ma
  commonPbCorrected76 := true
  commonPbCorrected86 := true
  t76 := 2539
  t86 := 2230
  coherent := ⟨rfl, rfl⟩
  unitsMa := ⟨rfl, rfl⟩
  commonPb := ⟨rfl, rfl⟩
  denominatorNonzero := by norm_num

/-- Supplement physical page 3, Table 2, sample 14YB07, grain spot
`14YB07-m3.2`: `T86 = 2481 Ma` and `T76 = 2271 Ma`. -/
noncomputable def monazite14YB07_m3_2 : RowBinding where
  row76 := ⟨SupplementTable.table2Monazite, "14YB07-m3.2"⟩
  row86 := ⟨SupplementTable.table2Monazite, "14YB07-m3.2"⟩
  unit76 := DateUnit.Ma
  unit86 := DateUnit.Ma
  commonPbCorrected76 := true
  commonPbCorrected86 := true
  t76 := 2271
  t86 := 2481
  coherent := ⟨rfl, rfl⟩
  unitsMa := ⟨rfl, rfl⟩
  commonPb := ⟨rfl, rfl⟩
  denominatorNonzero := by norm_num

/-- Exact value from the displayed Table 1 row inputs: `30900 / 2539` percent. -/
theorem zircon14YB07_z1_1_value :
    discordance zircon14YB07_z1_1 = (30900 / 2539 : ℝ) := by
  norm_num [discordance, signedPercentageDiscordance, zircon14YB07_z1_1]

/-- Non-vacuous positive witness from the displayed Table 1 row inputs. -/
theorem zircon14YB07_z1_1_positive :
    0 < discordance zircon14YB07_z1_1 := by
  apply (discordance_pos_iff zircon14YB07_z1_1
    (by norm_num [zircon14YB07_z1_1])).mpr
  norm_num [zircon14YB07_z1_1]

/-- Exact value from the displayed Table 2 row inputs: `-7000 / 757` percent. -/
theorem monazite14YB07_m3_2_value :
    discordance monazite14YB07_m3_2 = (-7000 / 757 : ℝ) := by
  norm_num [discordance, signedPercentageDiscordance, monazite14YB07_m3_2]

/-- Non-vacuous negative witness from the displayed Table 2 row inputs. -/
theorem monazite14YB07_m3_2_negative :
    discordance monazite14YB07_m3_2 < 0 := by
  apply (discordance_neg_iff monazite14YB07_m3_2
    (by norm_num [monazite14YB07_m3_2])).mpr
  norm_num [monazite14YB07_m3_2]

end GeoLean.Geochronology.YarrabubbaDiscordance
