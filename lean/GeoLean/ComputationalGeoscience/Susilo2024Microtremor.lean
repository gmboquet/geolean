import GeoLean.ComputationalGeoscience.MicrotremorHVSR

/-!
# Susilo et al. (2024): bounded microtremor scalar checks

Source: Adi Susilo et al., “Vulnerability Index Assessment for Mapping Ground
Movements Using the Microtremor Method as Geological Hazard Mitigation,” Civil
Engineering Journal 10(5), 1616--1626 (2024), DOI
`10.28991/cej-2024-010-05-017`.  Published PDF SHA-256:
`81a0766f871c748b446b676d21a43728d381f34ff52db18f04db7e99cf03b538`.
Normalized review SHA-256:
`df32dd081a63546bbaa863e3487b85b90e29d20c5e75d8f9bad91bd237adcbca`.

Source anchors:

* physical page 4 / printed 1619: Equations (1)--(4), `T=1/f0`, and
  `nc=lw*nw*f0`;
* physical page 5 / printed 1620: printed Equation (5) `Kg=A_m²/f0` and the
  separate preceding `A0²` prose;
* physical page 6 / printed 1621: Tables 1--2 and classification prose;
* physical pages 8--9 / printed 1623--1624: cracked-building discussion.

Every Table 1 decimal is an exact rational.  The station theorems prove both
the unrounded reciprocal/square quotient and its three-decimal half-up interval.
They use `vulnerabilityA0` explicitly, not the printed `A_m` equation.  Table 2's
out-of-range SM 04 assignment, stray SM 10 soil-type value, and malformed class
III thickness are retained as source facts, not repaired.

No raw miniSEED replay, peak picking, map reproduction, complete-paper proof,
numerical validation, or certificate claim is made.
-/

namespace GeoLean.ComputationalGeoscience.Susilo2024Microtremor

open GeoLean.ComputationalGeoscience.MicrotremorHVSR

/-- A Table 1 row in printed column order `(f0, T0, A0, Kg)`. -/
def Station : Type := ℚ × ℚ × ℚ × ℚ

def f0 (s : Station) : ℚ := s.1

def T0 (s : Station) : ℚ := s.2.1

def A0 (s : Station) : ℚ := s.2.2.1

def Kg (s : Station) : ℚ := s.2.2.2

def sm01 : Station := (1943 / 1000, 515 / 1000, 4949 / 1000, 12606 / 1000)

def sm02 : Station := (2221 / 1000, 45 / 100, 6023 / 1000, 16333 / 1000)

def sm03 : Station := (2301 / 1000, 435 / 1000, 5923 / 1000, 15246 / 1000)

def sm04 : Station := (4086 / 1000, 245 / 1000, 5318 / 1000, 6921 / 1000)

def sm05 : Station := (1897 / 1000, 527 / 1000, 386 / 100, 7854 / 1000)

def sm06 : Station := (2763 / 1000, 362 / 1000, 4829 / 1000, 844 / 100)

def sm07 : Station := (1733 / 1000, 577 / 1000, 5116 / 1000, 15103 / 1000)

def sm08 : Station := (1884 / 1000, 531 / 1000, 4281 / 1000, 9728 / 1000)

def sm09 : Station := (3202 / 1000, 312 / 1000, 4792 / 1000, 7172 / 1000)

def sm10 : Station := (1696 / 1000, 59 / 100, 4919 / 1000, 14267 / 1000)

/-- SM 01: exact `T0` and `A0²/f0`, and both printed three-decimal checks. -/
theorem sm01_table1_exact_and_rounded :
    dominantPeriod (f0 sm01) = 1000 / 1943 ∧
      vulnerabilityA0 (A0 sm01) (f0 sm01) = 24492601 / 1943000 ∧
      RoundsToThreeDecimals (dominantPeriod (f0 sm01)) (T0 sm01) ∧
      RoundsToThreeDecimals (vulnerabilityA0 (A0 sm01) (f0 sm01)) (Kg sm01) := by
  norm_num [sm01, f0, T0, A0, Kg, dominantPeriod, vulnerabilityA0,
    RoundsToThreeDecimals]

theorem sm02_table1_exact_and_rounded :
    dominantPeriod (f0 sm02) = 1000 / 2221 ∧
      vulnerabilityA0 (A0 sm02) (f0 sm02) = 36276529 / 2221000 ∧
      RoundsToThreeDecimals (dominantPeriod (f0 sm02)) (T0 sm02) ∧
      RoundsToThreeDecimals (vulnerabilityA0 (A0 sm02) (f0 sm02)) (Kg sm02) := by
  norm_num [sm02, f0, T0, A0, Kg, dominantPeriod, vulnerabilityA0,
    RoundsToThreeDecimals]

theorem sm03_table1_exact_and_rounded :
    dominantPeriod (f0 sm03) = 1000 / 2301 ∧
      vulnerabilityA0 (A0 sm03) (f0 sm03) = 35081929 / 2301000 ∧
      RoundsToThreeDecimals (dominantPeriod (f0 sm03)) (T0 sm03) ∧
      RoundsToThreeDecimals (vulnerabilityA0 (A0 sm03) (f0 sm03)) (Kg sm03) := by
  norm_num [sm03, f0, T0, A0, Kg, dominantPeriod, vulnerabilityA0,
    RoundsToThreeDecimals]

theorem sm04_table1_exact_and_rounded :
    dominantPeriod (f0 sm04) = 1000 / 4086 ∧
      vulnerabilityA0 (A0 sm04) (f0 sm04) = 28281124 / 4086000 ∧
      RoundsToThreeDecimals (dominantPeriod (f0 sm04)) (T0 sm04) ∧
      RoundsToThreeDecimals (vulnerabilityA0 (A0 sm04) (f0 sm04)) (Kg sm04) := by
  norm_num [sm04, f0, T0, A0, Kg, dominantPeriod, vulnerabilityA0,
    RoundsToThreeDecimals]

theorem sm05_table1_exact_and_rounded :
    dominantPeriod (f0 sm05) = 1000 / 1897 ∧
      vulnerabilityA0 (A0 sm05) (f0 sm05) = 14899600 / 1897000 ∧
      RoundsToThreeDecimals (dominantPeriod (f0 sm05)) (T0 sm05) ∧
      RoundsToThreeDecimals (vulnerabilityA0 (A0 sm05) (f0 sm05)) (Kg sm05) := by
  norm_num [sm05, f0, T0, A0, Kg, dominantPeriod, vulnerabilityA0,
    RoundsToThreeDecimals]

theorem sm06_table1_exact_and_rounded :
    dominantPeriod (f0 sm06) = 1000 / 2763 ∧
      vulnerabilityA0 (A0 sm06) (f0 sm06) = 23319241 / 2763000 ∧
      RoundsToThreeDecimals (dominantPeriod (f0 sm06)) (T0 sm06) ∧
      RoundsToThreeDecimals (vulnerabilityA0 (A0 sm06) (f0 sm06)) (Kg sm06) := by
  norm_num [sm06, f0, T0, A0, Kg, dominantPeriod, vulnerabilityA0,
    RoundsToThreeDecimals]

theorem sm07_table1_exact_and_rounded :
    dominantPeriod (f0 sm07) = 1000 / 1733 ∧
      vulnerabilityA0 (A0 sm07) (f0 sm07) = 26173456 / 1733000 ∧
      RoundsToThreeDecimals (dominantPeriod (f0 sm07)) (T0 sm07) ∧
      RoundsToThreeDecimals (vulnerabilityA0 (A0 sm07) (f0 sm07)) (Kg sm07) := by
  norm_num [sm07, f0, T0, A0, Kg, dominantPeriod, vulnerabilityA0,
    RoundsToThreeDecimals]

theorem sm08_table1_exact_and_rounded :
    dominantPeriod (f0 sm08) = 1000 / 1884 ∧
      vulnerabilityA0 (A0 sm08) (f0 sm08) = 18326961 / 1884000 ∧
      RoundsToThreeDecimals (dominantPeriod (f0 sm08)) (T0 sm08) ∧
      RoundsToThreeDecimals (vulnerabilityA0 (A0 sm08) (f0 sm08)) (Kg sm08) := by
  norm_num [sm08, f0, T0, A0, Kg, dominantPeriod, vulnerabilityA0,
    RoundsToThreeDecimals]

theorem sm09_table1_exact_and_rounded :
    dominantPeriod (f0 sm09) = 1000 / 3202 ∧
      vulnerabilityA0 (A0 sm09) (f0 sm09) = 22963264 / 3202000 ∧
      RoundsToThreeDecimals (dominantPeriod (f0 sm09)) (T0 sm09) ∧
      RoundsToThreeDecimals (vulnerabilityA0 (A0 sm09) (f0 sm09)) (Kg sm09) := by
  norm_num [sm09, f0, T0, A0, Kg, dominantPeriod, vulnerabilityA0,
    RoundsToThreeDecimals]

theorem sm10_table1_exact_and_rounded :
    dominantPeriod (f0 sm10) = 1000 / 1696 ∧
      vulnerabilityA0 (A0 sm10) (f0 sm10) = 24196561 / 1696000 ∧
      RoundsToThreeDecimals (dominantPeriod (f0 sm10)) (T0 sm10) ∧
      RoundsToThreeDecimals (vulnerabilityA0 (A0 sm10) (f0 sm10)) (Kg sm10) := by
  norm_num [sm10, f0, T0, A0, Kg, dominantPeriod, vulnerabilityA0,
    RoundsToThreeDecimals]

/-- Printed class III frequency interval `2.5--4 Hz`. -/
def inPrintedClassIIIRange (frequency : ℚ) : Prop :=
  5 / 2 ≤ frequency ∧ frequency ≤ 4

/-- Table 2 explicitly places SM 04 in class III despite its printed `4.086 Hz`. -/
def table2ClassIIIStations : List String := ["SM 06", "SM 09", "SM 04"]

/-- The unexplained numeric entry printed in the SM 10 Soil Type cell. -/
def table2SM10SoilTypeStrayValue : ℚ := 12606 / 1000

/-- Verbatim malformed class III thickness cell. -/
def table2ClassIIIThicknessText : String := "10-3- m"

/-- Separate nearby prose thickness, not substituted into the table cell. -/
def classIIIProseThicknessText : String := ">5 m"

theorem sm04_table2_out_of_range :
    "SM 04" ∈ table2ClassIIIStations ∧ ¬ inPrintedClassIIIRange (f0 sm04) := by
  norm_num [table2ClassIIIStations, inPrintedClassIIIRange, sm04, f0]

/-- The stray SM 10 value equals SM 01's printed `Kg`, not SM 10's `Kg`. -/
theorem table2_sm10_stray_value_preserved :
    table2SM10SoilTypeStrayValue = Kg sm01 ∧
      table2SM10SoilTypeStrayValue ≠ Kg sm10 := by
  norm_num [table2SM10SoilTypeStrayValue, Kg, sm01, sm10]

theorem table2_malformed_thickness_preserved :
    table2ClassIIIThicknessText ≠ classIIIProseThicknessText := by
  simp [table2ClassIIIThicknessText, classIIIProseThicknessText]

/-- The crack-site prose value `11.5` is not Table 1's SM 03 value `15.246`. -/
theorem sm03_crack_site_index_mismatch : Kg sm03 ≠ 23 / 2 := by
  norm_num [Kg, sm03]

end GeoLean.ComputationalGeoscience.Susilo2024Microtremor
