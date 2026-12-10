import Mathlib.Tactic

/-!
# Geomagnetic-storm Table 1 signed residuals and printed rounding

Zhao, Le, and Lu, *Can We Estimate the Intensities of Great Geomagnetic
Storms (ΔSYM-H ≤ −200 nT) with the Burton Equation or the O’Brien and
McPherron Equation?*, The Astrophysical Journal 928:18 (2022), DOI
`10.3847/1538-4357/ac50a8`; original PDF SHA-256
`5d116b2fb311d8de142a00411e3a1e6ca19322355f184007b15800bda1b21275`.
The numerical source is Table 1 on physical page 5, whose rendered image has
SHA-256 `f87a8c1e8ecef608bfda90639f6d3e6f4ed4f24ea3a984752fcd7b10806b43eb`.

All printed observed, WCL-estimated, OM-estimated, Burton-estimated, OM
residual, and Burton residual values are transcribed below in nT. The strings
preserve the displayed decimal points, including `-456.` and `-221.`;
`decimalPlaces` records the displayed precision used for residual rounding.
Table 1 has no printed WCL residual column, so no such cell is invented here.

The arithmetic check uses the printed observed and estimated values as exact
rational inputs. For a residual printed to `p` decimal places, its exact signed
observed-minus-estimated difference must lie in the half-open interval
`[printed - 1/(2*10^p), printed + 1/(2*10^p))`. This is nearest-decimal
rounding with the upper choice at a tie; none of the checked differences is a
tie. The four failing one-decimal residual cells are retained and proved false,
not corrected. Other apparent 0.1 nT display differences are compatible with
integer-printed residual intervals and are proved explicitly.

No relative-error convention, RMS statistic, forward-model replay, calibration,
validation, or predictive claim is included.
-/

namespace GeoLean.Dynamics.GeomagneticStormTable

/-- A source-printed decimal, retaining its lexical form and display precision. -/
structure PrintedDecimal where
  printedText : String
  value : ℚ
  decimalPlaces : ℕ

/-- The Table 1 numerical fields used by the signed-residual checks. -/
structure StormRow where
  number : ℕ
  date : String
  observed : PrintedDecimal
  wclEstimate : PrintedDecimal
  omEstimate : PrintedDecimal
  omResidual : PrintedDecimal
  burtonEstimate : PrintedDecimal
  burtonResidual : PrintedDecimal

/-- Signed observed-minus-estimated residual from physical page 4. -/
def signedResidual (observed estimated : ℚ) : ℚ :=
  observed - estimated

/-- Half-width of the nearest-decimal interval at `decimalPlaces` places. -/
def roundingHalfWidth (decimalPlaces : ℕ) : ℚ :=
  1 / (2 * (10 : ℚ) ^ decimalPlaces)

/-- The explicit half-open rounding interval used for every printed residual. -/
def InDecimalRoundingInterval (value printed : ℚ) (decimalPlaces : ℕ) : Prop :=
  printed - roundingHalfWidth decimalPlaces ≤ value ∧
    value < printed + roundingHalfWidth decimalPlaces

/-- Whether an exact difference rounds to the given source-printed decimal. -/
def RoundsTo (value : ℚ) (printed : PrintedDecimal) : Prop :=
  InDecimalRoundingInterval value printed.value printed.decimalPlaces

/-- Signed residual plus its estimate reconstructs the observation. -/
theorem signedResidual_add_estimated (observed estimated : ℚ) :
    signedResidual observed estimated + estimated = observed := by
  simp [signedResidual]

def row01 : StormRow where
  number := 1
  date := "1998/05/04"
  observed := ⟨"-246.1", (-2461 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-250.8", (-2508 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-112.1", (-1121 : ℚ) / 10, 1⟩
  omResidual := ⟨"-134", -134, 0⟩
  burtonEstimate := ⟨"-227.2", (-2272 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"-18.9", (-189 : ℚ) / 10, 1⟩

def row02 : StormRow where
  number := 2
  date := "1998/09/25"
  observed := ⟨"-210.8", (-2108 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-210.7", (-2107 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-73.4", (-734 : ℚ) / 10, 1⟩
  omResidual := ⟨"-137.4", (-1374 : ℚ) / 10, 1⟩
  burtonEstimate := ⟨"-193", -193, 0⟩
  burtonResidual := ⟨"-17.8", (-178 : ℚ) / 10, 1⟩

def row03 : StormRow where
  number := 3
  date := "1999/09/22"
  observed := ⟨"-224.3", (-2243 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-225.7", (-2257 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-68.8", (-688 : ℚ) / 10, 1⟩
  omResidual := ⟨"-155.5", (-1555 : ℚ) / 10, 1⟩
  burtonEstimate := ⟨"-102.4", (-1024 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"-122", -122, 0⟩

def row04 : StormRow where
  number := 4
  date := "1999/10/22"
  observed := ⟨"-287.3", (-2873 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-286.7", (-2867 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-143.2", (-1432 : ℚ) / 10, 1⟩
  omResidual := ⟨"-144.2", (-1442 : ℚ) / 10, 1⟩
  burtonEstimate := ⟨"-298.6", (-2986 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"11.3", (113 : ℚ) / 10, 1⟩

def row05 : StormRow where
  number := 5
  date := "2000/04/06"
  observed := ⟨"-355.1", (-3551 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-358.2", (-3582 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-90.1", (-901 : ℚ) / 10, 1⟩
  omResidual := ⟨"-265", -265, 0⟩
  burtonEstimate := ⟨"-334.4", (-3344 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"-20.7", (-207 : ℚ) / 10, 1⟩

def row06 : StormRow where
  number := 6
  date := "2000/08/12"
  observed := ⟨"-211.8", (-2118 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-212.5", (-2125 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-149.1", (-1491 : ℚ) / 10, 1⟩
  omResidual := ⟨"-62.7", (-627 : ℚ) / 10, 1⟩
  burtonEstimate := ⟨"-330.1", (-3301 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"118.4", (1184 : ℚ) / 10, 1⟩

def row07 : StormRow where
  number := 7
  date := "2000/09/17"
  observed := ⟨"-255.9", (-2559 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-255.7", (-2557 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-80.5", (-805 : ℚ) / 10, 1⟩
  omResidual := ⟨"-175.4", (-1754 : ℚ) / 10, 1⟩
  burtonEstimate := ⟨"-117.2", (-1172 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"-138.7", (-1387 : ℚ) / 10, 1⟩

def row08 : StormRow where
  number := 8
  date := "2001/03/31"
  observed := ⟨"-489.5", (-4895 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-490.6", (-4906 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-112.1", (-1121 : ℚ) / 10, 1⟩
  omResidual := ⟨"-377.4", (-3774 : ℚ) / 10, 1⟩
  burtonEstimate := ⟨"-342.6", (-3426 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"-147", -147, 0⟩

def row09 : StormRow where
  number := 9
  date := "2001/04/11"
  observed := ⟨"-303.4", (-3034 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-301.7", (-3017 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-118.1", (-1181 : ℚ) / 10, 1⟩
  omResidual := ⟨"-185.2", (-1852 : ℚ) / 10, 1⟩
  burtonEstimate := ⟨"-247.5", (-2475 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"-56", -56, 0⟩

def row10 : StormRow where
  number := 10
  date := "2001/10/21"
  observed := ⟨"-263.1", (-2631 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-264.9", (-2649 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-68.8", (-688 : ℚ) / 10, 1⟩
  omResidual := ⟨"-194.3", (-1943 : ℚ) / 10, 1⟩
  burtonEstimate := ⟨"-103.6", (-1036 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"-159.5", (-1595 : ℚ) / 10, 1⟩

def row11 : StormRow where
  number := 11
  date := "2003/11/20"
  observed := ⟨"-505.4", (-5054 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-507.2", (-5072 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-229.5", (-2295 : ℚ) / 10, 1⟩
  omResidual := ⟨"-276", -276, 0⟩
  burtonEstimate := ⟨"-642.9", (-6429 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"137.5", (1375 : ℚ) / 10, 1⟩

def row12 : StormRow where
  number := 12
  date := "2004/11/08"
  observed := ⟨"-457.9", (-4579 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-456.", -456, 0⟩
  omEstimate := ⟨"-275.1", (-2751 : ℚ) / 10, 1⟩
  omResidual := ⟨"-182.8", (-1828 : ℚ) / 10, 1⟩
  burtonEstimate := ⟨"-767.7", (-7677 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"309.8", (3098 : ℚ) / 10, 1⟩

def row13 : StormRow where
  number := 13
  date := "2004/11/09"
  observed := ⟨"-207.7", (-2077 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-209.7", (-2097 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-35.6", (-356 : ℚ) / 10, 1⟩
  omResidual := ⟨"-172.1", (-1721 : ℚ) / 10, 1⟩
  burtonEstimate := ⟨"-83.3", (-833 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"-124.5", (-1245 : ℚ) / 10, 1⟩

def row14 : StormRow where
  number := 14
  date := "2005/05/15"
  observed := ⟨"-340.9", (-3409 : ℚ) / 10, 1⟩
  wclEstimate := ⟨"-341", -341, 0⟩
  omEstimate := ⟨"-128.7", (-1287 : ℚ) / 10, 1⟩
  omResidual := ⟨"-212.2", (-2122 : ℚ) / 10, 1⟩
  burtonEstimate := ⟨"-255.2", (-2552 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"-85.7", (-857 : ℚ) / 10, 1⟩

def row15 : StormRow where
  number := 15
  date := "2006/12/15"
  observed := ⟨"-221.", -221, 0⟩
  wclEstimate := ⟨"-219.8", (-2198 : ℚ) / 10, 1⟩
  omEstimate := ⟨"-40.9", (-409 : ℚ) / 10, 1⟩
  omResidual := ⟨"-180.1", (-1801 : ℚ) / 10, 1⟩
  burtonEstimate := ⟨"-87.7", (-877 : ℚ) / 10, 1⟩
  burtonResidual := ⟨"-133.3", (-1333 : ℚ) / 10, 1⟩

/-- All 15 source rows in printed order. -/
def table1 : List StormRow :=
  [row01, row02, row03, row04, row05, row06, row07, row08, row09, row10,
    row11, row12, row13, row14, row15]

theorem table1_length : table1.length = 15 := by
  rfl

/-- Row 1: both printed residual cells satisfy signed rounded arithmetic. -/
theorem row01_signed_residual_checks :
    signedResidual row01.observed.value row01.omEstimate.value = -134 ∧
      RoundsTo (signedResidual row01.observed.value row01.omEstimate.value)
        row01.omResidual ∧
      signedResidual row01.observed.value row01.burtonEstimate.value = (-189 : ℚ) / 10 ∧
      RoundsTo (signedResidual row01.observed.value row01.burtonEstimate.value)
        row01.burtonResidual := by
  norm_num [row01, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 2: both printed residual cells satisfy signed rounded arithmetic. -/
theorem row02_signed_residual_checks :
    signedResidual row02.observed.value row02.omEstimate.value = (-1374 : ℚ) / 10 ∧
      RoundsTo (signedResidual row02.observed.value row02.omEstimate.value)
        row02.omResidual ∧
      signedResidual row02.observed.value row02.burtonEstimate.value = (-178 : ℚ) / 10 ∧
      RoundsTo (signedResidual row02.observed.value row02.burtonEstimate.value)
        row02.burtonResidual := by
  norm_num [row02, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 3: the exact Burton difference is -121.9, inside the integer -122 interval. -/
theorem row03_signed_residual_checks :
    signedResidual row03.observed.value row03.omEstimate.value = (-1555 : ℚ) / 10 ∧
      RoundsTo (signedResidual row03.observed.value row03.omEstimate.value)
        row03.omResidual ∧
      signedResidual row03.observed.value row03.burtonEstimate.value = (-1219 : ℚ) / 10 ∧
      RoundsTo (signedResidual row03.observed.value row03.burtonEstimate.value)
        row03.burtonResidual := by
  norm_num [row03, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 4: OM is exactly -144.1, not in the one-decimal -144.2 interval. Burton passes. -/
theorem row04_signed_residual_checks :
    signedResidual row04.observed.value row04.omEstimate.value = (-1441 : ℚ) / 10 ∧
      ¬ RoundsTo (signedResidual row04.observed.value row04.omEstimate.value)
        row04.omResidual ∧
      signedResidual row04.observed.value row04.burtonEstimate.value = (113 : ℚ) / 10 ∧
      RoundsTo (signedResidual row04.observed.value row04.burtonEstimate.value)
        row04.burtonResidual := by
  norm_num [row04, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 5: both printed residual cells satisfy signed rounded arithmetic. -/
theorem row05_signed_residual_checks :
    signedResidual row05.observed.value row05.omEstimate.value = -265 ∧
      RoundsTo (signedResidual row05.observed.value row05.omEstimate.value)
        row05.omResidual ∧
      signedResidual row05.observed.value row05.burtonEstimate.value = (-207 : ℚ) / 10 ∧
      RoundsTo (signedResidual row05.observed.value row05.burtonEstimate.value)
        row05.burtonResidual := by
  norm_num [row05, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 6: OM passes. Burton is exactly 118.3, not in the one-decimal 118.4 interval. -/
theorem row06_signed_residual_checks :
    signedResidual row06.observed.value row06.omEstimate.value = (-627 : ℚ) / 10 ∧
      RoundsTo (signedResidual row06.observed.value row06.omEstimate.value)
        row06.omResidual ∧
      signedResidual row06.observed.value row06.burtonEstimate.value = (1183 : ℚ) / 10 ∧
      ¬ RoundsTo (signedResidual row06.observed.value row06.burtonEstimate.value)
        row06.burtonResidual := by
  norm_num [row06, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 7: both printed residual cells satisfy signed rounded arithmetic. -/
theorem row07_signed_residual_checks :
    signedResidual row07.observed.value row07.omEstimate.value = (-1754 : ℚ) / 10 ∧
      RoundsTo (signedResidual row07.observed.value row07.omEstimate.value)
        row07.omResidual ∧
      signedResidual row07.observed.value row07.burtonEstimate.value = (-1387 : ℚ) / 10 ∧
      RoundsTo (signedResidual row07.observed.value row07.burtonEstimate.value)
        row07.burtonResidual := by
  norm_num [row07, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 8: the exact Burton difference is -146.9, inside the integer -147 interval. -/
theorem row08_signed_residual_checks :
    signedResidual row08.observed.value row08.omEstimate.value = (-3774 : ℚ) / 10 ∧
      RoundsTo (signedResidual row08.observed.value row08.omEstimate.value)
        row08.omResidual ∧
      signedResidual row08.observed.value row08.burtonEstimate.value = (-1469 : ℚ) / 10 ∧
      RoundsTo (signedResidual row08.observed.value row08.burtonEstimate.value)
        row08.burtonResidual := by
  norm_num [row08, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 9: OM is exactly -185.3, not in the one-decimal -185.2 interval. The exact Burton difference is -55.9, inside the integer -56 interval. -/
theorem row09_signed_residual_checks :
    signedResidual row09.observed.value row09.omEstimate.value = (-1853 : ℚ) / 10 ∧
      ¬ RoundsTo (signedResidual row09.observed.value row09.omEstimate.value)
        row09.omResidual ∧
      signedResidual row09.observed.value row09.burtonEstimate.value = (-559 : ℚ) / 10 ∧
      RoundsTo (signedResidual row09.observed.value row09.burtonEstimate.value)
        row09.burtonResidual := by
  norm_num [row09, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 10: both printed residual cells satisfy signed rounded arithmetic. -/
theorem row10_signed_residual_checks :
    signedResidual row10.observed.value row10.omEstimate.value = (-1943 : ℚ) / 10 ∧
      RoundsTo (signedResidual row10.observed.value row10.omEstimate.value)
        row10.omResidual ∧
      signedResidual row10.observed.value row10.burtonEstimate.value = (-1595 : ℚ) / 10 ∧
      RoundsTo (signedResidual row10.observed.value row10.burtonEstimate.value)
        row10.burtonResidual := by
  norm_num [row10, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 11: the exact OM difference is -275.9, inside the integer -276 interval. -/
theorem row11_signed_residual_checks :
    signedResidual row11.observed.value row11.omEstimate.value = (-2759 : ℚ) / 10 ∧
      RoundsTo (signedResidual row11.observed.value row11.omEstimate.value)
        row11.omResidual ∧
      signedResidual row11.observed.value row11.burtonEstimate.value = (1375 : ℚ) / 10 ∧
      RoundsTo (signedResidual row11.observed.value row11.burtonEstimate.value)
        row11.burtonResidual := by
  norm_num [row11, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 12: both printed residual cells satisfy signed rounded arithmetic. -/
theorem row12_signed_residual_checks :
    signedResidual row12.observed.value row12.omEstimate.value = (-1828 : ℚ) / 10 ∧
      RoundsTo (signedResidual row12.observed.value row12.omEstimate.value)
        row12.omResidual ∧
      signedResidual row12.observed.value row12.burtonEstimate.value = (3098 : ℚ) / 10 ∧
      RoundsTo (signedResidual row12.observed.value row12.burtonEstimate.value)
        row12.burtonResidual := by
  norm_num [row12, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 13: OM passes. Burton is exactly -124.4, not in the one-decimal -124.5 interval. -/
theorem row13_signed_residual_checks :
    signedResidual row13.observed.value row13.omEstimate.value = (-1721 : ℚ) / 10 ∧
      RoundsTo (signedResidual row13.observed.value row13.omEstimate.value)
        row13.omResidual ∧
      signedResidual row13.observed.value row13.burtonEstimate.value = (-1244 : ℚ) / 10 ∧
      ¬ RoundsTo (signedResidual row13.observed.value row13.burtonEstimate.value)
        row13.burtonResidual := by
  norm_num [row13, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 14: both printed residual cells satisfy signed rounded arithmetic. -/
theorem row14_signed_residual_checks :
    signedResidual row14.observed.value row14.omEstimate.value = (-2122 : ℚ) / 10 ∧
      RoundsTo (signedResidual row14.observed.value row14.omEstimate.value)
        row14.omResidual ∧
      signedResidual row14.observed.value row14.burtonEstimate.value = (-857 : ℚ) / 10 ∧
      RoundsTo (signedResidual row14.observed.value row14.burtonEstimate.value)
        row14.burtonResidual := by
  norm_num [row14, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

/-- Row 15: both printed residual cells satisfy signed rounded arithmetic. -/
theorem row15_signed_residual_checks :
    signedResidual row15.observed.value row15.omEstimate.value = (-1801 : ℚ) / 10 ∧
      RoundsTo (signedResidual row15.observed.value row15.omEstimate.value)
        row15.omResidual ∧
      signedResidual row15.observed.value row15.burtonEstimate.value = (-1333 : ℚ) / 10 ∧
      RoundsTo (signedResidual row15.observed.value row15.burtonEstimate.value)
        row15.burtonResidual := by
  norm_num [row15, signedResidual, RoundsTo, InDecimalRoundingInterval,
    roundingHalfWidth]

#print axioms signedResidual_add_estimated
#print axioms table1_length
#print axioms row01_signed_residual_checks
#print axioms row02_signed_residual_checks
#print axioms row03_signed_residual_checks
#print axioms row04_signed_residual_checks
#print axioms row05_signed_residual_checks
#print axioms row06_signed_residual_checks
#print axioms row07_signed_residual_checks
#print axioms row08_signed_residual_checks
#print axioms row09_signed_residual_checks
#print axioms row10_signed_residual_checks
#print axioms row11_signed_residual_checks
#print axioms row12_signed_residual_checks
#print axioms row13_signed_residual_checks
#print axioms row14_signed_residual_checks
#print axioms row15_signed_residual_checks

end GeoLean.Dynamics.GeomagneticStormTable
