import GeoLean.ComputationalGeoscience.OccupancyDurations

/-!
# Gehrung et al. (2017): bounded occupancy-duration arithmetic

Source: Joachim Gehrung, Marcus Hebel, Michael Arens and Uwe Stilla,
“An approach to extract moving objects from MLS data using a volumetric
background representation,” ISPRS Annals IV-1/W1, 107–114 (2017), DOI
`10.5194/isprs-annals-IV-1-W1-107-2017`.  Original PDF SHA-256:
`8aae665fb3af643de81355b279860fc24e8c9d13211bb6db98d2822b9cc96be4`.

Source anchors: PDF page 3 / printed page 109, Section 3.4, Equations (1)–(4)
and Table 1.  The ceiling in each equation encloses the full ratio times
`tDps`.  Equations (1) and (2) retain their distinct zero-to-occupied and
zero-to-free meanings of `t_init`; they are not simultaneous equations for one
transition.  Decimal inputs are exact rational constants, not floating point.

This module is only a bounded proof of the printed duration formulas and their
Table 1 arithmetic.  It does not prove or implement the paper's workflow.
The exact standard-ceiling audit distinguishes the unrounded products from
their ceilings: set A agrees with every printed duration, whereas the printed
noninteger entries for sets B–D are the exact products before ceiling, not the
outputs of the literally transcribed ceiling formulas.  Both computations are
proved below rather than silently treating the ceiling as optional.

Explicit open scope:

* printed page 108 says `l_free` is subtracted / probability mass is reduced
  by `l_free`, while Equations (2), (4) and Table 1 use negative `l_free`;
  that prose-sign ambiguity is preserved, not resolved here;
* the external OctoMap/Bayesian-update and global-volume dependencies
  (Hornung et al. 2013; Gehrung et al. 2016) are not expanded or re-proved;
* per-scan update aggregation and the background-convergence hypothesis are
  source assumptions, not theorems of this module;
* the full two-pass all-scan background-construction and three-way labeling
  algorithm, evaluation protocol, numerical replay and published-target
  reproduction remain open.  No registration, complete-paper proof, replay,
  certificate or qualified-training-sample claim is made.
-/

namespace GeoLean.ComputationalGeoscience.Gehrung2017OccupancyDurations

open GeoLean.ComputationalGeoscience.OccupancyDurations

/-- Exact printed Equation (1), zero knowledge to occupied. -/
theorem equation1_shape (p : Parameters) :
    zeroToOccupiedDuration p = (Int.ceil (p.lMax / p.lOcc * p.tDps) : ℚ) := rfl

/-- Exact printed Equation (2), zero knowledge to free. -/
theorem equation2_shape (p : Parameters) :
    zeroToFreeDuration p = (Int.ceil (p.lMin / p.lFree * p.tDps) : ℚ) := rfl

/-- Exact printed Equation (3), free to occupied. -/
theorem equation3_shape (p : Parameters) :
    backgroundDuration p =
      (Int.ceil ((p.lMax - p.lMin) / p.lOcc * p.tDps) : ℚ) := rfl

/-- Exact printed Equation (4), occupied to free. -/
theorem equation4_shape (p : Parameters) :
    mobileDuration p =
      (Int.ceil ((p.lMax - p.lMin) / -p.lFree * p.tDps) : ℚ) := rfl

/-- Table 1's scanner frequency, exactly 10 Hz. -/
def table1FrequencyHz : ℚ := 10

/-- Table 1's duration per scan, exactly `1/10 = 0.1` seconds. -/
def table1ScanDurationSeconds : ℚ := scanDuration table1FrequencyHz

theorem table1ScanDurationSeconds_eq_one_div_ten :
    table1ScanDurationSeconds = 1 / 10 := by
  norm_num [table1ScanDurationSeconds, table1FrequencyHz, scanDuration]

/-- Table 1 parameter set A: `-2, 2, -0.04, 0.04`. -/
def setA : Parameters :=
  { tDps := table1ScanDurationSeconds
    lMin := -2
    lMax := 2
    lFree := -4 / 100
    lOcc := 4 / 100 }

/-- Table 1 parameter set B: `-2, 2, -0.08, 0.04`. -/
def setB : Parameters :=
  { tDps := table1ScanDurationSeconds
    lMin := -2
    lMax := 2
    lFree := -8 / 100
    lOcc := 4 / 100 }

/-- Table 1 parameter set C: `-0.5, 2, -0.04, 0.04`. -/
def setC : Parameters :=
  { tDps := table1ScanDurationSeconds
    lMin := -5 / 10
    lMax := 2
    lFree := -4 / 100
    lOcc := 4 / 100 }

/-- Table 1 parameter set D: `-0.5, 2, -0.08, 0.04`. -/
def setD : Parameters :=
  { tDps := table1ScanDurationSeconds
    lMin := -5 / 10
    lMax := 2
    lFree := -8 / 100
    lOcc := 4 / 100 }

theorem positiveDomain_setA : PositiveDomain setA := by
  norm_num [PositiveDomain, setA, table1ScanDurationSeconds, table1FrequencyHz,
    scanDuration]

theorem positiveDomain_setB : PositiveDomain setB := by
  norm_num [PositiveDomain, setB, table1ScanDurationSeconds, table1FrequencyHz,
    scanDuration]

theorem positiveDomain_setC : PositiveDomain setC := by
  norm_num [PositiveDomain, setC, table1ScanDurationSeconds, table1FrequencyHz,
    scanDuration]

theorem positiveDomain_setD : PositiveDomain setD := by
  norm_num [PositiveDomain, setD, table1ScanDurationSeconds, table1FrequencyHz,
    scanDuration]

/-- Set A's exact products before ceiling: 5, 5, 10, 10 seconds. -/
theorem table1_A_unrounded_exact : unroundedDurations setA = ⟨5, 5, 10, 10⟩ := by
  ext <;>
    norm_num [unroundedDurations, continuousDuration, setA,
      table1ScanDurationSeconds, table1FrequencyHz, scanDuration]

/-- Set A agrees with all four printed durations after ceiling. -/
theorem table1_A_rounded_exact : durations setA = ⟨5, 5, 10, 10⟩ := by
  ext <;>
    norm_num [durations, zeroToFreeDuration, zeroToOccupiedDuration,
      backgroundDuration, mobileDuration, roundedDuration, continuousDuration,
      setA, table1ScanDurationSeconds, table1FrequencyHz, scanDuration,
      Int.ceil_eq_iff]

/-- Set B's printed decimals 2.5, 5, 10, 5 are the exact products before
ceiling. -/
theorem table1_B_unrounded_exact :
    unroundedDurations setB = ⟨25 / 10, 5, 10, 5⟩ := by
  ext <;>
    norm_num [unroundedDurations, continuousDuration, setB,
      table1ScanDurationSeconds, table1FrequencyHz, scanDuration]

/-- Literal ceiling gives set B durations 3, 5, 10, 5 seconds. -/
theorem table1_B_rounded_exact : durations setB = ⟨3, 5, 10, 5⟩ := by
  ext <;>
    norm_num [durations, zeroToFreeDuration, zeroToOccupiedDuration,
      backgroundDuration, mobileDuration, roundedDuration, continuousDuration,
      setB, table1ScanDurationSeconds, table1FrequencyHz, scanDuration,
      Int.ceil_eq_iff]

/-- Therefore the literal-ceiling result for set B is not the printed row. -/
theorem table1_B_printed_ne_rounded : durations setB ≠ ⟨25 / 10, 5, 10, 5⟩ := by
  rw [table1_B_rounded_exact]
  intro h
  have hZeroToFree := congrArg Durations.zeroToFree h
  norm_num at hZeroToFree

/-- Set C's printed decimals 1.25, 5, 6.25, 6.25 are the exact products before
ceiling. -/
theorem table1_C_unrounded_exact :
    unroundedDurations setC = ⟨125 / 100, 5, 625 / 100, 625 / 100⟩ := by
  ext <;>
    norm_num [unroundedDurations, continuousDuration, setC,
      table1ScanDurationSeconds, table1FrequencyHz, scanDuration]

/-- Literal ceiling gives set C durations 2, 5, 7, 7 seconds. -/
theorem table1_C_rounded_exact : durations setC = ⟨2, 5, 7, 7⟩ := by
  ext <;>
    norm_num [durations, zeroToFreeDuration, zeroToOccupiedDuration,
      backgroundDuration, mobileDuration, roundedDuration, continuousDuration,
      setC, table1ScanDurationSeconds, table1FrequencyHz, scanDuration,
      Int.ceil_eq_iff]

/-- Therefore the literal-ceiling result for set C is not the printed row. -/
theorem table1_C_printed_ne_rounded :
    durations setC ≠ ⟨125 / 100, 5, 625 / 100, 625 / 100⟩ := by
  rw [table1_C_rounded_exact]
  intro h
  have hZeroToFree := congrArg Durations.zeroToFree h
  norm_num at hZeroToFree

/-- Set D's printed decimals 0.625, 5, 6.25, 3.125 are the exact products before
ceiling. -/
theorem table1_D_unrounded_exact :
    unroundedDurations setD = ⟨625 / 1000, 5, 625 / 100, 3125 / 1000⟩ := by
  ext <;>
    norm_num [unroundedDurations, continuousDuration, setD,
      table1ScanDurationSeconds, table1FrequencyHz, scanDuration]

/-- Literal ceiling gives set D durations 1, 5, 7, 4 seconds. -/
theorem table1_D_rounded_exact : durations setD = ⟨1, 5, 7, 4⟩ := by
  ext <;>
    norm_num [durations, zeroToFreeDuration, zeroToOccupiedDuration,
      backgroundDuration, mobileDuration, roundedDuration, continuousDuration,
      setD, table1ScanDurationSeconds, table1FrequencyHz, scanDuration,
      Int.ceil_eq_iff]

/-- Therefore the literal-ceiling result for set D is not the printed row. -/
theorem table1_D_printed_ne_rounded :
    durations setD ≠ ⟨625 / 1000, 5, 625 / 100, 3125 / 1000⟩ := by
  rw [table1_D_rounded_exact]
  intro h
  have hZeroToFree := congrArg Durations.zeroToFree h
  norm_num at hZeroToFree

end GeoLean.ComputationalGeoscience.Gehrung2017OccupancyDurations
