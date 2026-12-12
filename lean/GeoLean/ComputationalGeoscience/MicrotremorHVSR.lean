import Mathlib

/-!
# Bounded microtremor HVSR and vulnerability arithmetic

This module contains reusable definitions for the source-literal microtremor
workflow reviewed for OA-GEO-W4399539013.  It deliberately distinguishes the
printed Equation (1) from the adjacent prose interpretation, and the printed
Equation (5) `A_m` from the prose/table `A0` interpretation.  Neither source
reading is silently substituted for the other.

Exact rational scalar arithmetic is used for periods, SESAME predicates,
vulnerability indices, and three-decimal table checks.  `RoundsToThreeDecimals`
is the half-up interval `[printed - 0.0005, printed + 0.0005)`.  The HVSR square
root alone is real-valued.

This is a bounded mathematical formalization, not a raw-data replay, a proof of
the complete paper, a numerical validation, or a certificate.
-/

namespace GeoLean.ComputationalGeoscience.MicrotremorHVSR

/-- Printed Equation (1): the denominator is unsquared `V_UD`, and there is no
prose factor of two. -/
noncomputable def printedHVSR (hEW hNS vUD : ℝ) : ℝ :=
  Real.sqrt ((hEW ^ 2 + hNS ^ 2) / vUD)

/-- Separate adjacent-prose interpretation, with horizontal averaging by two
and a squared vertical spectrum.  This is not the printed equation. -/
noncomputable def proseHVSR (hEW hNS vUD : ℝ) : ℝ :=
  Real.sqrt ((hEW ^ 2 + hNS ^ 2) / (2 * vUD ^ 2))

/-- Unnumbered printed relation `T0 = 1/f0`. -/
def dominantPeriod (f0 : ℚ) : ℚ := 1 / f0

/-- Unnumbered SESAME quantity `nc = lw * nw * f0`. -/
def windowCycles (lw : ℚ) (nw : ℕ) (f0 : ℚ) : ℚ :=
  lw * (nw : ℚ) * f0

/-- Printed Equation (2), written with the strict inequality oriented as a
less-than predicate. -/
def frequencyCriterion (f0 lw : ℚ) : Prop := 10 / lw < f0

/-- Printed Equation (3): `nc(f0) > 200`. -/
def countCriterion (lw : ℚ) (nw : ℕ) (f0 : ℚ) : Prop :=
  200 < windowCycles lw nw f0

/-- The open frequency interval `0.5*f0 < f < 2*f0` in Equation (4). -/
def inPeakBand (f0 f : ℚ) : Prop := f0 / 2 < f ∧ f < 2 * f0

/-- Equation (4)'s strict `sigma_A < 2` branch for `f0 > 0.5`. -/
def highFrequencySigmaCriterion (f0 f sigma : ℚ) : Prop :=
  1 / 2 < f0 ∧ inPeakBand f0 f ∧ sigma < 2

/-- Equation (4)'s strict `sigma_A < 3` branch for `f0 < 0.5`. -/
def lowFrequencySigmaCriterion (f0 f sigma : ℚ) : Prop :=
  f0 < 1 / 2 ∧ inPeakBand f0 f ∧ sigma < 3

/-- Equation (4), preserving the missing `f0 = 0.5` branch. -/
def sigmaCriterion (f0 f sigma : ℚ) : Prop :=
  highFrequencySigmaCriterion f0 f sigma ∨ lowFrequencySigmaCriterion f0 f sigma

/-- Conjunction of Equations (2)--(4), with the standard-deviation bound
required throughout the printed open peak band. -/
def sesameReliable (lw : ℚ) (nw : ℕ) (f0 : ℚ) (sigma : ℚ → ℚ) : Prop :=
  frequencyCriterion f0 lw ∧ countCriterion lw nw f0 ∧
    ∀ f, inPeakBand f0 f → sigmaCriterion f0 f (sigma f)

/-- Printed Equation (5), retaining its separately printed numerator `A_m`. -/
def vulnerabilityPrinted (am f0 : ℚ) : ℚ := am ^ 2 / f0

/-- Separate prose/table interpretation `Kg = A0²/f0`; this does not identify
`A0` with the printed `A_m`. -/
def vulnerabilityA0 (a0 f0 : ℚ) : ℚ := a0 ^ 2 / f0

/-- Exact rational half-up rounding to three decimal places, expressed without
integer rounding or floating point. -/
def RoundsToThreeDecimals (value printed : ℚ) : Prop :=
  printed - 1 / 2000 ≤ value ∧ value < printed + 1 / 2000

theorem printedHVSR_nonneg (hEW hNS vUD : ℝ) : 0 ≤ printedHVSR hEW hNS vUD :=
  Real.sqrt_nonneg _

/-- Squaring the printed HVSR recovers exactly the printed unsquared-vertical
quotient when that quotient is nonnegative. -/
theorem printedHVSR_square {hEW hNS vUD : ℝ} (hv : 0 ≤ vUD) :
    printedHVSR hEW hNS vUD ^ 2 = (hEW ^ 2 + hNS ^ 2) / vUD := by
  unfold printedHVSR
  rw [Real.sq_sqrt]
  exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hv

/-- A concrete nonvacuity witness showing that the printed equation and the
prose interpretation are different functions. -/
theorem printedHVSR_ne_proseHVSR_witness :
    printedHVSR 1 0 1 ≠ proseHVSR 1 0 1 := by
  have hlt : proseHVSR 1 0 1 < 1 := by
    rw [show proseHVSR 1 0 1 = Real.sqrt (1 / 2) by norm_num [proseHVSR]]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hprinted : printedHVSR 1 0 1 = 1 := by
    norm_num [printedHVSR]
  rw [hprinted]
  exact (ne_of_lt hlt).symm

theorem dominantPeriod_pos {f0 : ℚ} (hf : 0 < f0) : 0 < dominantPeriod f0 := by
  exact one_div_pos.mpr hf

theorem dominantPeriod_mul_frequency {f0 : ℚ} (hf : f0 ≠ 0) :
    dominantPeriod f0 * f0 = 1 := by
  simp [dominantPeriod, hf]

theorem frequency_mul_dominantPeriod {f0 : ℚ} (hf : f0 ≠ 0) :
    f0 * dominantPeriod f0 = 1 := by
  simp [dominantPeriod, hf]

theorem dominantPeriod_involutive (f0 : ℚ) :
    dominantPeriod (dominantPeriod f0) = f0 := by
  simp [dominantPeriod]

theorem windowCycles_eq (lw : ℚ) (nw : ℕ) (f0 : ℚ) :
    windowCycles lw nw f0 = lw * (nw : ℚ) * f0 := rfl

theorem frequencyCriterion_strict_at_boundary (lw : ℚ) :
    ¬ frequencyCriterion (10 / lw) lw := by
  simp [frequencyCriterion]

theorem countCriterion_strict_at_boundary (lw : ℚ) (nw : ℕ) (f0 : ℚ)
    (h : windowCycles lw nw f0 = 200) : ¬ countCriterion lw nw f0 := by
  simp [countCriterion, h]

theorem equation4_branches_disjoint (f0 f sigma : ℚ) :
    ¬ (highFrequencySigmaCriterion f0 f sigma ∧
      lowFrequencySigmaCriterion f0 f sigma) := by
  intro h
  have hhigh := h.1.1
  have hlow := h.2.1
  linarith

/-- No Equation (4) branch applies at exactly `f0 = 0.5`. -/
theorem equation4_gap_at_half (f sigma : ℚ) :
    ¬ sigmaCriterion (1 / 2) f sigma := by
  intro h
  rcases h with h | h
  · have hhalf := h.1
    norm_num at hhalf
  · have hhalf := h.1
    norm_num at hhalf

theorem equation4_band_endpoints_excluded (f0 : ℚ) :
    ¬ inPeakBand f0 (f0 / 2) ∧ ¬ inPeakBand f0 (2 * f0) := by
  simp [inPeakBand]

theorem equation4_high_sigma_strict (f0 f : ℚ) :
    ¬ highFrequencySigmaCriterion f0 f 2 := by
  intro h
  have hs := h.2.2
  linarith

theorem equation4_low_sigma_strict (f0 f : ℚ) :
    ¬ lowFrequencySigmaCriterion f0 f 3 := by
  intro h
  have hs := h.2.2
  linarith

/-- Positive witness for the full SESAME conjunction: `lw=20`, `nw=11`,
`f0=1`, and unit standard deviation satisfy all three printed criteria. -/
theorem sesameReliable_nonvacuous : sesameReliable 20 11 1 (fun _ => 1) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [frequencyCriterion]
  · norm_num [countCriterion, windowCycles]
  · intro f hf
    left
    exact ⟨by norm_num, hf, by norm_num⟩

theorem vulnerabilityPrinted_nonneg {am f0 : ℚ} (hf : 0 < f0) :
    0 ≤ vulnerabilityPrinted am f0 :=
  div_nonneg (sq_nonneg _) hf.le

theorem vulnerabilityA0_nonneg {a0 f0 : ℚ} (hf : 0 < f0) :
    0 ≤ vulnerabilityA0 a0 f0 :=
  div_nonneg (sq_nonneg _) hf.le

/-- The two vulnerability interpretations agree only after an explicit input
identification; no such identification is built into either definition. -/
theorem vulnerabilityPrinted_eq_vulnerabilityA0 (am a0 f0 : ℚ) (h : am = a0) :
    vulnerabilityPrinted am f0 = vulnerabilityA0 a0 f0 := by
  rw [h]
  rfl

theorem vulnerability_interpretations_differ_witness :
    ∃ am a0 f0 : ℚ, am ≠ a0 ∧
      vulnerabilityPrinted am f0 ≠ vulnerabilityA0 a0 f0 := by
  refine ⟨2, 3, 1, by norm_num, ?_⟩
  norm_num [vulnerabilityPrinted, vulnerabilityA0]

theorem roundsToThreeDecimals_self (printed : ℚ) :
    RoundsToThreeDecimals printed printed := by
  constructor <;> norm_num [RoundsToThreeDecimals]

end GeoLean.ComputationalGeoscience.MicrotremorHVSR
