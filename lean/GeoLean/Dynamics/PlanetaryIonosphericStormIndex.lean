import GeoLean.Statistics.LogRatioResidual
import GeoLean.Statistics.ThresholdRuns
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Bounded algebra for a planetary ionospheric storm index

Gulyaeva and Stanislawska, *Derivation of a planetary ionospheric storm index*,
Annales Geophysicae 26, 2645–2648 (2008), DOI
`10.5194/angeo-26-2645-2008`; original PDF SHA-256
`2dd6b389d5b0bea3afc7b5fd8eb901d7b04a93f1b86ea1e95997acd09bc08964`.

This module covers only PIS-PD1, PIS-PD3, PIS-PD4, the conditional
threshold/power part of PIS-PD5, and PIS-PD6.  It does not supply the external
solar-zenith normalization, numerical DTEC-to-W thresholds, maps, events,
bin weights, fitting protocol, or uncertainty model.  The two `dtec` inputs
are normalized TEC and its time-corresponding preceding-27-day median in a
common unit basis.  Extrema are supplied signed integer categories; missing
extrema are not assigned a value.  Event windows are conditional on a supplied
ordered series with consecutive samples and separately established timestamp,
interpolation, missing-data, and endpoint conventions.
-/

namespace GeoLean.Dynamics.PlanetaryIonosphericStormIndex

open scoped BigOperators
open GeoLean.Statistics

/-! ## PIS-PD1: positive decimal-log perturbation -/

/-- Eq. (1), with `logb 10` denoting the source's decimal logarithm. -/
noncomputable def dtec (tec tecmed : ℝ) : ℝ := Real.logb 10 (tec / tecmed)

/-- On the positive branch, Eq. (1) is a difference of decimal logarithms. -/
theorem dtec_eq_log_sub {tec tecmed : ℝ} (htec : 0 < tec) (htecmed : 0 < tecmed) :
    dtec tec tecmed = Real.logb 10 tec - Real.logb 10 tecmed := by
  unfold dtec Real.logb
  rw [Real.log_div htec.ne' htecmed.ne']
  ring

/-- Positive perturbation is equivalent to TEC exceeding its quiet median. -/
theorem dtec_pos_iff {tec tecmed : ℝ} (htec : 0 < tec) (htecmed : 0 < tecmed) :
    0 < dtec tec tecmed ↔ tecmed < tec := by
  rw [dtec, Real.logb_pos_iff (by norm_num : (1 : ℝ) < 10) (div_pos htec htecmed)]
  simpa using (lt_div_iff₀ htecmed : (1 : ℝ) < tec / tecmed ↔ 1 * tecmed < tec)

/-- Negative perturbation is equivalent to TEC lying below its quiet median. -/
theorem dtec_neg_iff {tec tecmed : ℝ} (htec : 0 < tec) (htecmed : 0 < tecmed) :
    dtec tec tecmed < 0 ↔ tec < tecmed := by
  rw [dtec, Real.logb_neg_iff (by norm_num : (1 : ℝ) < 10) (div_pos htec htecmed)]
  simpa using (div_lt_iff₀ htecmed : tec / tecmed < 1 ↔ tec < 1 * tecmed)

/-- Zero perturbation occurs exactly at equality with the quiet median. -/
theorem dtec_eq_zero_iff {tec tecmed : ℝ} (htec : 0 < tec) (htecmed : 0 < tecmed) :
    dtec tec tecmed = 0 ↔ tec = tecmed := by
  constructor
  · intro hzero
    have hratio : tec / tecmed = 1 :=
      Real.eq_one_of_pos_of_logb_eq_zero (by norm_num : (1 : ℝ) < 10)
        (div_pos htec htecmed) hzero
    exact (div_eq_one_iff_eq htecmed.ne').1 hratio
  · intro heq
    subst tec
    simp [dtec, htecmed.ne']

/-- Decimal-log inversion recovers TEC on the positive branch. -/
theorem tec_eq_tecmed_mul_ten_rpow_dtec {tec tecmed : ℝ}
    (htec : 0 < tec) (htecmed : 0 < tecmed) :
    tec = tecmed * (10 : ℝ) ^ dtec tec tecmed := by
  unfold dtec
  rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≠ 1)
    (div_pos htec htecmed)]
  field_simp

/-- Multiplying both positive inputs by one positive unit scale leaves Eq. (1)
unchanged.  The proof reuses the shared positive log-ratio residual law. -/
theorem dtec_common_unit {tec tecmed units : ℝ}
    (htec : 0 < tec) (htecmed : 0 < tecmed) (hunits : 0 < units) :
    dtec (units * tec) (units * tecmed) = dtec tec tecmed := by
  unfold dtec Real.logb
  rw [Real.log_div (mul_pos hunits htec).ne' (mul_pos hunits htecmed).ne',
    Real.log_div htec.ne' htecmed.ne',
    LogRatioResidual.log_residual_mul htecmed htec hunits]

/-! ## PIS-PD3: signed-integer latitudinal-span branches -/

/-- The first condition is inclusive: a positive extreme of at least three,
a negative extreme of at most minus three, or both. -/
def stormExtreme (wmax wmin : ℤ) : Prop := 3 ≤ wmax ∨ wmin ≤ -3

/-- The printed quiet/moderate branch conditions. -/
def quietModerate (wmax wmin : ℤ) : Prop := wmax ≤ 2 ∧ -2 ≤ wmin

/-- Both unnumbered latitudinal-span branches.  Integer arithmetic makes the
second branch the complement of the first; no missing-extrema default is used. -/
noncomputable def latitudinalSpan (wmax wmin : ℤ) : ℤ := by
  classical
  exact if stormExtreme wmax wmin then wmax - wmin else max wmax |wmin|

/-- Signed integer categories make the two printed branch conditions exhaustive. -/
theorem stormExtreme_or_quietModerate (wmax wmin : ℤ) :
    stormExtreme wmax wmin ∨ quietModerate wmax wmin := by
  unfold stormExtreme quietModerate
  omega

/-- The storm branch is exactly the printed difference of extrema. -/
theorem latitudinalSpan_of_stormExtreme {wmax wmin : ℤ}
    (hstorm : stormExtreme wmax wmin) :
    latitudinalSpan wmax wmin = wmax - wmin := by
  simp [latitudinalSpan, hstorm]

/-- The quiet/moderate branch is exactly the printed maximum with an absolute
negative extreme. -/
theorem latitudinalSpan_of_quietModerate {wmax wmin : ℤ}
    (hquiet : quietModerate wmax wmin) :
    latitudinalSpan wmax wmin = max wmax |wmin| := by
  have hstorm : ¬stormExtreme wmax wmin := by
    unfold stormExtreme quietModerate at *
    omega
  simp [latitudinalSpan, hstorm]

/-- Supplied nonnegative positive-extrema and nonpositive negative-extrema give
a nonnegative span on either branch. -/
theorem latitudinalSpan_nonneg {wmax wmin : ℤ}
    (hmax : 0 ≤ wmax) (hmin : wmin ≤ 0) : 0 ≤ latitudinalSpan wmax wmin := by
  by_cases hstorm : stormExtreme wmax wmin
  · rw [latitudinalSpan_of_stormExtreme hstorm]
    omega
  · have hquiet : quietModerate wmax wmin := by
      unfold stormExtreme quietModerate at *
      omega
    rw [latitudinalSpan_of_quietModerate hquiet]
    exact hmax.trans (le_max_left _ _)

/-- The magnitude-three positive boundary belongs to the storm branch. -/
theorem latitudinalSpan_positive_three (wmin : ℤ) :
    latitudinalSpan 3 wmin = 3 - wmin := by
  apply latitudinalSpan_of_stormExtreme
  exact Or.inl le_rfl

/-- The magnitude-three negative boundary belongs to the storm branch. -/
theorem latitudinalSpan_negative_three (wmax : ℤ) :
    latitudinalSpan wmax (-3) = wmax - (-3) := by
  apply latitudinalSpan_of_stormExtreme
  exact Or.inr le_rfl

/-! ## PIS-PD4: exact finite-sum form of Eq. (2) -/

/-- Eq. (2), preserving `(1 + k n⁻¹ m⁻¹) n⁻¹ ∑ δWj` exactly.  The natural
number `k` is the nonnegative extreme count, and `Fin n` binds exactly `n`
latitudinal spans. -/
noncomputable def planetaryIndex (n m k : ℕ) (deltaW : Fin n → ℝ) : ℝ :=
  (1 + (k : ℝ) * (n : ℝ)⁻¹ * (m : ℝ)⁻¹) * (n : ℝ)⁻¹ * ∑ j, deltaW j

/-- With zero extreme count, Eq. (2) is the arithmetic mean of the spans. -/
theorem planetaryIndex_k_zero (n m : ℕ) (deltaW : Fin n → ℝ) :
    planetaryIndex n m 0 deltaW = (n : ℝ)⁻¹ * ∑ j, deltaW j := by
  simp [planetaryIndex]

/-- Zero spans give zero planetary index. -/
theorem planetaryIndex_zero (n m k : ℕ) :
    planetaryIndex n m k (fun _ => 0) = 0 := by
  simp [planetaryIndex]

/-- The finite-sum constant-span reduction uses both source count inverses in
the amplification factor and the separate outer latitude average. -/
theorem planetaryIndex_constant {n m k : ℕ} {deltaW : Fin n → ℝ} {c : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hconstant : ∀ j, deltaW j = c) :
    planetaryIndex n m k deltaW = (1 + (k : ℝ) / ((n : ℝ) * (m : ℝ))) * c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  simp only [planetaryIndex, hconstant, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- At the source dimensions `n = 25`, `m = 24`, Eq. (2) has denominator 600
inside its amplification factor and denominator 25 outside it. -/
theorem planetaryIndex_source_dimensions (k : ℕ) (deltaW : Fin 25 → ℝ) :
    planetaryIndex 25 24 k deltaW =
      (1 + (k : ℝ) / 600) * (1 / 25) * ∑ j, deltaW j := by
  unfold planetaryIndex
  norm_num only [Nat.cast_ofNat]
  ring_nf

/-- The constant-span reduction at the source dimensions. -/
theorem planetaryIndex_constant_source {k : ℕ} {deltaW : Fin 25 → ℝ} {c : ℝ}
    (hconstant : ∀ j, deltaW j = c) :
    planetaryIndex 25 24 k deltaW = (1 + (k : ℝ) / 600) * c := by
  convert planetaryIndex_constant (n := 25) (m := 24) (k := k)
    (deltaW := deltaW) (c := c) (by norm_num) (by norm_num) hconstant using 1
  norm_num

/-- Nonnegative supplied spans and the natural-number count `k` give a
nonnegative planetary index at positive grid dimensions. -/
theorem planetaryIndex_nonneg {n m k : ℕ} {deltaW : Fin n → ℝ}
    (hn : 0 < n) (hm : 0 < m) (hdelta : ∀ j, 0 ≤ deltaW j) :
    0 ≤ planetaryIndex n m k deltaW := by
  have hn0 : 0 ≤ (n : ℝ) := by exact_mod_cast hn.le
  have hm0 : 0 ≤ (m : ℝ) := by exact_mod_cast hm.le
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hfactor : 0 ≤ 1 + (k : ℝ) * (n : ℝ)⁻¹ * (m : ℝ)⁻¹ :=
    add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg hk0 (inv_nonneg.mpr hn0)) (inv_nonneg.mpr hm0))
  exact mul_nonneg
    (mul_nonneg hfactor (inv_nonneg.mpr hn0))
    (Finset.sum_nonneg fun j _ => hdelta j)

/-- Nonnegativity at the printed `25 × 24` grid dimensions. -/
theorem planetaryIndex_nonneg_source {k : ℕ} {deltaW : Fin 25 → ℝ}
    (hdelta : ∀ j, 0 ≤ deltaW j) : 0 ≤ planetaryIndex 25 24 k deltaW := by
  exact planetaryIndex_nonneg (by norm_num) (by norm_num) hdelta

/-! ## PIS-PD5: conditional threshold, run, and power algebra -/

/-- Source onset convention: equality with 4.0 is included. -/
def stormOnset (wp : ℝ) : Prop := 4 ≤ wp

/-- Source end convention: values strictly below 4.0 end a storm. -/
def stormEnd (wp : ℝ) : Prop := wp < 4

/-- Source intense-peak convention: equality with 6.0 is included. -/
def intensePeak (wpmax : ℝ) : Prop := 6 ≤ wpmax

/-- Source-defined power in p.u.: peak index times duration in hours. -/
def stormPower (wpmax durationHours : ℝ) : ℝ := wpmax * durationHours

/-- Source superstorm convention, with a strict threshold on power. -/
def superstorm (wpmax durationHours : ℝ) : Prop := 1000 < stormPower wpmax durationHours

/-- Onset and end are complementary on every supplied real value. -/
theorem stormOnset_iff_not_stormEnd (wp : ℝ) : stormOnset wp ↔ ¬stormEnd wp := by
  unfold stormOnset stormEnd
  exact not_lt.symm

/-- The onset threshold itself is included and is not an end value. -/
theorem stormOnset_at_four : stormOnset 4 ∧ ¬stormEnd 4 := by
  norm_num [stormOnset, stormEnd]

/-- Every value strictly below four satisfies the end convention. -/
theorem stormEnd_of_lt_four {wp : ℝ} (hwp : wp < 4) : stormEnd wp := hwp

/-- The intense-peak threshold itself is included. -/
theorem intensePeak_at_six : intensePeak 6 := le_rfl

/-- Power is definitionally the peak-duration product. -/
theorem stormPower_eq_mul (wpmax durationHours : ℝ) :
    stormPower wpmax durationHours = wpmax * durationHours := rfl

/-- Exactly 1000 p.u. does not satisfy the strict superstorm condition. -/
theorem not_superstorm_at_power_threshold {wpmax durationHours : ℝ}
    (hpower : stormPower wpmax durationHours = 1000) :
    ¬superstorm wpmax durationHours := by
  unfold superstorm
  rw [hpower]
  exact lt_irrefl 1000

/-- The binary mask for a supplied ordered series uses the inclusive onset
threshold at every sample. -/
noncomputable def stormMask (orderedWp : List ℝ) : List Bool := by
  classical
  exact orderedWp.map fun wp => decide (stormOnset wp)

/-- Conditional contiguous runs in a supplied ordered, consecutive-sample
series.  No duration minimum, gap joining, interpolation, or missing-data rule
is inferred from the article. -/
noncomputable def conditionalStormRuns (orderedWp : List ℝ) :
    List ThresholdRuns.Window :=
  ThresholdRuns.exceedanceRuns (stormMask orderedWp)

/-- The mask has one entry per supplied sample. -/
theorem stormMask_length (orderedWp : List ℝ) :
    (stormMask orderedWp).length = orderedWp.length := by
  simp [stormMask]

/-- At every valid sample position, the run mask is true exactly for the
source's inclusive onset predicate. -/
theorem stormMask_getElem (orderedWp : List ℝ) (i : ℕ) (hi : i < orderedWp.length) :
    (stormMask orderedWp)[i]'(by simpa [stormMask_length] using hi) = true ↔
      stormOnset orderedWp[i] := by
  classical
  simp [stormMask]

/-! ## PIS-PD6: common-calendar phase and affine trend -/

/-- A numerical month indexed by its calendar type.  Values of `T`, `m`, and
`M` must have the same `Calendar` index, making the common-scale premise part
of the formal type rather than an implicit unit conversion. -/
structure Month (Calendar : Type) where
  value : ℝ

/-- Eq. (4): the source symbol is `Φ`.  Real division is guarded by an explicit
`M ≠ m` premise in all endpoint, interior, and affine-slope theorems. -/
noncomputable def Φ {Calendar : Type} (T m M : Month Calendar) : ℝ :=
  (T.value - m.value) / (M.value - m.value)

/-- Eq. (3): storm number is affine in `Φ`. -/
def stormNumber (a b phase : ℝ) : ℝ := a + b * phase

/-- At the solar minimum, normalized phase is zero. -/
theorem phase_at_minimum {Calendar : Type} (m M : Month Calendar)
    (_hMm : M.value ≠ m.value) : Φ m m M = 0 := by
  simp [Φ]

/-- At the solar maximum, normalized phase is one. -/
theorem phase_at_maximum {Calendar : Type} (m M : Month Calendar)
    (hMm : M.value ≠ m.value) : Φ M m M = 1 := by
  exact div_self (sub_ne_zero.mpr hMm)

/-- Strictly bracketed event months have normalized phase strictly between
zero and one. -/
theorem phase_mem_Ioo {Calendar : Type} {T m M : Month Calendar}
    (hmT : m.value < T.value) (hTM : T.value < M.value) :
    Φ T m M ∈ Set.Ioo 0 1 := by
  have hdenominator : 0 < M.value - m.value := sub_pos.mpr (hmT.trans hTM)
  constructor
  · exact div_pos (sub_pos.mpr hmT) hdenominator
  · exact (div_lt_one hdenominator).mpr (sub_lt_sub_right hTM m.value)

/-- Direct substitution of Eq. (4) into Eq. (3). -/
theorem stormNumber_substitute_phase {Calendar : Type} (a b : ℝ)
    (T m M : Month Calendar) :
    stormNumber a b (Φ T m M) =
      a + b * ((T.value - m.value) / (M.value - m.value)) := by
  rfl

/-- Eq. (3)-(4) is affine in event month with slope `b / (M - m)` on a common
calendar scale and a nonzero denominator. -/
theorem stormNumber_affine_eventMonth {Calendar : Type} (a b : ℝ)
    (T m M : Month Calendar) (hMm : M.value ≠ m.value) :
    stormNumber a b (Φ T m M) =
      (a - b * m.value / (M.value - m.value)) +
        (b / (M.value - m.value)) * T.value := by
  have hdenominator : M.value - m.value ≠ 0 := sub_ne_zero.mpr hMm
  unfold stormNumber Φ
  field_simp
  ring

/-- The affine trend equals its intercept at the solar minimum. -/
theorem stormNumber_at_minimum {Calendar : Type} (a b : ℝ) (m M : Month Calendar)
    (hMm : M.value ≠ m.value) : stormNumber a b (Φ m m M) = a := by
  rw [phase_at_minimum m M hMm]
  simp [stormNumber]

/-- The affine trend equals intercept plus slope at the solar maximum. -/
theorem stormNumber_at_maximum {Calendar : Type} (a b : ℝ) (m M : Month Calendar)
    (hMm : M.value ≠ m.value) : stormNumber a b (Φ M m M) = a + b := by
  rw [phase_at_maximum m M hMm]
  simp [stormNumber]

#print axioms dtec
#print axioms dtec_eq_log_sub
#print axioms dtec_pos_iff
#print axioms dtec_neg_iff
#print axioms dtec_eq_zero_iff
#print axioms tec_eq_tecmed_mul_ten_rpow_dtec
#print axioms dtec_common_unit
#print axioms stormExtreme
#print axioms quietModerate
#print axioms latitudinalSpan
#print axioms stormExtreme_or_quietModerate
#print axioms latitudinalSpan_of_stormExtreme
#print axioms latitudinalSpan_of_quietModerate
#print axioms latitudinalSpan_nonneg
#print axioms latitudinalSpan_positive_three
#print axioms latitudinalSpan_negative_three
#print axioms planetaryIndex
#print axioms planetaryIndex_k_zero
#print axioms planetaryIndex_zero
#print axioms planetaryIndex_constant
#print axioms planetaryIndex_source_dimensions
#print axioms planetaryIndex_constant_source
#print axioms planetaryIndex_nonneg
#print axioms planetaryIndex_nonneg_source
#print axioms stormOnset
#print axioms stormEnd
#print axioms intensePeak
#print axioms stormPower
#print axioms superstorm
#print axioms stormOnset_iff_not_stormEnd
#print axioms stormOnset_at_four
#print axioms stormEnd_of_lt_four
#print axioms intensePeak_at_six
#print axioms stormPower_eq_mul
#print axioms not_superstorm_at_power_threshold
#print axioms stormMask
#print axioms conditionalStormRuns
#print axioms stormMask_length
#print axioms stormMask_getElem
#print axioms Month
#print axioms Φ
#print axioms stormNumber
#print axioms phase_at_minimum
#print axioms phase_at_maximum
#print axioms phase_mem_Ioo
#print axioms stormNumber_substitute_phase
#print axioms stormNumber_affine_eventMonth
#print axioms stormNumber_at_minimum
#print axioms stormNumber_at_maximum

end GeoLean.Dynamics.PlanetaryIonosphericStormIndex
