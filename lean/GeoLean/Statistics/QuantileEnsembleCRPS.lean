import GeoLean.Statistics.ContinuousRankedProbabilityScore
import GeoLean.Statistics.RealLawQuantile
import Mathlib.Order.Interval.Finset.Fin

/-!
# Midpoint quantile ensembles for CRPS

An equal-weight ensemble takes CDF values on a finite uniform grid.
Midpoint quantiles choose a nearest grid value at each threshold.
This proves expected CRPS optimality when the quantile law is the
verifying law. The construction works with atoms and tied values.
-/

namespace GeoLean.Statistics.QuantileEnsembleCRPS

open MeasureTheory Set
open ContinuousRankedProbabilityScore
open scoped BigOperators

noncomputable section

def midpoint {n : ℕ} (i : Fin n) : ℝ := ((i.val : ℝ) + 1 / 2) / n

theorem midpoint_pos {n : ℕ} (i : Fin n) : 0 < midpoint i := by
  have hn : 0 < n := i.pos
  unfold midpoint
  positivity

theorem midpoint_lt_one {n : ℕ} (i : Fin n) : midpoint i < 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hi : ((i.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast i.isLt
  unfold midpoint
  apply (div_lt_iff₀ hn).2
  push_cast at hi
  linarith

theorem midpoint_mono (n : ℕ) : Monotone (midpoint (n := n)) := by
  intro i j h
  unfold midpoint
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hij : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
  linarith

def midpointCount (n : ℕ) (p : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => midpoint i ≤ p).card

theorem midpoint_count_le_size (n : ℕ) (p : ℝ) : midpointCount n p ≤ n := by
  simpa only [midpointCount, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => midpoint i ≤ p))

theorem lt_midpoint_count_iff {n : ℕ} (p : ℝ) (i : Fin n) :
    i.val < midpointCount n p ↔ midpoint i ≤ p := by
  constructor
  · intro h
    by_contra! hmid
    have hsubset : (Finset.univ.filter fun j : Fin n => midpoint j ≤ p) ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra! hij
      exact (not_le_of_gt (hmid.trans_le (midpoint_mono n hij))) (Finset.mem_filter.mp hj).2
    have hcard := Finset.card_le_card hsubset
    rw [Fin.card_Iio] at hcard
    exact (not_le_of_gt h) hcard
  · intro h
    have hsubset : Finset.Iic i ⊆ (Finset.univ.filter fun j : Fin n => midpoint j ≤ p) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (midpoint_mono n (Finset.mem_Iic.mp hj)).trans h⟩
    have hcard := Finset.card_le_card hsubset
    rwa [Fin.card_Iic] at hcard

theorem midpoint_count_bounds (n : ℕ) (hn : 0 < n) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (midpointCount n p : ℝ) - 1 / 2 ≤ (n : ℝ) * p ∧
      (n : ℝ) * p ≤ (midpointCount n p : ℝ) + 1 / 2 := by
  let r := midpointCount n p
  have hr : r ≤ n := midpoint_count_le_size n p
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change (r : ℝ) - 1 / 2 ≤ (n : ℝ) * p ∧ (n : ℝ) * p ≤ (r : ℝ) + 1 / 2
  constructor
  · by_cases hr₀ : r = 0
    · have h : 0 ≤ (n : ℝ) * p := by positivity
      rw [hr₀, Nat.cast_zero]
      linarith
    · let i : Fin n := ⟨r - 1, by omega⟩
      have hi : midpoint i ≤ p := (lt_midpoint_count_iff p i).1 (show r - 1 < r by omega)
      have hi' := (div_le_iff₀ hn').1 hi
      change ((r - 1 : ℕ) : ℝ) + 1 / 2 ≤ p * (n : ℝ) at hi'
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hi'
      linarith
  · by_cases hrn : r = n
    · have h := mul_le_mul_of_nonneg_left hp₁ hn'.le
      rw [mul_one] at h
      rw [hrn]
      linarith
    · let i : Fin n := ⟨r, by omega⟩
      have hi : p < midpoint i := by
        by_contra! h
        exact (lt_irrefl r) ((lt_midpoint_count_iff p i).2 h)
      have hi' := (lt_div_iff₀ hn').1 hi
      change p * (n : ℝ) < (r : ℝ) + 1 / 2 at hi'
      linarith

theorem midpoint_count_nearest (n : ℕ) (hn : 0 < n) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (k : ℕ) :
    ((midpointCount n p : ℝ) / n - p)^2 ≤ ((k : ℝ) / n - p)^2 := by
  let r := midpointCount n p
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hl, hu⟩ := midpoint_count_bounds n hn hp₀ hp₁
  change (r : ℝ) - 1 / 2 ≤ (n : ℝ) * p at hl
  change (n : ℝ) * p ≤ (r : ℝ) + 1 / 2 at hu
  have h : ((r : ℝ) - n * p)^2 ≤ ((k : ℝ) - n * p)^2 := by
    rcases lt_trichotomy r k with hlt | heq | hgt
    · have hstep : (r : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      have hmid : 0 ≤ (k : ℝ) + r - 2 * n * p := by linarith
      nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - r by linarith) hmid]
    · rw [heq]
    · have hstep : (k : ℝ) + 1 ≤ r := by exact_mod_cast hgt
      have hmid : (k : ℝ) + r - 2 * n * p ≤ 0 := by linarith
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show (k : ℝ) - r ≤ 0 by linarith) hmid]
  have hrw (a : ℝ) : (a / (n : ℝ) - p)^2 = (a - n * p)^2 / (n : ℝ)^2 := by
    rw [← div_pow]
    congr 1
    field_simp
  rw [hrw, hrw]
  exact div_le_div_of_nonneg_right h (by positivity)

def midpointEnsemble (n : ℕ) (F : Measure ℝ) : Fin n → ℝ :=
  fun i => RealLawQuantile.quantile F (midpoint i)

theorem ensemble_cdf_count {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    cdf (SquaredFeatureScore.ensemble x) t =
      ((Finset.univ.filter fun i => x i ≤ t).card : ℝ) / n := by
  rw [ensemble_cdf, Fintype.card_fin]
  simp only [threshold, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem midpoint_ensemble_cdf (n : ℕ) (F : Measure ℝ) [IsProbabilityMeasure F] (t : ℝ) :
    cdf (SquaredFeatureScore.ensemble (midpointEnsemble n F)) t =
      (midpointCount n (cdf F t) : ℝ) / n := by
  have hfilter : (Finset.univ.filter fun i => midpointEnsemble n F i ≤ t) =
      Finset.univ.filter (fun i : Fin n => midpoint i ≤ cdf F t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, midpointEnsemble]
    rw [RealLawQuantile.quantile_le_iff F _ (midpoint_pos i) (midpoint_lt_one i),
      ProbabilityTheory.cdf_eq_real F t, cdf]
  rw [ensemble_cdf_count, midpointCount, hfilter]

theorem midpoint_ensemble_uniform_error (n : ℕ) (hn : 0 < n) (F : Measure ℝ)
    [IsProbabilityMeasure F] (t : ℝ) :
    |cdf (SquaredFeatureScore.ensemble (midpointEnsemble n F)) t - cdf F t| ≤ 1 / (2 * (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [midpoint_ensemble_cdf]
  obtain ⟨hl, hu⟩ := midpoint_count_bounds n hn (p := cdf F t) (by unfold cdf; positivity)
    (by unfold cdf; exact measureReal_le_one)
  have heq : (midpointCount n (cdf F t) : ℝ) / n - cdf F t =
      ((midpointCount n (cdf F t) : ℝ) - n * cdf F t) / n := by field_simp
  rw [heq, abs_div, abs_of_pos hn', div_le_iff₀ hn', abs_le]
  have h : (1 : ℝ) / (2 * (n : ℝ)) * n = 1 / 2 := by field_simp
  rw [h]
  constructor <;> linarith

theorem midpoint_ensemble_expected_optimal (n : ℕ) (hn : 0 < n) (F : Measure ℝ)
    [IsProbabilityMeasure F] (hF : Integrable id F) (x : Fin n → ℝ) :
    (∫ y, score (SquaredFeatureScore.ensemble (midpointEnsemble n F)) y ∂F) ≤
      ∫ y, score (SquaredFeatureScore.ensemble x) y ∂F := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M := SquaredFeatureScore.ensemble (midpointEnsemble n F)
  let X := SquaredFeatureScore.ensemble x
  letI : IsProbabilityMeasure M := ensemble_probability _
  letI : IsProbabilityMeasure X := ensemble_probability _
  have hM : Integrable id M := ensemble_integrable_id _
  have hX : Integrable id X := ensemble_integrable_id _
  have hs (t : ℝ) : (cdf M t - cdf F t)^2 ≤ (cdf X t - cdf F t)^2 := by
    rw [show cdf M t = _ from midpoint_ensemble_cdf n F t, show cdf X t = _ from ensemble_cdf_count x t]
    exact midpoint_count_nearest n hn (by unfold cdf; positivity) (by unfold cdf; exact measureReal_le_one) _
  have h := integral_mono (cdf_gap_integrable_and_integral M F hM hF).1
    (cdf_gap_integrable_and_integral X F hX hF).1 hs
  rw [← expected_score_gap M F hM hF, ← expected_score_gap X F hX hF] at h
  linarith

theorem midpoint_ensemble_expected_regret_bound (n : ℕ) (hn : 0 < n) (F : Measure ℝ)
    [IsProbabilityMeasure F] (hF : Integrable id F) :
    let M := SquaredFeatureScore.ensemble (midpointEnsemble n F)
    (∫ y, score M y ∂F) - (∫ y, score F y ∂F) ≤
      EnergyScore.pairExpectation distance M F / (2 * (n : ℝ)) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M := SquaredFeatureScore.ensemble (midpointEnsemble n F)
  letI : IsProbabilityMeasure M := ensemble_probability _
  have hM : Integrable id M := ensemble_integrable_id _
  change _ - _ ≤ EnergyScore.pairExpectation distance M F / _
  rw [expected_score_gap M F hM hF]
  obtain ⟨hMismatch, hPair⟩ := cdf_mismatch_integrable_and_integral M F hM hF
  let ε : ℝ := 1 / (2 * (n : ℝ))
  have hs (t : ℝ) : (cdf M t - cdf F t)^2 ≤ ε * cdfMismatch M F t := by
    have hM₀ : 0 ≤ cdf M t := by unfold cdf; positivity
    have hM₁ : cdf M t ≤ 1 := measureReal_le_one
    have hF₀ : 0 ≤ cdf F t := by unfold cdf; positivity
    have hF₁ : cdf F t ≤ 1 := measureReal_le_one
    have habs : |cdf M t - cdf F t| ≤ cdfMismatch M F t := by
      rw [abs_le]
      unfold cdfMismatch
      constructor
      · nlinarith [mul_nonneg hM₀ (sub_nonneg.mpr hF₁)]
      · nlinarith [mul_nonneg hF₀ (sub_nonneg.mpr hM₁)]
    calc
      _ = |cdf M t - cdf F t| * |cdf M t - cdf F t| := by rw [← pow_two, sq_abs]
      _ ≤ ε * |cdf M t - cdf F t| :=
        mul_le_mul_of_nonneg_right (midpoint_ensemble_uniform_error n hn F t) (abs_nonneg _)
      _ ≤ ε * cdfMismatch M F t := mul_le_mul_of_nonneg_left habs (by positivity)
  calc
    _ ≤ ∫ t, ε * cdfMismatch M F t :=
      integral_mono (cdf_gap_integrable_and_integral M F hM hF).1 (hMismatch.const_mul _) hs
    _ = _ := by rw [integral_const_mul, hPair]; simp [ε, div_eq_mul_inv, mul_comm]

end

end GeoLean.Statistics.QuantileEnsembleCRPS
