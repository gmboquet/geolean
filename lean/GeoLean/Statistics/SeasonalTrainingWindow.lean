import GeoLean.Statistics.EmpiricalQuantileMapping

/-!
# Complete seasonal windows for empirical training laws

A window consists of one occurrence for every base-year and offset.
The calendar lookup is supplied so that year boundaries, model calendars,
and matched observations are checked at the point of application.
-/

namespace GeoLean.Statistics.SeasonalTrainingWindow

open MeasureTheory ProbabilityTheory
open EmpiricalQuantileMapping (cdf_eq_cumulative)
open WeightedEmpiricalQuantile (cumulative)
open RealLawQuantile (quantile)

abbrev Slot (years radius : ℕ) := Fin years × Fin (2 * radius + 1)

def dayOffset (radius : ℕ) (slot : Fin (2 * radius + 1)) : ℤ := (slot : ℕ) - (radius : ℤ)

theorem dayOffset_mem (radius : ℕ) (slot : Fin (2 * radius + 1)) :
    dayOffset radius slot ∈ Set.Icc (-(radius : ℤ)) radius := by
  have h := slot.isLt
  change -(radius : ℤ) ≤ dayOffset radius slot ∧ dayOffset radius slot ≤ radius
  unfold dayOffset
  omega

theorem existsUnique_dayOffset (radius : ℕ) (d : ℤ)
    (hd : d ∈ Set.Icc (-(radius : ℤ)) radius) :
    ∃! slot : Fin (2 * radius + 1), dayOffset radius slot = d := by
  obtain ⟨hl, hu⟩ := hd
  let i := (d + (radius : ℤ)).toNat
  have hi : i < 2 * radius + 1 := by
    dsimp [i]
    omega
  have heq : dayOffset radius ⟨i, hi⟩ = d := by
    unfold dayOffset
    dsimp [i]
    omega
  refine ⟨⟨i, hi⟩, heq, fun j hj => ?_⟩
  apply Fin.ext
  have hj' : (j.val : ℤ) - (radius : ℤ) = d := hj
  have hi' : (i : ℤ) - (radius : ℤ) = d := heq
  change j.val = i
  have hequal : (j.val : ℤ) = (i : ℤ) := by omega
  exact_mod_cast hequal

theorem card_slot (years radius : ℕ) :
    Fintype.card (Slot years radius) = years * (2 * radius + 1) := by simp [Slot]

noncomputable section

def weight (years radius : ℕ) (_ : Slot years radius) : ℝ :=
  (Fintype.card (Slot years radius) : ℝ)⁻¹

def law {years radius : ℕ} (sample : Slot years radius → ℝ) : Measure ℝ :=
  WeightedFiniteLaw.law (weight years radius) sample

theorem weight_nonneg {years radius : ℕ} (i : Slot years radius) : 0 ≤ weight years radius i :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

theorem weight_sum (years radius : ℕ) (hyears : 0 < years) :
    ∑ i : Slot years radius, weight years radius i = 1 := by
  have hcard : (Fintype.card (Slot years radius) : ℝ) ≠ 0 := by
    rw [card_slot, Nat.cast_mul]
    positivity
  simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]

theorem law_probability {years radius : ℕ} (hyears : 0 < years) (sample : Slot years radius → ℝ) :
    IsProbabilityMeasure (law sample) :=
  WeightedFiniteLaw.probability _ _ weight_nonneg (weight_sum years radius hyears)

theorem cdf_eq_sample_fraction {years radius : ℕ} (hyears : 0 < years)
    (sample : Slot years radius → ℝ) (t : ℝ) :
    cdf (law sample) t =
      ((Finset.univ.filter fun i => sample i ≤ t).card : ℝ) / (years * (2 * radius + 1) : ℕ) := by
  rw [law, cdf_eq_cumulative _ _ weight_nonneg (weight_sum years radius hyears)]
  simp [cumulative, weight, nsmul_eq_mul, div_eq_mul_inv]

theorem quantile_nonneg {years radius : ℕ} (hyears : 0 < years)
    (sample : Slot years radius → ℝ) (hsample : ∀ i, 0 ≤ sample i) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) : 0 ≤ quantile (law sample) p := by
  letI := law_probability hyears sample
  apply EmpiricalQuantileMapping.target_quantile_nonneg _ _ hp₀ hp₁
  intro t ht
  rw [cdf_eq_sample_fraction hyears sample t]
  have hfilter : Finset.univ.filter (fun i => sample i ≤ t) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    exact fun i _ h => (not_le_of_gt (ht.trans_le (hsample i))) h
  simp [hfilter]

end

end GeoLean.Statistics.SeasonalTrainingWindow
