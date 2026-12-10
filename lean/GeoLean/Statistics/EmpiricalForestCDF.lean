import GeoLean.Statistics.WeightedEmpiricalQuantile

/-!
# Empirical CDFs from finite forests

For a fixed predictor, each routed leaf supplies a nonempty finite
collection of training occurrences. Equal tree weights and equal
weights within each leaf give a normalized weighted empirical forecast.
The occurrence index retains duplicate bootstrap or tied observations.
-/

namespace GeoLean.Statistics.EmpiricalForestCDF

open WeightedEmpiricalQuantile (cumulative below IsQuantile)

variable {Tree Slot : Type*} [Fintype Tree] [Nonempty Tree] [Fintype Slot] [DecidableEq Slot]

noncomputable section

def leafWeight (leaves : Tree → Finset Slot) (t : Tree) (i : Slot) : ℝ :=
  if i ∈ leaves t then ((leaves t).card : ℝ)⁻¹ else 0

def forestWeight (leaves : Tree → Finset Slot) (p : Tree × Slot) : ℝ :=
  leafWeight leaves p.1 p.2 / Fintype.card Tree

def forecastCDF (leaves : Tree → Finset Slot) (values : Tree → Slot → ℝ) (x : ℝ) : ℝ :=
  cumulative (forestWeight leaves) (fun p => values p.1 p.2) x

omit [Nonempty Tree] [Fintype Slot] in
theorem forestWeight_nonneg (leaves : Tree → Finset Slot) (p : Tree × Slot) :
    0 ≤ forestWeight leaves p := by
  unfold forestWeight leafWeight
  split <;> positivity

theorem forestWeight_sum (leaves : Tree → Finset Slot)
    (hn : ∀ t, (leaves t).Nonempty) : ∑ p, forestWeight leaves p = 1 := by
  classical
  have hleaf (t : Tree) : ∑ i, leafWeight leaves t i = 1 := by
    simp only [leafWeight, ← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter, (Finset.card_pos.mpr (hn t)).ne']
  have hnT : (Fintype.card Tree : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [forestWeight, Fintype.sum_prod_type, ← Finset.sum_div, hleaf, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, div_self hnT]

omit [Nonempty Tree] in
theorem forecastCDF_eq_mean (leaves : Tree → Finset Slot) (values : Tree → Slot → ℝ) (x : ℝ) :
    forecastCDF leaves values x =
      (∑ t, cumulative (leafWeight leaves t) (values t) x) / Fintype.card Tree := by
  classical
  simp only [forecastCDF, cumulative, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : values t i ≤ x <;> simp [forestWeight, h]

theorem forecastCDF_of_constant (leaves : Tree → Finset Slot) (hn : ∀ t, (leaves t).Nonempty)
    (c x : ℝ) :
    forecastCDF leaves (fun _ _ => c) x = if c ≤ x then 1 else 0 := by
  classical
  by_cases h : c ≤ x <;> simp [forecastCDF, cumulative, h, forestWeight_sum leaves hn]

theorem existsUnique_forecast_quantile (leaves : Tree → Finset Slot) (values : Tree → Slot → ℝ)
    (hn : ∀ t, (leaves t).Nonempty) {target : ℝ} (ht : 0 < target) (h₁ : target ≤ 1) :
    ∃! q, IsQuantile (forestWeight leaves) (fun p => values p.1 p.2) target q :=
  WeightedEmpiricalQuantile.existsUnique_quantile (forestWeight leaves) _
    (forestWeight_nonneg leaves) ht (by simpa only [forestWeight_sum leaves hn] using h₁)

theorem forecast_quantile_mem_interval (leaves : Tree → Finset Slot) (values : Tree → Slot → ℝ)
    {target q lower upper : ℝ} (hn : ∀ t, (leaves t).Nonempty)
    (ht : 0 < target) (h₁ : target ≤ 1) (hvalues : ∀ t i, values t i ∈ Set.Icc lower upper)
    (hq : IsQuantile (forestWeight leaves) (fun p => values p.1 p.2) target q) :
    q ∈ Set.Icc lower upper := by
  classical
  constructor
  · by_contra! h
    have hz : cumulative (forestWeight leaves) (fun p => values p.1 p.2) q = 0 := by
      simp [cumulative, show ∀ p : Tree × Slot, ¬ values p.1 p.2 ≤ q from
        fun p => not_le_of_gt (h.trans_le (hvalues p.1 p.2).1)]
    exact ht.not_ge (hz ▸ hq.2)
  · by_contra! h
    have hfull : below (forestWeight leaves) (fun p => values p.1 p.2) q = 1 := by
      simp [below, show ∀ p : Tree × Slot, values p.1 p.2 < q from
        fun p => (hvalues p.1 p.2).2.trans_lt h, forestWeight_sum leaves hn]
    exact h₁.not_gt (hfull ▸ hq.1)

end

end GeoLean.Statistics.EmpiricalForestCDF
