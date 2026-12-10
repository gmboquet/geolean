import GeoLean.Statistics.EmpiricalForestCDF

/-!
# Taillardat et al. (2016), quantile regression forests

Section 2a(4) averages the empirical CDFs in the routed leaves.
This yields interior generalized-inverse quantiles within the range
of the training responses. The equality displayed in Eq. (1) can
fail at a jump of the forest CDF.
-/

namespace GeoLean.Statistics.Taillardat2016Forest

open EmpiricalForestCDF
open WeightedEmpiricalQuantile (cumulative IsQuantile)

variable {Tree Slot : Type*} [Fintype Tree] [Nonempty Tree] [Fintype Slot] [DecidableEq Slot]

omit [Nonempty Tree] in
theorem leaf_cdf_average (leaves : Tree → Finset Slot) (values : Tree → Slot → ℝ) (x : ℝ) :
    forecastCDF leaves values x =
      (∑ t, cumulative (leafWeight leaves t) (values t) x) / Fintype.card Tree :=
  forecastCDF_eq_mean leaves values x

theorem quantile_within_training_range (leaves : Tree → Finset Slot)
    (values : Tree → Slot → ℝ) (hn : ∀ t, (leaves t).Nonempty)
    {target lower upper : ℝ} (ht : 0 < target) (h₁ : target ≤ 1)
    (hvalues : ∀ t i, values t i ∈ Set.Icc lower upper) :
    ∃! q, IsQuantile (forestWeight leaves) (fun p => values p.1 p.2) target q ∧
      q ∈ Set.Icc lower upper := by
  obtain ⟨q, hq, hu⟩ := existsUnique_forecast_quantile leaves values hn ht h₁
  exact ⟨q, ⟨hq, forecast_quantile_mem_interval leaves values hn ht h₁ hvalues hq⟩,
    fun q' hq' => hu q' hq'.1⟩

theorem cdf_equality_fails_for_atomic_forest (leaves : Tree → Finset Slot)
    (hn : ∀ t, (leaves t).Nonempty) (c : ℝ) :
    ¬ ∃ q, forecastCDF leaves (fun _ _ => c) q = 1 / 2 := by
  rintro ⟨q, hq⟩
  rw [forecastCDF_of_constant leaves hn] at hq
  split at hq <;> norm_num at hq

end GeoLean.Statistics.Taillardat2016Forest
