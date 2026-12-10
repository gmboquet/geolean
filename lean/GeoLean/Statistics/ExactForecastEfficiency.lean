import GeoLean.Statistics.ForecastEfficiency
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Exact-fit and benchmark comparisons for paired forecast scores -/

namespace GeoLean.Statistics.ExactForecastEfficiency

open GeoLean.Statistics.ForecastEfficiency
open scoped BigOperators

variable {Index : Type*} [Fintype Index] [Nonempty Index]

theorem mse_eq_zero_iff (sim obs : Index → ℝ) : mse sim obs = 0 ↔ sim = obs := by
  rw [mse, Fintype.expect_eq_zero_iff_of_nonneg (show 0 ≤ fun i => (sim i - obs i) ^ 2 by
    intro i
    exact sq_nonneg _)]
  simp [funext_iff, pow_eq_zero_iff, sub_eq_zero]

omit [Nonempty Index] in
theorem nse_le_one (sim obs : Index → ℝ) (hv : 0 < variance obs) : nse sim obs ≤ 1 := by
  have hm : 0 ≤ mse sim obs := Finset.expect_nonneg (fun i _ => sq_nonneg _)
  exact sub_le_self _ (div_nonneg hm hv.le)

theorem nse_eq_one_iff (sim obs : Index → ℝ) (hv : 0 < variance obs) :
    nse sim obs = 1 ↔ sim = obs := by
  have hdiff (x : ℝ) : 1 - x = 1 ↔ x = 0 := by
    constructor <;> intro h <;> linarith
  rw [nse, hdiff, div_eq_zero_iff, or_iff_left hv.ne', mse_eq_zero_iff]

omit [Nonempty Index] in
theorem nse_above_benchmark_iff (sim obs bench : Index → ℝ) (hv : 0 < variance obs) :
    nse bench obs < nse sim obs ↔ mse sim obs < mse bench obs := by
  rw [nse, nse, sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right hv]

theorem kge_components_le_one (r a b : ℝ) : kgeComponents r a b ≤ 1 :=
  sub_le_self _ (Real.sqrt_nonneg _)

theorem kge_components_eq_one_iff (r a b : ℝ) :
    kgeComponents r a b = 1 ↔ r = 1 ∧ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    have hroot : Real.sqrt ((r - 1)^2 + (a - 1)^2 + (b - 1)^2) = 0 := by
      unfold kgeComponents at h
      linarith
    have hsum : (r - 1)^2 + (a - 1)^2 + (b - 1)^2 = 0 := by
      have hnonneg : 0 ≤ (r - 1)^2 + (a - 1)^2 + (b - 1)^2 := by positivity
      simpa [hroot] using (Real.sq_sqrt hnonneg).symm
    have hr : (r - 1)^2 = 0 := by nlinarith only [hsum, sq_nonneg (a - 1), sq_nonneg (b - 1)]
    have ha : (a - 1)^2 = 0 := by nlinarith only [hsum, sq_nonneg (r - 1), sq_nonneg (b - 1)]
    have hb : (b - 1)^2 = 0 := by nlinarith only [hsum, sq_nonneg (r - 1), sq_nonneg (a - 1)]
    exact ⟨sub_eq_zero.mp (pow_eq_zero hr), sub_eq_zero.mp (pow_eq_zero ha),
      sub_eq_zero.mp (pow_eq_zero hb)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [kgeComponents]

theorem paired_kge_eq_one_iff (sim obs : Index → ℝ) (hs : 0 < variance sim)
    (ho : 0 < variance obs) (hm : mean obs ≠ 0) : pairedKge sim obs = some 1 ↔ sim = obs := by
  have hsdSim := Real.sqrt_pos.mpr hs
  have hsdObs := Real.sqrt_pos.mpr ho
  rw [pairedKge, if_pos ⟨hsdSim, hsdObs, hm⟩, Option.some.injEq, kge_components_eq_one_iff]
  constructor
  · rintro ⟨hr, ha, hb⟩
    apply (nse_eq_one_iff sim obs ho).1
    rw [nse_eq_moment_ratios sim obs hs ho hm, hr, ha, hb]
    norm_num
  · rintro rfl
    have hcov : covariance sim sim = variance sim := by simp only [covariance, variance, pow_two]
    have hvar : variance sim ≠ 0 := hs.ne'
    rw [pearson, hcov, ← pow_two, standardDeviation, Real.sq_sqrt hs.le]
    exact ⟨div_self hvar, div_self hsdSim.ne', div_self hm⟩

end GeoLean.Statistics.ExactForecastEfficiency
