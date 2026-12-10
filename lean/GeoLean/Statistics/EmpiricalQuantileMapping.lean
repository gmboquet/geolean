import GeoLean.Statistics.RealLawQuantile
import GeoLean.Statistics.WeightedEmpiricalQuantile
import GeoLean.Statistics.WeightedFiniteLaw

/-!
# Empirical quantile mapping

An atomic source value can represent a whole interval of probability
levels. The inverse CDF of the target law maps each level separately.
The interval endpoints and any rule for selecting a level are explicit.
-/

namespace GeoLean.Statistics.EmpiricalQuantileMapping

open MeasureTheory ProbabilityTheory Set
open RealLawQuantile (quantile quantile_le_iff quantile_mono_level)
open WeightedEmpiricalQuantile (IsQuantile cumulative below)

variable {Index : Type*} [Fintype Index]

theorem cdf_eq_cumulative (w v : Index → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (x : ℝ) :
    cdf (WeightedFiniteLaw.law w v) x = cumulative w v x := by
  classical
  letI := WeightedFiniteLaw.probability w v hw hsum
  rw [cdf_eq_real]
  have h := WeightedFiniteLaw.integral_eq_sum w v hw ((Iic x).indicator (fun _ => (1 : ℝ)))
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h, cumulative, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : v i ≤ x <;> simp [Set.indicator, hi]

theorem quantile_eq_of_empirical_quantile (w v : Index → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hx : IsQuantile w v p x) : quantile (WeightedFiniteLaw.law w v) p = x := by
  have threshold (t : ℝ) :
      quantile (WeightedFiniteLaw.law w v) p ≤ t ↔ p ≤ cumulative w v t := by
    rw [quantile_le_iff _ _ hp₀ hp₁, cdf_eq_cumulative w v hw hsum]
  apply le_antisymm ((threshold x).2 hx.2)
  by_contra! h
  have hmass := WeightedEmpiricalQuantile.cumulative_le_below hw
    (show ∀ i, v i ≤ quantile (WeightedFiniteLaw.law w v) p → v i < x from
      fun _ hi => hi.trans_lt h)
  exact (not_lt_of_ge (((threshold _).1 le_rfl).trans hmass)) hx.1

theorem quantile_eq_iff_empirical_quantile (w v : Index → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    quantile (WeightedFiniteLaw.law w v) p = x ↔ IsQuantile w v p x := by
  refine ⟨?_, quantile_eq_of_empirical_quantile w v hw hsum hp₀ hp₁⟩
  intro heq
  have htotal : p ≤ ∑ i, w i := hsum.symm ▸ hp₁.le
  obtain ⟨y, hy, _⟩ := WeightedEmpiricalQuantile.existsUnique_quantile w v hw hp₀ htotal
  rw [← heq, quantile_eq_of_empirical_quantile w v hw hsum hp₀ hp₁ hy]
  exact hy

theorem quantile_requires_occurrence (w v : Index → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (h : quantile (WeightedFiniteLaw.law w v) p = x) : ∃ i, v i = x := by
  classical
  by_contra! hmissing
  have hset : Finset.univ.filter (fun i => v i < x) = Finset.univ.filter (fun i => v i ≤ x) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle (hmissing i)⟩
  have hmass : below w v x = cumulative w v x := by
    rw [below, cumulative, hset]
  have hx := (quantile_eq_iff_empirical_quantile w v hw hsum hp₀ hp₁).1 h
  exact (not_lt_of_ge (hx.2.trans_eq hmass.symm)) hx.1

theorem level_lt_of_source_lt (w v : Index → ℝ) (hw : ∀ i, 0 ≤ w i)
    {p q x y : ℝ} (hx : IsQuantile w v p x) (hy : IsQuantile w v q y) (hxy : x < y) :
    p < q := by
  have hmass := WeightedEmpiricalQuantile.cumulative_le_below hw
    (show ∀ i, v i ≤ x → v i < y from fun _ hi => hi.trans_lt hxy)
  exact hx.2.trans_lt (hmass.trans_lt hy.1)

theorem target_quantile_le_of_source_lt (w v : Index → ℝ) (hw : ∀ i, 0 ≤ w i) (G : Measure ℝ)
    {p q x y : ℝ} (hx : IsQuantile w v p x) (hy : IsQuantile w v q y)
    (hxy : x < y) (hp : 0 < p) (hq : q < 1) : quantile G p ≤ quantile G q :=
  quantile_mono_level G hp (level_lt_of_source_lt w v hw hx hy hxy).le hq

/-- A target CDF threshold between two compatible levels separates their outputs. -/
theorem tied_source_separated_target (w v : Index → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (G : Measure ℝ) {p q x t : ℝ} (hp : 0 < p) (hq : q < 1)
    (hxp : IsQuantile w v p x) (hxq : IsQuantile w v q x)
    (hpt : p ≤ cdf G t) (htq : cdf G t < q) :
    quantile (WeightedFiniteLaw.law w v) p = x ∧
      quantile (WeightedFiniteLaw.law w v) q = x ∧ quantile G p < quantile G q := by
  have hpq := hpt.trans_lt htq
  have hp₁ := hpq.trans hq
  have hq₀ := hp.trans hpq
  refine ⟨quantile_eq_of_empirical_quantile w v hw hsum hp hp₁ hxp,
    quantile_eq_of_empirical_quantile w v hw hsum hq₀ hq hxq, ?_⟩
  exact ((quantile_le_iff G p hp hp₁ t).2 hpt).trans_lt
    (lt_of_not_ge fun h => (not_le_of_gt htq) ((quantile_le_iff G q hq₀ hq t).1 h))

theorem target_quantile_gap_le (G : Measure ℝ) {lo hi p q : ℝ}
    (hlo : 0 < lo) (hhi : hi < 1) (hp : p ∈ Icc lo hi) (hq : q ∈ Icc lo hi) :
    |quantile G p - quantile G q| ≤ quantile G hi - quantile G lo := by
  have hp₀ := hlo.trans_le hp.1
  have hq₀ := hlo.trans_le hq.1
  have hlp := quantile_mono_level G hlo hp.1 (hp.2.trans_lt hhi)
  have hlq := quantile_mono_level G hlo hq.1 (hq.2.trans_lt hhi)
  have hpu := quantile_mono_level G hp₀ hp.2 hhi
  have hqu := quantile_mono_level G hq₀ hq.2 hhi
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem target_quantile_nonneg (G : Measure ℝ) [IsProbabilityMeasure G]
    (hsupport : ∀ t < 0, cdf G t = 0) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    0 ≤ quantile G p := by
  by_contra! h
  have hle := (quantile_le_iff G p hp₀ hp₁ _).1 le_rfl
  rw [hsupport _ h] at hle
  exact (not_le_of_gt hp₀) hle

end GeoLean.Statistics.EmpiricalQuantileMapping
