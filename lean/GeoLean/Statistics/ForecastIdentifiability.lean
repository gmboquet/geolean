import GeoLean.Statistics.ForecastEvaluation

/-! # Identifiability and feasibility of a point forecast

Two continuations of the same observed history share a single issued
forecast. A future-dependent transformation can separate its targets.
-/

namespace GeoLean.Statistics.ForecastIdentifiability

/-- A deterministic prediction with the same information cannot agree
with both versions to better than half the separation. -/
theorem two_completions {I : Type*} (policy : I → ℝ) (u v : I) (same : u = v)
    (before after gap : ℝ) (apart : gap ≤ |after-before|) :
    gap/2 ≤ max |policy u-before| |policy v-after| := by
  subst v
  have h : |after-before| ≤ |policy u-after| + |policy u-before| := by
    simpa only [abs_sub_comm after (policy u)] using abs_sub_le after (policy u) before
  have h₁ := le_max_left |policy u-before| |policy u-after|
  have h₂ := le_max_right |policy u-before| |policy u-after|
  linarith

/-- An outward enclosure of the target difference suffices. Its sign
need not be fixed across the issues under comparison. -/
theorem separated_interval {I : Type*} (policy : I → ℝ) {u v : I} (same : u = v)
    {before after lo hi ε : ℝ}
    (lower : lo ≤ after-before) (upper : after-before ≤ hi)
    (apart : hi < -2*ε ∨ 2*ε < lo) :
    ε < max |policy u-before| |policy v-after| := by
  have h : 2*ε < |after-before| := by
    rcases apart with h | h
    · exact lt_abs.mpr (.inr (by linarith))
    · exact lt_abs.mpr (.inl (by linarith))
  linarith [two_completions policy u v same before after |after-before| le_rfl]

/-- Every feasible history of nonnegative hours and production rates needs
at least the sum of negative magnitudes in absolute changes. This sum is
also the exact reduction of absolute error under a nonnegative projection. -/
theorem minimum_correction {I : Type*} (rows : Finset I)
    (p y hours rate : I → ℝ)
    (hy : ∀ i ∈ rows, 0 ≤ y i)
    (hh : ∀ i ∈ rows, 0 ≤ hours i) (hr : ∀ i ∈ rows, 0 ≤ rate i) :
    (∑ i ∈ rows, max (-p i) 0) ≤ ∑ i ∈ rows, |hours i * rate i - p i| ∧
    (∑ i ∈ rows, |p i - y i|) - (∑ i ∈ rows, |max (p i) 0 - y i|) =
      ∑ i ∈ rows, max (-p i) 0 := by
  constructor
  · refine Finset.sum_le_sum (fun i hi => max_le ?_ (abs_nonneg _))
    have nonneg := mul_nonneg (hh i hi) (hr i hi)
    exact le_trans (by linarith : -p i ≤ hours i * rate i - p i) (le_abs_self _)
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi =>
      (GeoLean.Statistics.ForecastEvaluation.nonnegative_projection _ _ (hy i hi)).1

end GeoLean.Statistics.ForecastIdentifiability
