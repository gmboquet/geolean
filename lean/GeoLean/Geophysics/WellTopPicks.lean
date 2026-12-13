import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Depth ordering and thickness error from well-top picks -/

namespace GeoLean.Statistics.XiaoLearningChecks

/-- When bounding the uncertainty of two log-based well-top picks,
opposite interval ends control the possible depth-order reversal. -/
theorem separated_top_intervals_preserve_order
    {shallow deep shallowPick deepPick shallowRadius deepRadius : ℝ}
    (shallowError : |shallow - shallowPick| ≤ shallowRadius)
    (deepError : |deep - deepPick| ≤ deepRadius)
    (separation : shallowPick + shallowRadius < deepPick - deepRadius) :
    shallow < deep := by
  have shallower := (abs_le.mp shallowError).2
  have deeper := (abs_le.mp deepError).1
  linarith

end GeoLean.Statistics.XiaoLearningChecks

namespace GeoLean.Statistics.XiaoLearningDerivations

/-- URTeC 3719133 Fig. 9. With top and base in true vertical depth and a
common additive datum offset, thickness is datum invariant. Picking errors
bounded at both endpoints add in the worst case. -/
theorem brf_thickness_uncertainty {top base topPick basePick datum topRadius baseRadius : ℝ}
    (topBound : |top - topPick| ≤ topRadius) (baseBound : |base - basePick| ≤ baseRadius) :
    |((basePick + datum) - (topPick + datum)) - (base - top)| ≤ topRadius + baseRadius := by
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp topBound
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp baseBound
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms brf_thickness_uncertainty

end GeoLean.Statistics.XiaoLearningDerivations

namespace GeoLean.Geophysics.WellTopPicks

/-- An additive alignment cost changes by at most the sum of the local
cost tolerances along the candidate path. Cells here index path visits. -/
theorem path_cost_radius {Visit : Type*} (visits : Finset Visit)
    (cost perturbed radius : Visit → ℝ)
    (bounded : ∀ i ∈ visits, |perturbed i - cost i| ≤ radius i) :
    |(∑ i ∈ visits, perturbed i) - ∑ i ∈ visits, cost i| ≤ ∑ i ∈ visits, radius i := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum bounded)

/-- Subsequence dynamic time warping. The picked endpoint remains the
unique minimizing endpoint if every path to a different endpoint misses
one witness path by more than their combined cost uncertainty. -/
theorem sdtw_endpoint_stable {Path Depth : Type*} (endpoint : Path → Depth)
    (cost perturbed radius : Path → ℝ) (winner candidate : Path)
    (bound : ∀ p, |perturbed p - cost p| ≤ radius p)
    (separation : ∀ p, endpoint p ≠ endpoint winner →
      cost winner + radius winner < cost p - radius p)
    (minimum : ∀ p, perturbed candidate ≤ perturbed p) :
    endpoint candidate = endpoint winner := by
  by_contra h
  linarith [(abs_le.mp (bound candidate)).1, (abs_le.mp (bound winner)).2,
    minimum winner, separation candidate h]

end GeoLean.Geophysics.WellTopPicks

namespace GeoLean.Geophysics.WellTopPicks

alias separated_top_intervals_preserve_order :=
  GeoLean.Statistics.XiaoLearningChecks.separated_top_intervals_preserve_order

alias brf_thickness_uncertainty :=
  GeoLean.Statistics.XiaoLearningDerivations.brf_thickness_uncertainty

end GeoLean.Geophysics.WellTopPicks
