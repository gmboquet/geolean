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
