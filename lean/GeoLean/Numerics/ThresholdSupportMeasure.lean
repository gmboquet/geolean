import Mathlib.Tactic

/-!
# Measure enclosed by threshold-class depth budgets

On a unit measure support the fraction above the threshold is `wet`.
A split integral bounded by per-class ranges yields these inequalities for
`mean`. The theorems below formalize their interval reduction independently
of how any observation or model establishes the split integral.
-/

namespace GeoLean.Numerics.ThresholdSupportMeasure

/-- A lower bound on the mean implies a lower bound on the wet fraction. -/
theorem wetFractionLower (wet threshold upper mean meanLo : ℝ)
    (hWet : 0 ≤ wet) (hDen : threshold < upper) (hMean : meanLo ≤ mean)
    (hSplit : mean ≤ threshold * (1 - wet) + upper * wet) :
    max 0 ((meanLo - threshold) / (upper - threshold)) ≤ wet := by
  apply max_le hWet
  apply (div_le_iff₀ (sub_pos.mpr hDen)).2
  nlinarith only [hMean, hSplit]

/-- An upper bound on the mean implies an upper bound on the wet fraction. -/
theorem wetFractionUpper (wet threshold lower mean meanHi : ℝ)
    (hWet : wet ≤ 1) (hDen : lower < threshold) (hMean : mean ≤ meanHi)
    (hSplit : lower * (1 - wet) + threshold * wet ≤ mean) :
    wet ≤ min 1 ((meanHi - lower) / (threshold - lower)) := by
  apply le_min hWet
  apply (le_div_iff₀ (sub_pos.mpr hDen)).2
  nlinarith only [hMean, hSplit]

/-- Known wet and unknown footprint cells enclose any allocation of unknown area. -/
theorem classifiedArea (knownWet unknown allocation area : ℝ)
    (hArea : 0 ≤ area) (hAllocation : 0 ≤ allocation) (hUnknown : allocation ≤ unknown) :
    knownWet * area ≤ (knownWet + allocation) * area ∧
      (knownWet + allocation) * area ≤ (knownWet + unknown) * area := by
  constructor
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hAllocation) hArea
  · exact mul_le_mul_of_nonneg_right (add_le_add_left hUnknown _) hArea

end GeoLean.Numerics.ThresholdSupportMeasure
