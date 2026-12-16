import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-! Positive area normalization of bounded quantities on volume supports. -/

namespace GeoLean.Numerics.VolumeFractionProjection

open scoped BigOperators

/-- Each piece contributes its volume times its mean fraction. The area
normalizes the summed quantity to an equivalent depth. Its relation to
a surveyed horizontal footprint belongs to the physical premises. -/
theorem area_normalized_inventory_band {ι : Type*}
    (pieces : Finset ι) (horizontalArea : ℝ)
    (volume fraction lower upper : ι → ℝ)
    (positiveArea : 0 < horizontalArea)
    (nonnegativeVolume : ∀ i ∈ pieces, 0 ≤ volume i)
    (bands : ∀ i ∈ pieces, lower i ≤ fraction i ∧ fraction i ≤ upper i) :
    (∑ i ∈ pieces, volume i * lower i) / horizontalArea ≤
      (∑ i ∈ pieces, volume i * fraction i) / horizontalArea ∧
    (∑ i ∈ pieces, volume i * fraction i) / horizontalArea ≤
      (∑ i ∈ pieces, volume i * upper i) / horizontalArea := by
  constructor
  · apply div_le_div_of_nonneg_right _ positiveArea.le
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (bands i hi).1 (nonnegativeVolume i hi))
  · apply div_le_div_of_nonneg_right _ positiveArea.le
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (bands i hi).2 (nonnegativeVolume i hi))

end GeoLean.Numerics.VolumeFractionProjection
