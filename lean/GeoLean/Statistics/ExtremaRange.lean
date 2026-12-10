import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Reconstructing ordered extrema from a range

A corrected endpoint and a corrected range determine both extrema.
Independent endpoint transformations require an additional cross-order
condition even when each transformation is monotone.
-/

namespace GeoLean.Statistics.ExtremaRange

def fromLower (lower width : ℝ) : ℝ × ℝ := (lower, lower + width)

def fromUpper (upper width : ℝ) : ℝ × ℝ := (upper - width, upper)

theorem fromLower_range (lower width : ℝ) :
    (fromLower lower width).2 - (fromLower lower width).1 = width := by
  simp [fromLower]

theorem fromUpper_range (upper width : ℝ) :
    (fromUpper upper width).2 - (fromUpper upper width).1 = width := by
  simp [fromUpper]

theorem fromLower_ordered_iff (lower width : ℝ) :
    (fromLower lower width).1 ≤ (fromLower lower width).2 ↔ 0 ≤ width := by
  rw [← sub_nonneg, fromLower_range]

theorem fromUpper_ordered_iff (upper width : ℝ) :
    (fromUpper upper width).1 ≤ (fromUpper upper width).2 ↔ 0 ≤ width := by
  rw [← sub_nonneg, fromUpper_range]

theorem separate_maps_preserve_order_iff {lowerMap upperMap : ℝ → ℝ}
    (hupper : Monotone upperMap) :
    (∀ low high : ℝ, low ≤ high → lowerMap low ≤ upperMap high) ↔
      ∀ temp : ℝ, lowerMap temp ≤ upperMap temp := by
  exact ⟨fun h temp => h temp temp le_rfl, fun h low _ hle => (h low).trans (hupper hle)⟩

theorem affine_range (lower upper scale origin : ℝ) :
    (origin + scale * upper) - (origin + scale * lower) = scale * (upper - lower) := by
  rw [mul_sub]
  linarith

theorem affine_order_iff (lower upper scale origin : ℝ) (hscale : 0 < scale) :
    origin + scale * lower ≤ origin + scale * upper ↔ lower ≤ upper := by
  rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hscale]

theorem corrected_range_eq (lower upper adjustedLower adjustedUpper : ℝ) :
    adjustedUpper - adjustedLower =
      (upper - lower) + (adjustedUpper - upper) - (adjustedLower - lower) := by
  linarith

theorem separate_inverts_iff (lower upper adjustedLower adjustedUpper : ℝ) :
    adjustedUpper < adjustedLower ↔
      upper - lower < (adjustedLower - lower) - (adjustedUpper - upper) := by
  rw [← sub_neg, corrected_range_eq]
  constructor <;> intro h <;> linarith

end GeoLean.Statistics.ExtremaRange
