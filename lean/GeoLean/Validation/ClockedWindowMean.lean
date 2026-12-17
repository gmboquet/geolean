import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Integrate piecewise constant bounds on a window with a single,
constant clock offset. Each slab overlap is affine between clock offsets
at which either endpoint of the window crosses a slab edge. -/

namespace GeoLean.Validation.ClockedWindowMean

open scoped BigOperators

def interpolate (left right fraction : ℝ) : ℝ :=
  (1 - fraction) * left + fraction * right

def overlap (start stop first last offset : ℝ) : ℝ :=
  max 0 (min last (stop + offset) - max first (start + offset))

/-- The zeroes of the four positive parts are the clock breakpoints. -/
theorem overlap_eq_positive_parts {start stop first last offset : ℝ}
    (window : start ≤ stop) (slab : first ≤ last) :
    overlap start stop first last offset =
      max 0 (stop + offset - first) - max 0 (stop + offset - last) -
        max 0 (start + offset - first) + max 0 (start + offset - last) := by
  unfold overlap
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- A closed offset cell can have a breakpoint at either end. -/
theorem positive_part_affine {shift left right fraction : ℝ}
    (fractionLow : 0 ≤ fraction) (fractionHigh : fraction ≤ 1)
    (ordered : left ≤ right) (noInteriorZero : shift + right ≤ 0 ∨ 0 ≤ shift + left) :
    max 0 (shift + interpolate left right fraction) =
      interpolate (max 0 (shift + left)) (max 0 (shift + right)) fraction := by
  have insideLow : left ≤ interpolate left right fraction := by
    unfold interpolate
    nlinarith only [mul_nonneg fractionLow (sub_nonneg.mpr ordered)]
  have insideHigh : interpolate left right fraction ≤ right := by
    unfold interpolate
    nlinarith only [mul_nonneg (sub_nonneg.mpr fractionHigh) (sub_nonneg.mpr ordered)]
  rcases noInteriorZero with notPositive | notNegative
  · have interpolated : shift + interpolate left right fraction ≤ 0 := by
      linarith only [insideHigh, notPositive]
    have leftBound : shift + left ≤ 0 := by linarith only [ordered, notPositive]
    simp [max_eq_left interpolated, max_eq_left leftBound, max_eq_left notPositive, interpolate]
  · have interpolated : 0 ≤ shift + interpolate left right fraction := by
      linarith only [insideLow, notNegative]
    have rightBound : 0 ≤ shift + right := by linarith only [ordered, notNegative]
    simp only [max_eq_right interpolated, max_eq_right notNegative, max_eq_right rightBound]
    unfold interpolate
    ring

theorem overlap_affine {start stop first last left right fraction : ℝ}
    (window : start ≤ stop) (slab : first ≤ last) (ordered : left ≤ right)
    (fractionLow : 0 ≤ fraction) (fractionHigh : fraction ≤ 1)
    (stopFirst : stop - first + right ≤ 0 ∨ 0 ≤ stop - first + left)
    (stopLast : stop - last + right ≤ 0 ∨ 0 ≤ stop - last + left)
    (startFirst : start - first + right ≤ 0 ∨ 0 ≤ start - first + left)
    (startLast : start - last + right ≤ 0 ∨ 0 ≤ start - last + left) :
    overlap start stop first last (interpolate left right fraction) =
      interpolate (overlap start stop first last left) (overlap start stop first last right) fraction := by
  simp only [overlap_eq_positive_parts window slab]
  have rearrange (endpoint boundary offset : ℝ) :
      endpoint + offset - boundary = endpoint - boundary + offset := by ring
  simp only [rearrange]
  rw [positive_part_affine fractionLow fractionHigh ordered stopFirst,
      positive_part_affine fractionLow fractionHigh ordered stopLast,
      positive_part_affine fractionLow fractionHigh ordered startFirst,
      positive_part_affine fractionLow fractionHigh ordered startLast]
  unfold interpolate
  ring

/-- The same offset is used for all weighted slabs. Weights may be signed. -/
theorem weighted_cell_between_endpoints {ι : Type*} (slabs : Finset ι)
    (weight atOffset atLeft atRight : ι → ℝ) {fraction totalLow totalHigh : ℝ}
    (fractionLow : 0 ≤ fraction) (fractionHigh : fraction ≤ 1)
    (slabAffine : ∀ i ∈ slabs, atOffset i = interpolate (atLeft i) (atRight i) fraction)
    (lowLeft : totalLow ≤ ∑ i ∈ slabs, weight i * atLeft i)
    (lowRight : totalLow ≤ ∑ i ∈ slabs, weight i * atRight i)
    (highLeft : (∑ i ∈ slabs, weight i * atLeft i) ≤ totalHigh)
    (highRight : (∑ i ∈ slabs, weight i * atRight i) ≤ totalHigh) :
    totalLow ≤ (∑ i ∈ slabs, weight i * atOffset i) ∧
      (∑ i ∈ slabs, weight i * atOffset i) ≤ totalHigh := by
  have affineSum :
      (∑ i ∈ slabs, weight i * atOffset i) =
        interpolate (∑ i ∈ slabs, weight i * atLeft i) (∑ i ∈ slabs, weight i * atRight i) fraction := by
    unfold interpolate
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i member
    rw [slabAffine i member]
    unfold interpolate
    ring
  rw [affineSum]
  unfold interpolate
  have leftNonnegative := sub_nonneg.mpr fractionHigh
  constructor
  · nlinarith only [mul_nonneg leftNonnegative (sub_nonneg.mpr lowLeft),
      mul_nonneg fractionLow (sub_nonneg.mpr lowRight)]
  · nlinarith only [mul_nonneg leftNonnegative (sub_nonneg.mpr highLeft),
      mul_nonneg fractionLow (sub_nonneg.mpr highRight)]

end GeoLean.Validation.ClockedWindowMean
