import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional enclosures for Cartesian layer coordinates and material volumes. -/

namespace GeoLean.Numerics.LayeredMaterialBounds

open scoped BigOperators

/-- The forward recurrence preserves every compatible interface value. -/
theorem lower_step {left right lowerLeft lowerRight thickness : ℝ}
    (previous : lowerLeft ≤ left) (band : lowerRight ≤ right)
    (gap : thickness ≤ right - left) :
    max lowerRight (lowerLeft + thickness) ≤ right :=
  max_le band (by linarith only [previous, gap])

/-- The backward recurrence preserves every compatible interface value. -/
theorem upper_step {left right upperLeft upperRight thickness : ℝ}
    (following : right ≤ upperRight) (band : left ≤ upperLeft)
    (gap : thickness ≤ right - left) :
    left ≤ min upperLeft (upperRight - thickness) :=
  le_min band (by linarith only [following, gap])

/-- When the forward endpoints respect the original upper bands, they witness
the full sequence of original bands and adjacent separations. -/
theorem forward_feasible (n : ℕ) (lower upper minimum forward : ℕ → ℝ)
    (first : forward 0 = lower 0)
    (step : ∀ i < n, forward (i + 1) = max (lower (i + 1)) (forward i + minimum i))
    (below : ∀ i ≤ n, forward i ≤ upper i) :
    (∀ i ≤ n, lower i ≤ forward i ∧ forward i ≤ upper i) ∧
      ∀ i < n, minimum i ≤ forward (i + 1) - forward i := by
  constructor
  · intro i hi
    refine ⟨?_, below i hi⟩
    cases i with
    | zero => rw [first]
    | succ i =>
      rw [step i (Nat.lt_of_succ_le hi)]
      exact le_max_left _ _
  · intro i hi
    rw [step i hi]
    have bound := le_max_right (lower (i + 1)) (forward i + minimum i)
    linarith only [bound]

/-- Subtract native coordinates before applying the common length scale. -/
theorem common_origin_cancels (offset scale left right : ℝ) :
    (offset + scale * right) - (offset + scale * left) = scale * (right - left) := by
  ring

/-- Bands on two shared interfaces and their minimum separation bound thickness. -/
theorem thickness_bounds {left right lowerLeft upperLeft lowerRight upperRight minimum : ℝ}
    (leftBand : lowerLeft ≤ left ∧ left ≤ upperLeft)
    (rightBand : lowerRight ≤ right ∧ right ≤ upperRight) (gap : minimum ≤ right - left) :
    max minimum (lowerRight - upperLeft) ≤ right - left ∧ right - left ≤ upperRight - lowerLeft := by
  exact ⟨max_le gap (by linarith only [rightBand.1, leftBand.2]),
    by linarith only [leftBand.1, rightBand.2]⟩

/-- A common cross-section makes exact region volumes telescope across the stack. -/
theorem stack_volume (n : ℕ) (area : ℝ) (z : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, area * (z (i + 1) - z i)) = area * (z n - z 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Given bounds on the other fractions, the unit sum gives complementary
lower and upper bounds on this fraction. -/
theorem normalized_fraction_bounds
    {fraction others lower upper otherLower otherUpper : ℝ}
    (band : lower ≤ fraction ∧ fraction ≤ upper)
    (otherBand : otherLower ≤ others ∧ others ≤ otherUpper)
    (total : fraction + others = 1) :
    max lower (1 - otherUpper) ≤ fraction ∧ fraction ≤ min upper (1 - otherLower) := by
  exact ⟨max_le band.1 (by linarith only [total, otherBand.2]),
    le_min band.2 (by linarith only [total, otherBand.1])⟩

/-- Volume and fraction bounds hold even for dependent realizations. -/
theorem constituent_volume_bounds
    {volume volumeLower volumeUpper fraction fractionLower fractionUpper : ℝ}
    (v : volumeLower ≤ volume ∧ volume ≤ volumeUpper)
    (f : fractionLower ≤ fraction ∧ fraction ≤ fractionUpper)
    (volumeNonnegative : 0 ≤ volumeLower) (fractionNonnegative : 0 ≤ fractionLower) :
    volumeLower * fractionLower ≤ volume * fraction ∧
      volume * fraction ≤ volumeUpper * fractionUpper :=
  ⟨mul_le_mul v.1 f.1 fractionNonnegative (volumeNonnegative.trans v.1),
    mul_le_mul v.2 f.2 (fractionNonnegative.trans f.1) (volumeNonnegative.trans (v.1.trans v.2))⟩

end GeoLean.Numerics.LayeredMaterialBounds
