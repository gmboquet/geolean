import GeoLean.Statistics.SharedReadingAbsoluteLoss

/-! Exact common-reading simultaneous gains through two successive changes.
An absolute-loss gain is affine between forecast knots. The lower of two
affine gains has its minimum at an endpoint and can have its maximum at
their crossing. -/

namespace GeoLean.Statistics.SuccessiveAbsoluteLoss

open GeoLean.Statistics.SharedReadingAbsoluteLoss (interpolate absolute_loss_affine)
open GeoLean.Numerics.ClippedIntegralBudget (affine_interpolant_bounds)

noncomputable def gain (older newer reading : ℝ) : ℝ :=
  |older - reading| - |newer - reading|

/-- Either adjacent gain uses the same affine reading coordinate. -/
theorem gain_affine {older newer left right weight : ℝ}
    (ordered : left ≤ right) (weightLow : 0 ≤ weight) (weightHigh : weight ≤ 1)
    (olderSide : older ≤ left ∨ right ≤ older)
    (newerSide : newer ≤ left ∨ right ≤ newer) :
    gain older newer (interpolate left right weight) =
      interpolate (gain older newer left) (gain older newer right) weight := by
  unfold gain
  rw [absolute_loss_affine ordered weightLow weightHigh olderSide,
    absolute_loss_affine ordered weightLow weightHigh newerSide]
  unfold interpolate
  ring

private theorem affine_upper_on_subsegment {x y a b t : ℝ}
    (before : a ≤ t) (after : t ≤ b) :
    interpolate x y t ≤ max (interpolate x y a) (interpolate x y b) := by
  by_cases increasing : x ≤ y
  · have slope := mul_nonneg (sub_nonneg.mpr after) (sub_nonneg.mpr increasing)
    have upper : interpolate x y t ≤ interpolate x y b := by
      unfold interpolate
      nlinarith only [slope]
    exact upper.trans (le_max_right _ _)
  · have decreasing : y ≤ x := (lt_of_not_ge increasing).le
    have slope := mul_nonneg (sub_nonneg.mpr before) (sub_nonneg.mpr decreasing)
    have upper : interpolate x y t ≤ interpolate x y a := by
      unfold interpolate
      nlinarith only [slope]
    exact upper.trans (le_max_left _ _)

/-- The lower envelope of two affine gains never goes below both endpoint
minima, including in segments where the gains cross. -/
theorem affine_min_lower {a₀ a₁ b₀ b₁ t : ℝ} (low : 0 ≤ t) (high : t ≤ 1) :
    min (min a₀ b₀) (min a₁ b₁) ≤ min (interpolate a₀ a₁ t) (interpolate b₀ b₁ t) := by
  have firstBounds := (affine_interpolant_bounds (x := a₀) (y := a₁) low high).1
  have secondBounds := (affine_interpolant_bounds (x := b₀) (y := b₁) low high).1
  exact le_min
    ((le_min ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _))).trans firstBounds)
    ((le_min ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))).trans secondBounds)

/-- One branch active at both subsegment endpoints bounds the maximum of
the lower envelope on that subsegment. -/
theorem affine_min_upper_same_branch {a₀ a₁ b₀ b₁ left right t : ℝ}
    (low : left ≤ t) (high : t ≤ right)
    (sameBranch :
      (interpolate a₀ a₁ left ≤ interpolate b₀ b₁ left ∧
        interpolate a₀ a₁ right ≤ interpolate b₀ b₁ right) ∨
      (interpolate b₀ b₁ left ≤ interpolate a₀ a₁ left ∧
        interpolate b₀ b₁ right ≤ interpolate a₀ a₁ right)) :
    min (interpolate a₀ a₁ t) (interpolate b₀ b₁ t) ≤
      max (min (interpolate a₀ a₁ left) (interpolate b₀ b₁ left))
        (min (interpolate a₀ a₁ right) (interpolate b₀ b₁ right)) := by
  rcases sameBranch with ⟨leftBranch, rightBranch⟩ | ⟨leftBranch, rightBranch⟩
  · rw [min_eq_left leftBranch, min_eq_left rightBranch]
    exact (min_le_left _ _).trans (affine_upper_on_subsegment low high)
  · rw [min_eq_right leftBranch, min_eq_right rightBranch]
    exact (min_le_right _ _).trans (affine_upper_on_subsegment low high)

/-- If the affine gains tie at an intermediate coordinate, the endpoint
values and that tie suffice for the maximum over the entire segment. -/
theorem affine_min_upper_at_crossing {a₀ a₁ b₀ b₁ s t : ℝ}
    (low : 0 ≤ t) (high : t ≤ 1) (tie : interpolate a₀ a₁ s = interpolate b₀ b₁ s) :
    min (interpolate a₀ a₁ t) (interpolate b₀ b₁ t) ≤
      max (max (min a₀ b₀) (min a₁ b₁)) (interpolate a₀ a₁ s) := by
  rcases le_total t s with left | right
  · have same :
        (interpolate a₀ a₁ 0 ≤ interpolate b₀ b₁ 0 ∧
          interpolate a₀ a₁ s ≤ interpolate b₀ b₁ s) ∨
        (interpolate b₀ b₁ 0 ≤ interpolate a₀ a₁ 0 ∧
          interpolate b₀ b₁ s ≤ interpolate a₀ a₁ s) := by
      rcases le_total (interpolate a₀ a₁ 0) (interpolate b₀ b₁ 0) with first | second
      · exact Or.inl ⟨first, tie.le⟩
      · exact Or.inr ⟨second, tie.ge⟩
    have localBound := affine_min_upper_same_branch low left same
    rw [min_eq_left tie.le] at localBound
    simp only [interpolate, sub_zero, one_mul, zero_mul, add_zero] at localBound
    exact localBound.trans (max_le
      ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _))
  · have same :
        (interpolate a₀ a₁ s ≤ interpolate b₀ b₁ s ∧
          interpolate a₀ a₁ 1 ≤ interpolate b₀ b₁ 1) ∨
        (interpolate b₀ b₁ s ≤ interpolate a₀ a₁ s ∧
          interpolate b₀ b₁ 1 ≤ interpolate a₀ a₁ 1) := by
      rcases le_total (interpolate a₀ a₁ 1) (interpolate b₀ b₁ 1) with first | second
      · exact Or.inl ⟨tie.le, first⟩
      · exact Or.inr ⟨tie.ge, second⟩
    have localBound := affine_min_upper_same_branch right high same
    rw [min_eq_left tie.le] at localBound
    simp only [interpolate, sub_self, zero_mul, one_mul, zero_add] at localBound
    exact localBound.trans (max_le (le_max_right _ _)
      ((le_max_right _ _).trans (le_max_left _ _)))

/-- Opposite endpoint signs put the exact crossing strictly inside.
The same formula applies in either orientation. -/
theorem opposite_signs_crossing {a₀ a₁ b₀ b₁ : ℝ}
    (opposite : (a₀ < b₀ ∧ b₁ < a₁) ∨ (b₀ < a₀ ∧ a₁ < b₁)) :
    let fraction := (a₀ - b₀) / ((a₀ - b₀) - (a₁ - b₁))
    (0 < fraction ∧ fraction < 1) ∧ interpolate a₀ a₁ fraction = interpolate b₀ b₁ fraction := by
  let gapLeft := a₀ - b₀
  let gapRight := a₁ - b₁
  let fraction := gapLeft / (gapLeft - gapRight)
  change (0 < fraction ∧ fraction < 1) ∧ interpolate a₀ a₁ fraction = interpolate b₀ b₁ fraction
  have inside : (0 < fraction ∧ fraction < 1) ∧ gapLeft - gapRight ≠ 0 := by
    rcases opposite with ⟨leftNegative, rightPositive⟩ | ⟨leftPositive, rightNegative⟩
    · have leftSign : gapLeft < 0 := sub_neg.mpr leftNegative
      have rightSign : 0 < gapRight := sub_pos.mpr rightPositive
      have denominator : gapLeft - gapRight < 0 := by linarith only [leftSign, rightSign]
      refine ⟨⟨div_pos_of_neg_of_neg leftSign denominator, ?_⟩, denominator.ne⟩
      exact (div_lt_iff_of_neg denominator).2 (by linarith only [rightSign])
    · have leftSign : 0 < gapLeft := sub_pos.mpr leftPositive
      have rightSign : gapRight < 0 := sub_neg.mpr rightNegative
      have denominator : 0 < gapLeft - gapRight := by linarith only [leftSign, rightSign]
      refine ⟨⟨div_pos leftSign denominator, ?_⟩, denominator.ne'⟩
      exact (div_lt_iff₀ denominator).2 (by linarith only [rightSign])
  refine ⟨inside.1, ?_⟩
  have product : fraction * (gapLeft - gapRight) = gapLeft := div_mul_cancel₀ _ inside.2
  dsimp [gapLeft, gapRight] at product
  unfold interpolate
  linear_combination -product

end GeoLean.Statistics.SuccessiveAbsoluteLoss
