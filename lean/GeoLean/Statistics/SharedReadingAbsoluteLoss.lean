import GeoLean.Numerics.ClippedIntegralBudget
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Paired absolute-loss differences under a shared reading

All predictions in a sum use the same uncertain scalar reading. The
absolute-loss differences are affine wherever no prediction lies in the
open interval. A finite set containing the observation endpoints and all
in-range predictions therefore contains the exact extrema.
-/

namespace GeoLean.Statistics.SharedReadingAbsoluteLoss

open Set
open scoped BigOperators

def interpolate (left right fraction : ℝ) : ℝ :=
  (1 - fraction) * left + fraction * right

def pairedAbsoluteLossDifference {ι : Type*} (samples : Finset ι)
    (old new weight : ι → ℝ) (reading : ℝ) : ℝ :=
  ∑ i ∈ samples, weight i * (|old i - reading| - |new i - reading|)

/-- A prediction at either endpoint also gives an affine branch over the
closed interval. The reading remains common to both losses. -/
theorem absolute_loss_affine {prediction left right fraction : ℝ}
    (ordered : left ≤ right) (fractionLow : 0 ≤ fraction) (fractionHigh : fraction ≤ 1)
    (noInteriorPrediction : prediction ≤ left ∨ right ≤ prediction) :
    |prediction - interpolate left right fraction| =
      interpolate |prediction - left| |prediction - right| fraction := by
  have readingBounds :=
    GeoLean.Numerics.ClippedIntegralBudget.affine_interpolant_bounds
      (x := left) (y := right) fractionLow fractionHigh
  rw [min_eq_left ordered, max_eq_right ordered] at readingBounds
  change left ≤ interpolate left right fraction ∧
    interpolate left right fraction ≤ right at readingBounds
  rcases noInteriorPrediction with below | above
  · rw [abs_of_nonpos (sub_nonpos.mpr (below.trans readingBounds.1)),
        abs_of_nonpos (sub_nonpos.mpr below), abs_of_nonpos (sub_nonpos.mpr (below.trans ordered))]
    unfold interpolate
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (readingBounds.2.trans above)),
        abs_of_nonneg (sub_nonneg.mpr (ordered.trans above)), abs_of_nonneg (sub_nonneg.mpr above)]
    unfold interpolate
    ring

/-- The same affine coordinate applies to every error and both arms.
Repeated prediction values and signed fixed weights are admitted. -/
theorem paired_loss_affine {ι : Type*} (samples : Finset ι) (old new weight : ι → ℝ)
    {left right fraction : ℝ} (ordered : left ≤ right) (fractionLow : 0 ≤ fraction)
    (fractionHigh : fraction ≤ 1)
    (oldSide : ∀ i ∈ samples, old i ≤ left ∨ right ≤ old i)
    (newSide : ∀ i ∈ samples, new i ≤ left ∨ right ≤ new i) :
    pairedAbsoluteLossDifference samples old new weight (interpolate left right fraction) =
      interpolate (pairedAbsoluteLossDifference samples old new weight left)
        (pairedAbsoluteLossDifference samples old new weight right) fraction := by
  unfold pairedAbsoluteLossDifference
  calc
    _ = ∑ i ∈ samples,
        ((1 - fraction) * (weight i * (|old i - left| - |new i - left|)) +
          fraction * (weight i * (|old i - right| - |new i - right|))) := by
      apply Finset.sum_congr rfl
      intro i member
      rw [absolute_loss_affine ordered fractionLow fractionHigh (oldSide i member),
          absolute_loss_affine ordered fractionLow fractionHigh (newSide i member)]
      unfold interpolate
      ring
    _ = _ := by simp only [interpolate, Finset.sum_add_distrib, Finset.mul_sum]

theorem paired_loss_between_endpoints {ι : Type*} (samples : Finset ι)
    (old new weight : ι → ℝ) {left right reading : ℝ}
    (readingLow : left ≤ reading) (readingHigh : reading ≤ right)
    (oldSide : ∀ i ∈ samples, old i ≤ left ∨ right ≤ old i)
    (newSide : ∀ i ∈ samples, new i ≤ left ∨ right ≤ new i) :
    let score := pairedAbsoluteLossDifference samples old new weight
    min (score left) (score right) ≤ score reading ∧
      score reading ≤ max (score left) (score right) := by
  let score := pairedAbsoluteLossDifference samples old new weight
  change min (score left) (score right) ≤ score reading ∧
    score reading ≤ max (score left) (score right)
  by_cases same : left = right
  · have sameReading : reading = left := le_antisymm (readingHigh.trans_eq same.symm) readingLow
    simp [← same, sameReading]
  have ordered : left ≤ right := readingLow.trans readingHigh
  have positive : 0 < right - left := sub_pos.mpr (lt_of_le_of_ne ordered same)
  let fraction := (reading - left) / (right - left)
  have low : 0 ≤ fraction := div_nonneg (sub_nonneg.mpr readingLow) positive.le
  have high : fraction ≤ 1 := by
    apply (div_le_iff₀ positive).2
    linarith only [readingHigh]
  have reconstruction : interpolate left right fraction = reading := by
    dsimp [interpolate, fraction]
    field_simp [positive.ne'] <;> ring
  have affine := paired_loss_affine samples old new weight ordered low high oldSide newSide
  change score (interpolate left right fraction) =
    interpolate (score left) (score right) fraction at affine
  rw [reconstruction] at affine
  rw [affine]
  exact GeoLean.Numerics.ClippedIntegralBudget.affine_interpolant_bounds low high

/-- A finite candidate roster lets us use the immediately surrounding
members of the roster, without assuming the actual reading is a member. -/
theorem breakpoint_neighbours (candidates : Finset ℝ) {lower upper reading : ℝ}
    (lowerMember : lower ∈ candidates) (upperMember : upper ∈ candidates)
    (readingLow : lower ≤ reading) (readingHigh : reading ≤ upper) :
    ∃ left ∈ candidates, ∃ right ∈ candidates,
      lower ≤ left ∧ left ≤ reading ∧ reading ≤ right ∧ right ≤ upper ∧
      ∀ point ∈ candidates, point ≤ left ∨ right ≤ point := by
  classical
  let below := candidates.filter (fun point => point ≤ reading)
  let above := candidates.filter (fun point => reading ≤ point)
  have lowerBelow : lower ∈ below := Finset.mem_filter.mpr ⟨lowerMember, readingLow⟩
  have upperAbove : upper ∈ above := Finset.mem_filter.mpr ⟨upperMember, readingHigh⟩
  let left := below.max' ⟨lower, lowerBelow⟩
  let right := above.min' ⟨upper, upperAbove⟩
  have leftIn : left ∈ below := Finset.max'_mem _ _
  have rightIn : right ∈ above := Finset.min'_mem _ _
  have l := Finset.mem_filter.mp leftIn
  have r := Finset.mem_filter.mp rightIn
  refine ⟨left, l.1, right, r.1, Finset.le_max' below lower lowerBelow, l.2, r.2,
    Finset.min'_le above upper upperAbove, ?_⟩
  intro point member
  rcases le_total point reading with before | after
  · exact Or.inl (Finset.le_max' below point (Finset.mem_filter.mpr ⟨member, before⟩))
  · exact Or.inr (Finset.min'_le above point (Finset.mem_filter.mpr ⟨member, after⟩))

/-- The finite candidate roster contains readings attaining both global
extrema on the closed admissible range. No trend or distinctness
condition is imposed on the pairs. -/
theorem finite_candidates_attain_extrema {ι : Type*} (samples : Finset ι)
    (old new weight : ι → ℝ) (candidates : Finset ℝ) {lower upper : ℝ}
    (lowerMember : lower ∈ candidates) (upperMember : upper ∈ candidates)
    (allInside : ∀ point ∈ candidates, point ∈ Icc lower upper)
    (oldIncluded : ∀ i ∈ samples, old i ∈ Icc lower upper → old i ∈ candidates)
    (newIncluded : ∀ i ∈ samples, new i ∈ Icc lower upper → new i ∈ candidates) :
    let score := pairedAbsoluteLossDifference samples old new weight
    ∃ bestLow ∈ candidates, ∃ bestHigh ∈ candidates,
      bestLow ∈ Icc lower upper ∧ bestHigh ∈ Icc lower upper ∧
        ∀ reading ∈ Icc lower upper, score bestLow ≤ score reading ∧ score reading ≤ score bestHigh := by
  let score := pairedAbsoluteLossDifference samples old new weight
  change ∃ bestLow ∈ candidates, ∃ bestHigh ∈ candidates,
    bestLow ∈ Icc lower upper ∧ bestHigh ∈ Icc lower upper ∧
      ∀ reading ∈ Icc lower upper, score bestLow ≤ score reading ∧ score reading ≤ score bestHigh
  classical
  let values := candidates.image score
  have nonempty : values.Nonempty := ⟨score lower, Finset.mem_image.mpr ⟨lower, lowerMember, rfl⟩⟩
  obtain ⟨bestLow, lowMember, lowScore⟩ := Finset.mem_image.mp (Finset.min'_mem values nonempty)
  obtain ⟨bestHigh, highMember, highScore⟩ := Finset.mem_image.mp (Finset.max'_mem values nonempty)
  have lowerThan (point : ℝ) (member : point ∈ candidates) : score bestLow ≤ score point := by
    rw [lowScore]
    exact Finset.min'_le values _ (Finset.mem_image.mpr ⟨point, member, rfl⟩)
  have higherThan (point : ℝ) (member : point ∈ candidates) : score point ≤ score bestHigh := by
    rw [highScore]
    exact Finset.le_max' values _ (Finset.mem_image.mpr ⟨point, member, rfl⟩)
  refine ⟨bestLow, lowMember, bestHigh, highMember, allInside bestLow lowMember, allInside bestHigh highMember, ?_⟩
  intro reading readingIn
  obtain ⟨left, leftIn, right, rightIn, lowerLeft, leftReading, readingRight, rightUpper, noInterior⟩ :=
    breakpoint_neighbours candidates lowerMember upperMember readingIn.1 readingIn.2
  have sides (prediction : ℝ) (includePrediction : prediction ∈ Icc lower upper → prediction ∈ candidates) :
      prediction ≤ left ∨ right ≤ prediction := by
    by_cases included : prediction ∈ Icc lower upper
    · exact noInterior prediction (includePrediction included)
    · by_cases small : prediction ≤ left
      · exact Or.inl small
      · have beyond : upper < prediction := by
          by_contra! within
          exact included ⟨lowerLeft.trans (le_of_lt (lt_of_not_ge small)), within⟩
        exact Or.inr (rightUpper.trans beyond.le)
  have localBounds := paired_loss_between_endpoints samples old new weight leftReading readingRight
    (fun i member => sides (old i) (oldIncluded i member))
    (fun i member => sides (new i) (newIncluded i member))
  exact ⟨(le_min (lowerThan left leftIn) (lowerThan right rightIn)).trans localBounds.1,
    localBounds.2.trans (max_le (higherThan left leftIn) (higherThan right rightIn))⟩

end GeoLean.Statistics.SharedReadingAbsoluteLoss
