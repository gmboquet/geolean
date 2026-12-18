import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! A uniform error bound for tail integrals controls a threshold front when
the reference tail has a quantitative lower bound near its support edge. -/
namespace GeoLean.Numerics.SupportFrontTransfer

open Set Filter MeasureTheory
open scoped Interval Topology

/-- The uniform tail error is bounded by the whole-domain integrated absolute
error. Apply this to the transported density per unit coordinate, including
the transverse integration or geometry factor before taking the absolute value. -/
theorem uniform_tail_error_of_integrated_abs_error {a b x : ℝ} {reference computed : ℝ → ℝ}
    (ordered : a ≤ b) (inside : x ∈ Icc a b)
    (referenceIntegrable : IntervalIntegrable reference volume a b)
    (computedIntegrable : IntervalIntegrable computed volume a b) :
    |(∫ s in x..b, computed s) - (∫ s in x..b, reference s)| ≤
      ∫ s in a..b, |computed s - reference s| := by
  have subset : [[x, b]] ⊆ [[a, b]] := by
    rw [uIcc_of_le inside.2, uIcc_of_le ordered]
    exact Icc_subset_Icc_left inside.1
  rw [← intervalIntegral.integral_sub (computedIntegrable.mono_set subset)
    (referenceIntegrable.mono_set subset)]
  refine (intervalIntegral.abs_integral_le_integral_abs inside.2).trans ?_
  exact intervalIntegral.integral_mono_interval inside.1 inside.2 le_rfl
    (Eventually.of_forall fun s => abs_nonneg (computed s - reference s))
    (computedIntegrable.sub referenceIntegrable).abs

/-- The computed tail straddles the threshold strictly within the local
window when the threshold exceeds the positive error bound and the left
reference tail exceeds the threshold plus the negative error bound. -/
theorem threshold_endpoint_signs {reference computed : ℝ → ℝ} {front radius coefficient level under over : ℝ}
    {degree : ℕ} (radiusNonnegative : 0 ≤ radius)
    (referenceAtFront : reference front = 0)
    (referenceAtLeft : coefficient * radius ^ degree ≤ reference (front - radius))
    (close : ∀ s ∈ Icc (front - radius) front,
      -under ≤ computed s - reference s ∧ computed s - reference s ≤ over)
    (thresholdAboveError : over < level)
    (insideWindow : level + under < coefficient * radius ^ degree) :
    level < computed (front - radius) ∧ computed front < level := by
  have ordered : front - radius ≤ front := sub_le_self front radiusNonnegative
  have leftError := (close _ ⟨le_rfl, ordered⟩).1
  have rightError := (close _ ⟨ordered, le_rfl⟩).2
  constructor
  · linarith only [leftError, referenceAtLeft, insideWindow]
  · linarith only [rightError, referenceAtFront, thresholdAboveError]

/-- If only a monotone tail is available, a threshold plateau can have
several roots. Its first root is still uniquely defined. -/
theorem existsUnique_first_threshold {computed : ℝ → ℝ} {left right level : ℝ}
    (ordered : left ≤ right) (continuous : ContinuousOn computed (Icc left right))
    (leftSign : level ≤ computed left) (rightSign : computed right ≤ level) :
    ∃! x, IsLeast { s ∈ Icc left right | computed s = level } x := by
  have levelIn : level ∈ Icc (computed right) (computed left) := ⟨rightSign, leftSign⟩
  obtain ⟨x, member, hits⟩ := intermediate_value_Icc' ordered continuous levelIn
  have closed : IsClosed { s ∈ Icc left right | computed s = level } :=
    isClosed_Icc.isClosed_eq continuous continuousOn_const
  have subset : { s ∈ Icc left right | computed s = level } ⊆ Icc left right := fun _ h => h.1
  have compact := isCompact_Icc.of_isClosed_subset closed subset
  obtain ⟨first, least⟩ := compact.exists_isLeast ⟨x, member, hits⟩
  exact ⟨first, least, fun _ other => other.unique least⟩

/-- The first root of a continuous nonincreasing tail is also the first
position whose tail is at most the threshold. This selects the upstream
end when a plateau lies at that threshold. -/
theorem first_threshold_is_first_sublevel {computed : ℝ → ℝ} {left right level x : ℝ}
    (decreasing : AntitoneOn computed (Icc left right))
    (first : IsLeast { s ∈ Icc left right | computed s = level } x) :
    IsLeast { s ∈ Icc left right | computed s ≤ level } x := by
  have xInside : x ∈ Icc left right := first.1.1
  have xRoot : computed x = level := first.1.2
  refine ⟨⟨xInside, xRoot.le⟩, ?_⟩
  intro y hy
  by_contra! early
  have before : computed x ≤ computed y := decreasing hy.1 xInside early.le
  have afterLevel : level ≤ computed y := by simpa only [xRoot] using before
  have same : computed y = level := le_antisymm hy.2 afterLevel
  exact (not_le_of_gt early) (first.2 ⟨hy.1, same⟩)

/-- Pointwise ordered tails order their first sublevel positions on a
common domain, including when one of the tails has a threshold plateau. -/
theorem first_sublevel_mono_tail {domain : Set ℝ} {lower upper : ℝ → ℝ}
    {level firstLower firstUpper : ℝ}
    (ordered : ∀ x ∈ domain, lower x ≤ upper x)
    (lowerLeast : IsLeast { x ∈ domain | lower x ≤ level } firstLower)
    (upperLeast : IsLeast { x ∈ domain | upper x ≤ level } firstUpper) :
    firstLower ≤ firstUpper := by
  have inside : firstUpper ∈ domain := upperLeast.1.1
  exact lowerLeast.2 ⟨inside, (ordered _ inside).trans upperLeast.1.2⟩

/-- In the zero-error case, a strictly positive local mass floor makes
the reference front the least zero of the computed tail in the window. -/
theorem exact_first_zero {reference computed : ℝ → ℝ} {front radius coefficient : ℝ} {degree : ℕ}
    (radiusNonnegative : 0 ≤ radius) (coefficientPositive : 0 < coefficient)
    (referenceAtFront : reference front = 0)
    (referenceFloor : ∀ s ∈ Icc (front - radius) front, coefficient * (front - s) ^ degree ≤ reference s)
    (exactTail : ∀ s ∈ Icc (front - radius) front, computed s = reference s) :
    IsLeast { s ∈ Icc (front - radius) front | computed s = 0 } front := by
  have member : front ∈ Icc (front - radius) front := ⟨sub_le_self _ radiusNonnegative, le_rfl⟩
  refine ⟨⟨member, (exactTail front member).trans referenceAtFront⟩, ?_⟩
  intro y hy
  by_contra! early
  have positive : 0 < coefficient * (front - y) ^ degree :=
    mul_pos coefficientPositive (pow_pos (sub_pos.mpr early) degree)
  have massPositive := positive.trans_le (referenceFloor y hy.1)
  exact (ne_of_gt massPositive) ((exactTail y hy.1).symm.trans hy.2)

/-- A root of a nonincreasing tail cannot be outside strict threshold
signs. No strict monotonicity between the signs is required. -/
theorem threshold_root_in_window {domain : Set ℝ} {computed : ℝ → ℝ} {left right level x : ℝ}
    (decreasing : AntitoneOn computed domain) (root : computed x = level)
    (leftIn : left ∈ domain) (rightIn : right ∈ domain) (rootIn : x ∈ domain)
    (leftSign : level < computed left) (rightSign : computed right < level) :
    x ∈ Ioo left right := by
  refine ⟨lt_of_not_ge fun wrong => ?_, lt_of_not_ge fun wrong => ?_⟩
  · have compare := decreasing rootIn leftIn wrong
    linarith only [compare, root, leftSign]
  · have compare := decreasing rightIn rootIn wrong
    linarith only [compare, root, rightSign]

/-- At a root, compare the two evaluated tail masses before dividing by
the positive reference coefficient. The bound applies to each plateau root. -/
theorem threshold_distance_pow_upper {reference computed : ℝ → ℝ}
    {front radius coefficient level under x : ℝ} {degree : ℕ}
    (coefficientPositive : 0 < coefficient) (inside : x ∈ Icc (front - radius) front)
    (referenceFloor : ∀ s ∈ Icc (front - radius) front, coefficient * (front - s) ^ degree ≤ reference s)
    (close : -under ≤ computed x - reference x)
    (root : computed x = level) :
    (front - x) ^ degree ≤ (level + under) / coefficient := by
  have pointFloor := referenceFloor x inside
  apply (le_div_iff₀ coefficientPositive).2
  rw [mul_comm _ coefficient]
  linarith only [pointFloor, close, root]

/-- An independent local upper envelope supplies the other side of the
distance enclosure. This side requires its own positive coefficient. -/
theorem threshold_distance_pow_lower {reference computed : ℝ → ℝ}
    {front radius coefficient level over x : ℝ} {degree : ℕ}
    (coefficientPositive : 0 < coefficient) (inside : x ∈ Icc (front - radius) front)
    (referenceCeiling : ∀ s ∈ Icc (front - radius) front, reference s ≤ coefficient * (front - s) ^ degree)
    (close : computed x - reference x ≤ over)
    (root : computed x = level) :
    (level - over) / coefficient ≤ (front - x) ^ degree := by
  have pointCeiling := referenceCeiling x inside
  apply (div_le_iff₀ coefficientPositive).2
  rw [mul_comm _ coefficient]
  linarith only [pointCeiling, close, root]

/-- Conditional convergence transfer. The shrinking budget may be the
normalized sum of the threshold and the certified uniform tail error.
The numerical evolution must supply that vanishing budget independently. -/
theorem tendsto_front_of_vanishing_power_bound {position budget : ℕ → ℝ} {front : ℝ} {degree : ℕ}
    (budgetVanishes : Tendsto budget atTop (𝓝 0)) (degreePositive : degree ≠ 0)
    (enclosed : ∀ᶠ n in atTop, position n ≤ front ∧ (front - position n) ^ degree ≤ budget n) :
    Tendsto position atTop (𝓝 front) := by
  apply Metric.tendsto_atTop.mpr
  intro tolerance tolerancePositive
  obtain ⟨N, enclosedFrom⟩ := eventually_atTop.mp enclosed
  obtain ⟨M, smallFrom⟩ := Metric.tendsto_atTop.mp budgetVanishes
    (tolerance ^ degree) (pow_pos tolerancePositive degree)
  refine ⟨max N M, fun n hn => ?_⟩
  obtain ⟨before, distanceBound⟩ := enclosedFrom n ((le_max_left N M).trans hn)
  have small := smallFrom n ((le_max_right N M).trans hn)
  rw [Real.dist_eq, sub_zero] at small
  have smallBudget := (le_abs_self (budget n)).trans_lt small
  have close : front - position n < tolerance := by
    by_contra! far
    exact (not_lt_of_ge (pow_le_pow_left₀ tolerancePositive.le far degree))
      (distanceBound.trans_lt smallBudget)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr before)]
  linarith

/-- The exact difference between a numerical affine chord and a convex
reference lies between the endpoint discrepancies, with a one-sided
curvature addition. Concavity after subtracting a quadratic certifies the
curvature cap even when the reference has no classical second derivative
at an endpoint. -/
theorem affine_tail_cell_discrepancy {reference computed : ℝ → ℝ}
    {left right curvature weight : ℝ} (ordered : left ≤ right)
    (curvatureNonnegative : 0 ≤ curvature) (weightNonnegative : 0 ≤ weight) (weightAtMostOne : weight ≤ 1)
    (convex : ConvexOn ℝ (Icc left right) reference)
    (capped : ConcaveOn ℝ (Icc left right) (fun x => reference x - curvature * x ^ 2 / 2))
    (affine : computed ((1 - weight) * left + weight * right) =
      (1 - weight) * computed left + weight * computed right) :
    let x := (1 - weight) * left + weight * right
    let leftError := computed left - reference left
    let rightError := computed right - reference right
    min leftError rightError ≤ computed x - reference x ∧
      computed x - reference x ≤ max leftError rightError + curvature * (right - left) ^ 2 / 8 := by
  let x := (1 - weight) * left + weight * right
  let leftError := computed left - reference left
  let rightError := computed right - reference right
  change min leftError rightError ≤ computed x - reference x ∧
    computed x - reference x ≤ max leftError rightError + curvature * (right - left) ^ 2 / 8
  have complement : 0 ≤ 1 - weight := sub_nonneg.mpr weightAtMostOne
  have weightSum : 1 - weight + weight = 1 := by ring
  have leftIn : left ∈ Icc left right := ⟨le_rfl, ordered⟩
  have rightIn : right ∈ Icc left right := ⟨ordered, le_rfl⟩
  have belowChord : reference x ≤ (1 - weight) * reference left + weight * reference right := by
    simpa [x, smul_eq_mul] using convex.2 leftIn rightIn complement weightNonnegative weightSum
  have aboveQuadraticChord :
      (1 - weight) * (reference left - curvature * left ^ 2 / 2) +
        weight * (reference right - curvature * right ^ 2 / 2) ≤ reference x - curvature * x ^ 2 / 2 := by
    simpa [x, smul_eq_mul] using capped.2 leftIn rightIn complement weightNonnegative weightSum
  have gapIdentity : (1 - weight) * (curvature * left ^ 2 / 2) +
      weight * (curvature * right ^ 2 / 2) - curvature * x ^ 2 / 2 =
        curvature / 2 * (right - left) ^ 2 * (weight * (1 - weight)) := by
    dsimp [x]
    ring
  have weightBound : weight * (1 - weight) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (weight - 1 / 2)]
  have gapBound : (1 - weight) * (curvature * left ^ 2 / 2) +
      weight * (curvature * right ^ 2 / 2) - curvature * x ^ 2 / 2 ≤
        curvature * (right - left) ^ 2 / 8 := by
    rw [gapIdentity]
    calc
      _ ≤ curvature / 2 * (right - left) ^ 2 * (1 / 4) :=
        mul_le_mul_of_nonneg_left weightBound (by positivity)
      _ = _ := by ring
  have lower : min leftError rightError ≤ (1 - weight) * leftError + weight * rightError := by
    calc
      _ = (1 - weight) * min leftError rightError + weight * min leftError rightError := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) complement)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) weightNonnegative)
  have upper : (1 - weight) * leftError + weight * rightError ≤ max leftError rightError := by
    calc
      _ ≤ (1 - weight) * max leftError rightError + weight * max leftError rightError :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) complement)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) weightNonnegative)
      _ = _ := by ring
  have chordValue : computed x = (1 - weight) * computed left + weight * computed right := affine
  constructor
  · dsimp [leftError, rightError] at lower ⊢
    nlinarith only [lower, chordValue, belowChord]
  · dsimp [leftError, rightError] at upper ⊢
    nlinarith only [upper, chordValue, aboveQuadraticChord, gapBound]

/-- Bounding the depth on a kept strip and its complement, together with the
whole-cell volume, limits the volume on the strip from both sides. -/
theorem subarea_volume_bounds {area complement lower upper totalLo totalHi kept removed : ℝ}
    (keptLo : lower * area ≤ kept) (keptHi : kept ≤ upper * area)
    (removedLo : lower * complement ≤ removed) (removedHi : removed ≤ upper * complement)
    (volumeLo : totalLo ≤ kept + removed) (volumeHi : kept + removed ≤ totalHi) :
    max (lower * area) (totalLo - upper * complement) ≤ kept ∧
      kept ≤ min (upper * area) (totalHi - lower * complement) := by
  exact ⟨max_le keptLo (by linarith), le_min keptHi (by linarith)⟩

#print axioms subarea_volume_bounds
#print axioms uniform_tail_error_of_integrated_abs_error
#print axioms threshold_endpoint_signs
#print axioms existsUnique_first_threshold
#print axioms first_threshold_is_first_sublevel
#print axioms first_sublevel_mono_tail
#print axioms exact_first_zero
#print axioms threshold_root_in_window
#print axioms threshold_distance_pow_upper
#print axioms threshold_distance_pow_lower
#print axioms tendsto_front_of_vanishing_power_bound
#print axioms affine_tail_cell_discrepancy

end GeoLean.Numerics.SupportFrontTransfer
