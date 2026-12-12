import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Segmentation overlap, surrogate labels, and threshold sensitivity -/

namespace GeoLean.Statistics.XiaoLearningChecks

/-- For the thin-section masks at the same support, the IoU denominator
includes all false negatives in addition to the precision denominator. -/
theorem intersection_over_union_le_precision {truePositive falsePositive falseNegative : ℝ}
    (nonnegative : 0 ≤ truePositive) (predictedPositive : 0 < truePositive + falsePositive)
    (missedNonnegative : 0 ≤ falseNegative) :
    truePositive / (truePositive + falsePositive + falseNegative) ≤
      truePositive / (truePositive + falsePositive) := by
  apply div_le_div_of_nonneg_left nonnegative predictedPositive
  linarith

/-- Agreement with ant-tracking labels in the weak-fault workflow can
exceed agreement with the independent field interpretation by at most
the number of extra positives in the ant-tracking label mask. -/
theorem surrogate_label_agreement_limit {Voxel : Type*} [DecidableEq Voxel]
    (predicted label field : Finset Voxel) :
    (predicted ∩ label).card ≤ (predicted ∩ field).card + (label \ field).card := by
  have subset : predicted ∩ label ⊆ (predicted ∩ field) ∪ (label \ field) := by
    intro point membership
    obtain ⟨isPredicted, isLabel⟩ := Finset.mem_inter.mp membership
    by_cases inField : point ∈ field
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨isPredicted, inField⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨isLabel, inField⟩)
  exact (Finset.card_le_card subset).trans (Finset.card_union_le _ _)

/-- On the same binary 3D segmentation support, the Dice coefficient in
the reported attention U-Net loss equals 2 IoU / (1 + IoU). -/
theorem dice_from_intersection_over_union {overlap predicted truth : ℝ}
    (overlapNonnegative : 0 ≤ overlap) (positiveUnion : 0 < predicted + truth - overlap) :
    let iou := overlap / (predicted + truth - overlap)
    2 * overlap / (predicted + truth) = 2 * iou / (1 + iou) := by
  dsimp only
  have positiveSum : 0 < predicted + truth := by linarith
  have positiveFactor : 0 < 1 + overlap / (predicted + truth - overlap) :=
    add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg overlapNonnegative positiveUnion.le)
  field_simp [positiveSum.ne', positiveFactor.ne', positiveUnion.ne']
  ring

end GeoLean.Statistics.XiaoLearningChecks

namespace GeoLean.Statistics.XiaoLearningDerivations

/-- Weak faults, Fig. 2, and EAGE Fig. 1. Fix a registered survey volume
and use the papers' strict greater-than assignment (ties assigned to 0
here). Lowering k can only add positives. The added set is precisely the
half-open threshold band on the same volume. -/
theorem ant_tracking_threshold_band {Voxel : Type*} (survey : Set Voxel)
    (score : Voxel → ℝ) (lower upper : ℝ) (ordered : lower ≤ upper) :
    let label := fun k => {x ∈ survey | k < score x}
    label upper ⊆ label lower ∧
      label lower \ label upper = {x ∈ survey | lower < score x ∧ score x ≤ upper} := by
  dsimp only
  constructor
  · intro x hx
    exact ⟨hx.1, ordered.trans_lt hx.2⟩
  · ext x
    change ((x ∈ survey ∧ lower < score x) ∧ ¬(x ∈ survey ∧ upper < score x)) ↔ _
    constructor
    · rintro ⟨⟨inVolume, above⟩, below⟩
      exact ⟨inVolume, above, le_of_not_gt (fun h => below ⟨inVolume, h⟩)⟩
    · rintro ⟨inVolume, above, below⟩
      exact ⟨⟨inVolume, above⟩, fun h => (not_lt_of_ge below) h.2⟩

/-- EAGE Eq. (2), soft Dice. For scores in [0,1] and binary reference
labels, each voxel contributes at most the sum of score and label to twice
their product. A nonempty total yields loss in [0,1]. -/
theorem attention_fault_dice_loss_bounds {Voxel : Type*} [Fintype Voxel]
    (score truth : Voxel → ℝ) (bounded : ∀ i, 0 ≤ score i ∧ score i ≤ 1)
    (binary : ∀ i, truth i = 0 ∨ truth i = 1)
    (positive : 0 < (∑ i, score i) + ∑ i, truth i) :
    let loss := 1 - 2 * (∑ i, score i * truth i) / ((∑ i, score i) + ∑ i, truth i)
    0 ≤ loss ∧ loss ≤ 1 := by
  dsimp only
  have overlap : 0 ≤ ∑ i, score i * truth i := by
    apply Finset.sum_nonneg
    intro i _
    rcases binary i with h | h <;> simp [h, (bounded i).1]
  have twice : 2 * (∑ i, score i * truth i) ≤ (∑ i, score i) + ∑ i, truth i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rcases binary i with h | h <;> rw [h] <;> nlinarith [(bounded i).1, (bounded i).2]
  have upper := (div_le_iff₀ positive).mpr (by simpa using twice :
    2 * (∑ i, score i * truth i) ≤ 1 * ((∑ i, score i) + ∑ i, truth i))
  have lower := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) overlap) positive.le
  exact ⟨by linarith, by linarith⟩

#print axioms ant_tracking_threshold_band
#print axioms attention_fault_dice_loss_bounds

end GeoLean.Statistics.XiaoLearningDerivations

namespace GeoLean.Statistics.SegmentationMetrics

/-- If every voxel belongs to at most one patch, the map from labeled
patch positions to original voxel coordinates is injective. The 730
training and 182 validation cubes in IMAGE 2024 cannot meet this condition
inside one 401 × 501 × 501 grid. Overlap may occur within a split. -/
theorem tahe_patch_addresses_repeat
    (address : Fin (730 + 182) × Fin (128 ^ 3) → Fin (401 * 501 * 501)) :
    ¬ Function.Injective address := by
  intro distinct
  have capacity := Fintype.card_le_of_injective address distinct
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at capacity
  norm_num at capacity

/-- A label derived entirely by thresholding the same response is
compatible with two different geological truths. Even perfect label fit
leaves the true fault error undetermined without an observation model. -/
theorem surrogate_truth_nonidentification {Voxel : Type*} (response : Voxel → ℝ)
    (survey : Finset Voxel) (nonempty : survey.Nonempty) :
    let predicted := survey.filter (fun i => (-0.5 : ℝ) < response i)
    ∃ first second : Finset Voxel, first ⊆ survey ∧ second ⊆ survey ∧
      predicted = first ∧ (∀ i ∈ survey, i ∈ predicted ↔ i ∉ second) ∧ first ≠ second := by
  classical
  intro predicted
  refine ⟨predicted, survey \ predicted, Finset.filter_subset _ _, Finset.sdiff_subset,
    rfl, ?_, ?_⟩
  · intro i hi
    simp [hi]
  · obtain ⟨i, hi⟩ := nonempty
    intro equality
    have h : i ∈ predicted ↔ i ∉ predicted := by
      conv => lhs; rw [equality]
      simp [hi]
    exact not_iff_self h.symm

end GeoLean.Statistics.SegmentationMetrics

namespace GeoLean.Statistics.SegmentationMetrics

/-- Relaxing the ant-tracking threshold adds a disjoint band of voxels.
An exact condition for strict improvement in Dice against a fixed
independent interpretation. All sizes are on the same survey. -/
theorem dice_threshold_improves (hits predicted truth added recovered : ℚ)
    (denom : 0 < predicted + truth) (more : 0 ≤ added) :
    2*hits/(predicted+truth) < 2*(hits+recovered)/(predicted+added+truth) ↔
    hits*added < recovered*(predicted+truth) := by
  rw [div_lt_div_iff₀ denom (by linarith : 0 < predicted+added+truth)]
  constructor <;> intro h <;> linarith

/-- Under pooled binary pixel accuracy, accuracy and IoU identify the
union and true-positive fractions. Separate sample averages or multiclass
accuracy need not satisfy these identities. -/
theorem pooled_overlap {tp fp fn total accuracy iou : ℚ}
    (a : 0 < total) (b : 0 < tp+fp+fn) (imperfect : iou < 1)
    (score : accuracy = 1-(fp+fn)/total) (overlap : iou = tp/(tp+fp+fn)) :
    (tp+fp+fn)/total = (1-accuracy)/(1-iou) ∧
      tp/total = iou*((1-accuracy)/(1-iou)) := by
  have h : (tp+fp+fn)/total = (1-accuracy)/(1-iou) := by
    rw [eq_div_iff (sub_pos.mpr imperfect).ne', score, overlap]
    field_simp
    ring
  refine ⟨h, ?_⟩
  rw [← h, overlap]
  field_simp

/-- Point-count validation on an aligned section. Reallocating at most
d mineral pixels out of n can change a class fraction by at most d/n. -/
theorem class_fraction_error {n tp fp fn d : ℚ} (total : 0 < n)
    (extra : 0 ≤ fp) (missed : 0 ≤ fn) (errors : fp+fn ≤ d) :
    |(tp + fp)/n - (tp + fn)/n| ≤ d/n := by
  rw [← sub_div, abs_div, abs_of_pos total]
  apply div_le_div_of_nonneg_right _ total.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end GeoLean.Statistics.SegmentationMetrics
