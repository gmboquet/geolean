import GeoLean.Statistics.ProductionForecastConstraints

/-! Formal consequences of the learning models, evaluation quantities and
preprocessing rules in the Xiao publication collection. -/

namespace GeoLean.Statistics.XiaoLearningChecks

/-- The harmonic case of the Arps decline family used for Fayetteville
has decreasing rate for nonnegative time and decline. -/
theorem arps_harmonic_rate_nonincreasing {initial decline first second : ℝ}
    (initialNonnegative : 0 ≤ initial) (declineNonnegative : 0 ≤ decline)
    (firstNonnegative : 0 ≤ first) (timeOrder : first ≤ second) :
    0 ≤ initial / (1 + decline * second) ∧
      initial / (1 + decline * second) ≤ initial / (1 + decline * first) := by
  have firstDenominator : 0 < 1 + decline * first := by positivity
  have order : 1 + decline * first ≤ 1 + decline * second := by
    exact add_le_add_left (mul_le_mul_of_nonneg_left timeOrder declineNonnegative) 1
  exact ⟨div_nonneg initialNonnegative (firstDenominator.trans_le order).le,
    div_le_div_of_nonneg_left initialNonnegative firstDenominator order⟩

/-- Centered cross-product over four paired well records. -/
def pooledCrossProduct (gas water : Fin 4 → ℚ) : ℚ :=
  (∑ i, gas i * water i) - (∑ i, gas i) * (∑ i, water i) / 4

/-- A source-specific control for the Marcellus analysis at different
spatial supports. Two groups individually show increasing gas and water,
while their pooled centered cross-product is negative. -/
theorem pooling_can_reverse_gas_water_trend :
    ∃ gas water : Fin 4 → ℚ,
      gas 0 < gas 1 ∧ water 0 < water 1 ∧
      gas 2 < gas 3 ∧ water 2 < water 3 ∧ pooledCrossProduct gas water < 0 := by
  refine ⟨![1, 2, 8, 9], ![8, 9, 1, 2], ?_⟩
  norm_num [pooledCrossProduct, Fin.sum_univ_succ]

/-- The confusion matrices in the core-structure study use counts by
true and assigned class. Overall accuracy averages class recalls with
weights equal to each true class's frequency. -/
theorem confusion_accuracy_from_classes {Class : Type*} [Fintype Class]
    (count : Class → Class → ℚ) (rowPositive : ∀ i, 0 < ∑ j, count i j)
    (totalPositive : 0 < ∑ i, ∑ j, count i j) :
    let support := fun i => ∑ j, count i j
    let total := ∑ i, support i
    (∑ i, count i i) / total =
      ∑ i, (support i / total) * (count i i / support i) := by
  dsimp only
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(rowPositive i).ne', totalPositive.ne']

/-- Apply the displayed basin-evaluation "kind of" resource-evaluation
example from Table 2 of the Petro-Onto study. Subclass membership is
interpreted as inclusion of the sets of instances. -/
theorem kind_of_preserves_inherited_type {Entity : Type*}
    {basinEvaluation resourceEvaluation evaluation : Set Entity}
    (basinIsResource : basinEvaluation ⊆ resourceEvaluation)
    (resourceIsEvaluation : resourceEvaluation ⊆ evaluation)
    {report : Entity} (classified : report ∈ basinEvaluation) :
    report ∈ resourceEvaluation ∧ report ∈ evaluation :=
  ⟨basinIsResource classified, resourceIsEvaluation (basinIsResource classified)⟩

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

/-- IMAGE 2023 sequence-learning paper, Table 3, original DCA baseline
and ablations without static and dynamic covariates. -/
theorem conference_psl_table3_ranking :
    (0.902 : ℚ) < 1.856 ∧ 0.902 < (1.067 : ℚ) ∧ 0.902 < (1.219 : ℚ) ∧
    (0.609 : ℚ) < 0.809 ∧ 0.773 < (0.809 : ℚ) ∧ 0.740 < (0.809 : ℚ) := by
  norm_num

/-- For the thin-section masks at the same support, the IoU denominator
includes all false negatives in addition to the precision denominator. -/
theorem intersection_over_union_le_precision {truePositive falsePositive falseNegative : ℝ}
    (nonnegative : 0 ≤ truePositive) (predictedPositive : 0 < truePositive + falsePositive)
    (missedNonnegative : 0 ≤ falseNegative) :
    truePositive / (truePositive + falsePositive + falseNegative) ≤
      truePositive / (truePositive + falsePositive) := by
  apply div_le_div_of_nonneg_left nonnegative predictedPositive
  linarith

/-- Two-feature specialization of the SHAP efficiency property. v₀ is
the baseline, v₁ and v₂ the single-feature values and v₁₂ the full value. -/
theorem two_feature_shapley_efficiency (v₀ v₁ v₂ v₁₂ : ℝ) :
    let first := ((v₁ - v₀) + (v₁₂ - v₂)) / 2
    let second := ((v₂ - v₀) + (v₁₂ - v₁)) / 2
    first + second = v₁₂ - v₀ := by
  dsimp only
  ring

/-- The core-image study revises a roster by removing some erroneous
examples. Holding predictions fixed, accuracy can increase from the
changed denominator alone. -/
theorem removing_errors_inflates_retained_accuracy {correct total removed : ℝ}
    (correctNonnegative : 0 ≤ correct) (removedNonnegative : 0 ≤ removed)
    (retainedPositive : 0 < total - removed) :
    correct / total ≤ correct / (total - removed) :=
  div_le_div_of_nonneg_left correctNonnegative retainedPositive (by linarith)

/-- IMAGE 2024 Weirong paper, Table 2. XGBoost has the lowest printed
MSE and highest printed R² among the compared tree ensembles. -/
theorem weirong_table2_ranking :
    (0.039 : ℚ) < 0.052 ∧ 0.039 < (0.048 : ℚ) ∧
    (0.095 : ℚ) < 0.318 ∧ 0.159 < (0.318 : ℚ) := by
  norm_num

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

/-- Under unit axial strain, transverse strains -ν and vanishing
transverse stress, isotropic Hooke's law gives the E–ν shear formula.
The expression labeled bulk in Eq. (6) agrees with hydrostatic bulk
only at ν = 1/8 in the stable range. -/
theorem printed_bulk_formula_is_shear {young poisson lame shear : ℝ}
    (positiveYoung : 0 < young) (poissonLower : -1 < poisson) (poissonUpper : poisson < 1/2)
    (axialStress : young = lame * (1 - 2 * poisson) + 2 * shear)
    (zeroLateralStress : lame * (1 - 2 * poisson) = 2 * shear * poisson) :
    let printed := young / (2 * (1 + poisson))
    let hydrostaticBulk := lame + 2 * shear / 3
    printed = shear ∧
      young = 3 * (1 - 2 * poisson) * hydrostaticBulk ∧
      (printed = hydrostaticBulk ↔ poisson = 1/8) := by
  dsimp only
  have printedDenominator : 0 < 2 * (1 + poisson) := by linarith
  have bulkDenominator : 0 < 3 * (1 - 2 * poisson) := by linarith
  have shearLaw : young = 2 * (1 + poisson) * shear := by
    linear_combination axialStress + zeroLateralStress
  have bulkLaw : young = 3 * (1 - 2 * poisson) * (lame + 2 * shear / 3) := by
    linear_combination axialStress - 2 * zeroLateralStress
  have printed : young / (2 * (1 + poisson)) = shear := by
    apply (div_eq_iff printedDenominator.ne').mpr
    rw [mul_comm]
    exact shearLaw
  refine ⟨printed, bulkLaw, ?_⟩
  rw [printed]
  constructor
  · intro equalModuli
    have shearPositive : 0 < shear := by
      rw [← printed]
      exact div_pos positiveYoung printedDenominator
    have same : 2 * (1 + poisson) * shear = 3 * (1 - 2 * poisson) * shear := by
      rw [shearLaw.symm, equalModuli]
      exact bulkLaw
    have equalDenominators := mul_right_cancel₀ shearPositive.ne' same
    linarith
  · intro value
    rw [value] at shearLaw bulkLaw
    linarith

/-- On the same binary 3D segmentation support, the Dice coefficient in
the reported attention U-Net loss equals 2 IoU / (1 + IoU). -/
theorem dice_from_intersection_over_union {overlap predicted truth : ℝ}
    (overlapNonnegative : 0 ≤ overlap) (overlapBound : overlap ≤ predicted)
    (truthNonnegative : 0 ≤ truth) (positiveUnion : 0 < predicted + truth - overlap) :
    let iou := overlap / (predicted + truth - overlap)
    2 * overlap / (predicted + truth) = 2 * iou / (1 + iou) := by
  dsimp only
  have positiveSum : 0 < predicted + truth := by linarith
  have positiveFactor : 0 < 1 + overlap / (predicted + truth - overlap) :=
    add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg overlapNonnegative positiveUnion.le)
  field_simp [positiveSum.ne', positiveFactor.ne', positiveUnion.ne'] <;> ring

end GeoLean.Statistics.XiaoLearningChecks
