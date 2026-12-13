import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Class support, accuracy, and aggregation in core and grain classification -/

namespace GeoLean.Statistics.XiaoLearningChecks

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

/-- The core-image study revises a roster by removing some erroneous
examples. Holding predictions fixed, accuracy can increase from the
changed denominator alone. -/
theorem removing_errors_inflates_retained_accuracy {correct total removed : ℝ}
    (correctNonnegative : 0 ≤ correct) (removedNonnegative : 0 ≤ removed)
    (retainedPositive : 0 < total - removed) :
    correct / total ≤ correct / (total - removed) :=
  div_le_div_of_nonneg_left correctNonnegative retainedPositive (by linarith)

end GeoLean.Statistics.XiaoLearningChecks

namespace GeoLean.Statistics.XiaoLearningDerivations

/-- URTeC 5375 Table 1 and Fig. 4. For the printed original test supports,
a common-roster micro accuracy uses all 209 predictions. Retraining on a
different roster requires fresh counts. -/
theorem core_accuracy_from_printed_supports (correctCarbon correctWavy correctParallel : ℚ) :
    (correctCarbon + correctWavy + correctParallel) / 209 =
      (49 / 209 : ℚ) * (correctCarbon / 49) + (97 / 209 : ℚ) * (correctWavy / 97) +
      (63 / 209 : ℚ) * (correctParallel / 63) := by ring

/-- Table 2, version 1 (89.82%). No integer count on 209 images rounds to
this percentage. The scoring support or aggregation rule therefore needs
separate evidence; Fig. 5 also mentions a default class. -/
theorem core_table2_requires_scoring_roster (n : ℕ)
    (lo : (89.815 : ℚ) ≤ 100 * n / 209) (hi : (100 : ℚ) * n / 209 ≤ 89.825) :
    False := by
  have left : (187 : ℚ) < n := by linarith
  have right : (n : ℚ) < 188 := by linarith
  have h₁ : 187 < n := by exact_mod_cast left
  have h₂ : n < 188 := by exact_mod_cast right
  omega

/-- IPTC 22865, Dickinson framework-grain classification. If every included
equal-area pixel has one mineral class, summing area shares over all classes
yields one for every nonempty selection. Point-count and area supports have
to be matched explicitly before comparing their estimates. -/
theorem sandstone_class_shares_sum_one {Pixel Mineral : Type*}
    [Fintype Mineral] [DecidableEq Mineral] (pixels : Finset Pixel) (hp : pixels.Nonempty)
    (label : Pixel → Mineral) :
    (∑ m : Mineral, (∑ p ∈ pixels, if label p = m then (1 : ℚ) else 0) /
      pixels.card) = 1 := by
  have hc : (pixels.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hp).ne'
  rw [← Finset.sum_div, Finset.sum_comm]
  simp
  exact div_self hc

/-- Chinese sedimentology conference, Table 4. The unweighted means across
the 13 printed configurations lie in the rounding cells for the three
reported test accuracies. Each input below is in percentage points. -/
theorem core_facies_reported_configuration_means :
    let knn : ℚ := (94.62+96.07+98.03+95.38+93.85+97.17+98.85+96.35+97.88+95.77+100+95.96+99.55)/13
    let mrgc : ℚ := (94.78+96.18+97.81+95.04+94.85+95.37+95.38+93.65+97.31+92.88+99.23+93.27+99.86)/13
    let ann : ℚ := (94.45+95.54+96.37+95.57+95.74+94.15+81.92+85.38+85.58+84.23+85.19+86.35+96.32)/13
    |knn - 96.88| < 0.005 ∧ |mrgc - 95.82| < 0.005 ∧ |ann - 90.52| < 0.005 := by
  norm_num

#print axioms core_accuracy_from_printed_supports
#print axioms core_table2_requires_scoring_roster
#print axioms sandstone_class_shares_sum_one
#print axioms core_facies_reported_configuration_means

end GeoLean.Statistics.XiaoLearningDerivations

namespace GeoLean.Statistics.ClassificationMetrics

/-- Every image contributes exactly one true and one predicted label.
Pooling before scoring makes micro F1 equal to accuracy. -/
theorem micro_f1_from_counts (correct entries : ℚ) (positive : 0 < entries)
    (fp fn : ℚ) (falsePositives : fp = entries - correct)
    (falseNegatives : fn = entries - correct) :
    2 * correct / (2 * correct + fp + fn) = correct / entries := by
  rw [falsePositives, falseNegatives]
  have denominator : 2 * correct + (entries - correct) + (entries - correct) =
      2 * entries := by ring
  rw [denominator]
  field_simp

/-- URTeC 5375, Fig. 4A–B, also the 2023 sedimentology paper, Fig. 7.
All nine entries count predictions, including repeated use of a photograph.
Both printed F1 values agree with micro pooling. Neither displayed total
can arise by repeating the corresponding fixed printed test size. -/
theorem core_pooled_scores_and_rosters :
    let original := (538 + 30 + 33 + 29 + 996 + 56 + 14 + 139 + 474 : ℚ)
    let retained := (415 + 16 + 21 + 37 + 810 + 34 + 10 + 85 + 412 : ℚ)
    |100 * (538 + 996 + 474) / original - 86.96| < 0.005 ∧
    |100 * (415 + 810 + 412) / retained - 88.97| < 0.005 ∧
    original - 11 * (49 + 97 + 63) = 10 ∧
    retained - 10 * (44 + 87 + 50) = 30 := by
  norm_num

/-- Two classifiers on different rosters cannot be ranked on the original
population without information about the omitted cases. With the measured
retained success fraction, this is the exact break-even criterion. -/
theorem full_roster_reversal {kept dropped : ℚ} (keptPositive : 0 < kept)
    (droppedPositive : 0 < dropped) (original retained omitted : ℚ) :
    original < (kept * retained + dropped * omitted) / (kept + dropped) ↔
      original + kept * (original - retained) / dropped < omitted := by
  rw [lt_div_iff₀ (add_pos keptPositive droppedPositive), ← lt_sub_iff_add_lt',
    div_lt_iff₀ droppedPositive]
  constructor <;> intro h <;> linarith

end GeoLean.Statistics.ClassificationMetrics

namespace GeoLean.Statistics.ClassificationMetrics

/-- If the omitted images are the union of all original error sets,
every original prediction on a retained image is correct. Repeated
presentations of one image may be indexed by different trial IDs. -/
theorem filtering_all_errors {Image Trial Label : Type*} (photo : Trial → Image)
    (actual : Image → Label) (prediction : Trial → Label) (omitted : Set Image)
    (policy : ∀ t, prediction t ≠ actual (photo t) → photo t ∈ omitted)
    (t : Trial) (retained : photo t ∉ omitted) :
    prediction t = actual (photo t) := by
  by_contra mistake
  exact retained (policy t mistake)

/-- Class-specific support check. Original test errors in Fig. 4 total
301, including 63 on carbonaceous, 85 on wavy, and 153 on parallel.
Table 1 omits just 16, 32 and 43 images from the three classes. -/
theorem repeat_error_floor (carbon wavy parallel : ℕ)
    (first : 30+33 ≤ (162-146)*carbon)
    (second : 29+56 ≤ (323-291)*wavy)
    (third : 14+139 ≤ (210-167)*parallel) :
    4 ≤ carbon ∧ 3 ≤ wavy ∧ 4 ≤ parallel := by omega

/-- Allow independent half-last-place rounding on all eleven percentages
and on their mean. Even the maximum feasible mean misses the reported one. -/
theorem core_mean_discrepancy (total average : ℚ)
    (input : |total - (89.82+88.36+88.73+92.73+91.27+90.91+88.00+90.18+90.18+89.82+89.09)| ≤
      11 * 0.005) (output : |average - 90.01| ≤ 0.005) :
    0.0827 < average - total / 11 := by
  linarith [(abs_le.mp input).2, (abs_le.mp output).1]

end GeoLean.Statistics.ClassificationMetrics

/-! Well overlap and image-classification controls for sedimentary structures. -/
namespace GeoLean.Statistics.ClassificationMetrics.CoreStructure

/-- Successive same-class, same-well selections from a test quota without
replacement are no more likely than the first. -/
theorem test_draw {n m j : ℝ} (hj : 0 ≤ j) (hj' : j < m) (h : n ≤ m) :
    (n-j)/(m-j) ≤ n/m := by
  apply (div_le_div_iff₀ (by linarith : 0 < m-j) (by linarith : 0 < m)).mpr
  nlinarith [mul_le_mul_of_nonneg_right h hj]

/-- With a test probability bound at most one half, the contribution
from a whole well of k images is bounded by the one-image bound. -/
theorem well_contribution (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (small : p ≤ 1/2) :
    (k:ℝ) * p ^ k ≤ p := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      push_cast
      rw [pow_succ]
      have hj : 0 ≤ (j:ℝ) := by positivity
      have h : ((j:ℝ) + 1 + 1) * p ≤ (j:ℝ) + 1 := by
        nlinarith [mul_le_mul_of_nonneg_left small (show 0 ≤ (j:ℝ)+1+1 by linarith)]
      push_cast at ih
      nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg hp (j+1))]

/-- Conditioned on Table 1 stratification, at most 1.014% of original
test images in expectation can come from completely withheld wells. -/
theorem seven_well_limit (size : Fin 7 → ℕ) (prob : Fin 7 → ℝ)
    (h : ∀ i, prob i ≤ (49/162 : ℝ) ^ size i) :
    (∑ i, (size i : ℝ) * prob i) / 209 < 0.01014 := by
  have b : ∀ i, (size i : ℝ) * prob i ≤ 49/162 := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (h i) (by positivity))
      (well_contribution _ (by norm_num) (by norm_num))
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => b i)
  norm_num at total
  linarith

/-- Test count edits can add at most one C or W appearance per operation. -/
theorem roster_edit_floor {edits : ℕ}
    (h : 601 + 1081 ≤ 11 * (49 + 97) + edits) : 76 ≤ edits := by omega

/-- With projected coordinates free of lens distortion, perspective
preserves collinearity of a spatially straight trace at positive depths. -/
theorem camera_line {x y z u v w t : ℝ}
    (hz : 0 < z) (hw : 0 < w) (hd : 0 < (1-t)*z+t*w) :
    (((1-t)*x+t*u)/((1-t)*z+t*w) - x/z) * (v/w-y/z) =
      (((1-t)*y+t*v)/((1-t)*z+t*w) - y/z) * (u/w-x/z) := by
  field_simp
  ring

/-- Per-coordinate perturbation of one integer embedding product. -/
theorem embedding_product {a b c d M e : ℝ} (ha : |a| ≤ M) (hd : |d| ≤ M)
    (u : |a-c| ≤ e) (v : |b-d| ≤ e) :
    |a*b-c*d| ≤ 2*M*e := by
  have hm : 0 ≤ M := le_trans (abs_nonneg a) ha
  have he : 0 ≤ e := le_trans (abs_nonneg (a-c)) u
  calc
    _ = |a*(b-d) + (a-c)*d| := by ring_nf
    _ ≤ |a*(b-d)| + |(a-c)*d| := abs_add_le _ _
    _ ≤ M*e + e*M := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul ha v (abs_nonneg _) hm) (mul_le_mul u hd (abs_nonneg _) he)
    _ = _ := by ring

/-- The margin bound in sixfold integer score units. -/
theorem margin_robust {a b x y : ℝ}
    (lead : 12288000000 < a-b)
    (first : |a-x| ≤ 6*512*2*1000000) (second : |b-y| ≤ 6*512*2*1000000) : y < x := by
  linarith [(abs_le.mp first).2, (abs_le.mp second).1]

/-- One changed annotation can add at most one well-equivalent hit. -/
theorem adverse_under_one_change {hits : ℝ} (bound : hits ≤ 4 + 1) :
    hits / 9 < 0.8696 := by linarith

end GeoLean.Statistics.ClassificationMetrics.CoreStructure

namespace GeoLean.Statistics.ClassificationMetrics

alias confusion_accuracy_from_classes :=
  GeoLean.Statistics.XiaoLearningChecks.confusion_accuracy_from_classes
alias removing_errors_inflates_retained_accuracy :=
  GeoLean.Statistics.XiaoLearningChecks.removing_errors_inflates_retained_accuracy

alias core_accuracy_from_printed_supports :=
  GeoLean.Statistics.XiaoLearningDerivations.core_accuracy_from_printed_supports
alias core_table2_requires_scoring_roster :=
  GeoLean.Statistics.XiaoLearningDerivations.core_table2_requires_scoring_roster
alias sandstone_class_shares_sum_one :=
  GeoLean.Statistics.XiaoLearningDerivations.sandstone_class_shares_sum_one
alias core_facies_reported_configuration_means :=
  GeoLean.Statistics.XiaoLearningDerivations.core_facies_reported_configuration_means

end GeoLean.Statistics.ClassificationMetrics
