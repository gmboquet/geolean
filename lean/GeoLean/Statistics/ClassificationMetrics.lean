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
