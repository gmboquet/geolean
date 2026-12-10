import GeoLean.Statistics.WeightedArithmeticIndex

/-!
# Weight-error bounds for weighted arithmetic indices

These bounds compare two normalized empirical weight vectors on the same
finite quality vector.  They are intended for sensitivity analysis of the
source-defined inverse-standard weights; they do not choose or repair any
paper's standards or weights.
-/

namespace GeoLean.Statistics.WeightedArithmeticIndexWeightError

open scoped BigOperators
open GeoLean.Statistics.WeightedArithmeticIndex

variable {Index : Type*} [Fintype Index]

/-- On two normalized weight vectors, uniform weight and quality bounds give a
finite-sum perturbation bound for the printed weighted-mean subindex. -/
theorem abs_printedSubindex_weight_sub_le
    (weight otherWeight quality : Index → ℝ) (qualityBound tolerance : ℝ)
    (hweight : ∑ i, weight i = 1) (hotherWeight : ∑ i, otherWeight i = 1)
    (hquality : ∀ i, |quality i| ≤ qualityBound)
    (herror : ∀ i, |weight i - otherWeight i| ≤ tolerance) :
    |printedSubindex weight quality - printedSubindex otherWeight quality| ≤
      (Fintype.card Index : ℝ) * qualityBound * tolerance := by
  rw [printedSubindex_of_weights_sum_one _ _ hweight,
    printedSubindex_of_weights_sum_one _ _ hotherWeight, ← Finset.sum_sub_distrib]
  calc
    |∑ i, (weight i * quality i - otherWeight i * quality i)| =
        |∑ i, (weight i - otherWeight i) * quality i| := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, |(weight i - otherWeight i) * quality i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |weight i - otherWeight i| * |quality i| := by
      apply Finset.sum_congr rfl
      intro i _
      exact abs_mul _ _
    _ ≤ ∑ _i : Index, tolerance * qualityBound := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul (herror i) (hquality i) (abs_nonneg _) (by
          exact (abs_nonneg _).trans (herror i))
    _ = (Fintype.card Index : ℝ) * qualityBound * tolerance := by
      simp [nsmul_eq_mul]
      ring

/-- The source-defined outer sum multiplies the normalized-weight sensitivity
by another factor of the finite parameter count. -/
theorem abs_printedWqi_weight_sub_le
    (weight otherWeight quality : Index → ℝ) (qualityBound tolerance : ℝ)
    (hweight : ∑ i, weight i = 1) (hotherWeight : ∑ i, otherWeight i = 1)
    (hquality : ∀ i, |quality i| ≤ qualityBound)
    (herror : ∀ i, |weight i - otherWeight i| ≤ tolerance) :
    |printedWqi weight quality - printedWqi otherWeight quality| ≤
      (Fintype.card Index : ℝ) ^ 2 * qualityBound * tolerance := by
  unfold printedWqi
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Index, (printedSubindex weight quality - printedSubindex otherWeight quality)| ≤
        ∑ i : Index, |printedSubindex weight quality - printedSubindex otherWeight quality| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Index, (Fintype.card Index : ℝ) * qualityBound * tolerance := by
      exact Finset.sum_le_sum fun _ _ =>
        abs_printedSubindex_weight_sub_le weight otherWeight quality qualityBound tolerance
          hweight hotherWeight hquality herror
    _ = (Fintype.card Index : ℝ) ^ 2 * qualityBound * tolerance := by
      simp [nsmul_eq_mul]
      ring

#print axioms abs_printedSubindex_weight_sub_le
#print axioms abs_printedWqi_weight_sub_le

end GeoLean.Statistics.WeightedArithmeticIndexWeightError
