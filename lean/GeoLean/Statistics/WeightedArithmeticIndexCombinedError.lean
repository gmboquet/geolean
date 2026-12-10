import GeoLean.Statistics.WeightedArithmeticIndexError
import GeoLean.Statistics.WeightedArithmeticIndexWeightError

/-!
# Combined weight and observation error for weighted arithmetic indices

These theorems compose the separate normalized-weight and observation-error
bounds.  The comparison fixes the first quality vector for the weight error,
then changes that quality vector using the second normalized weight vector.
No paper-specific uncertainty, weights, standards, or measurements are supplied.
-/

namespace GeoLean.Statistics.WeightedArithmeticIndexCombinedError

open scoped BigOperators
open GeoLean.Statistics.WeightedArithmeticIndex
open GeoLean.Statistics.WeightedArithmeticIndexError
open GeoLean.Statistics.WeightedArithmeticIndexWeightError

variable {Index : Type*} [Fintype Index]

/-- For normalized weight vectors, a finite-sum weight perturbation and a
uniform quality perturbation add in the printed weighted-mean subindex. -/
theorem abs_printedSubindex_weight_observation_sub_le
    (weight otherWeight quality reference : Index → ℝ)
    (qualityBound weightTolerance qualityTolerance : ℝ)
    (hweight : ∑ i, weight i = 1) (hotherWeight : ∑ i, otherWeight i = 1)
    (hotherNonnegative : ∀ i, 0 ≤ otherWeight i)
    (hquality : ∀ i, |quality i| ≤ qualityBound)
    (hweightError : ∀ i, |weight i - otherWeight i| ≤ weightTolerance)
    (hqualityError : ∀ i, |quality i - reference i| ≤ qualityTolerance) :
    |printedSubindex weight quality - printedSubindex otherWeight reference| ≤
      (Fintype.card Index : ℝ) * qualityBound * weightTolerance + qualityTolerance := by
  have hotherSum : 0 < ∑ i, otherWeight i := by rw [hotherWeight]; norm_num
  calc
    |printedSubindex weight quality - printedSubindex otherWeight reference| ≤
        |printedSubindex weight quality - printedSubindex otherWeight quality| +
          |printedSubindex otherWeight quality - printedSubindex otherWeight reference| :=
      abs_sub_le _ _ _
    _ ≤ (Fintype.card Index : ℝ) * qualityBound * weightTolerance + qualityTolerance :=
      add_le_add
        (abs_printedSubindex_weight_sub_le weight otherWeight quality qualityBound
          weightTolerance hweight hotherWeight hquality hweightError)
        (abs_printedSubindex_sub_le otherWeight quality reference qualityTolerance
          hotherNonnegative hotherSum hqualityError)

/-- The source-defined outer sum multiplies the combined subindex perturbation
bound by the finite parameter count. -/
theorem abs_printedWqi_weight_observation_sub_le
    (weight otherWeight quality reference : Index → ℝ)
    (qualityBound weightTolerance qualityTolerance : ℝ)
    (hweight : ∑ i, weight i = 1) (hotherWeight : ∑ i, otherWeight i = 1)
    (hotherNonnegative : ∀ i, 0 ≤ otherWeight i)
    (hquality : ∀ i, |quality i| ≤ qualityBound)
    (hweightError : ∀ i, |weight i - otherWeight i| ≤ weightTolerance)
    (hqualityError : ∀ i, |quality i - reference i| ≤ qualityTolerance) :
    |printedWqi weight quality - printedWqi otherWeight reference| ≤
      (Fintype.card Index : ℝ) ^ 2 * qualityBound * weightTolerance +
        (Fintype.card Index : ℝ) * qualityTolerance := by
  unfold printedWqi
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Index,
        (printedSubindex weight quality - printedSubindex otherWeight reference)| ≤
        ∑ i : Index,
          |printedSubindex weight quality - printedSubindex otherWeight reference| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Index,
        ((Fintype.card Index : ℝ) * qualityBound * weightTolerance + qualityTolerance) := by
      exact Finset.sum_le_sum fun _ _ =>
        abs_printedSubindex_weight_observation_sub_le weight otherWeight quality reference
          qualityBound weightTolerance qualityTolerance hweight hotherWeight
          hotherNonnegative hquality hweightError hqualityError
    _ = (Fintype.card Index : ℝ) ^ 2 * qualityBound * weightTolerance +
        (Fintype.card Index : ℝ) * qualityTolerance := by
      simp [nsmul_eq_mul]
      ring

#print axioms abs_printedSubindex_weight_observation_sub_le
#print axioms abs_printedWqi_weight_observation_sub_le

end GeoLean.Statistics.WeightedArithmeticIndexCombinedError
