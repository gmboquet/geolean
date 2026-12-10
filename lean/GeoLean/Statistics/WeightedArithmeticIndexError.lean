import GeoLean.Statistics.WeightedArithmeticIndex

/-!
# Observation-error bounds for weighted arithmetic indices

Reusable perturbation bounds for the normalized-departure rating and the
printed weighted arithmetic subindex and aggregate.  The bounds retain the
source-defined Eq. (5) outer sum; they do not repair it into a single weighted
mean or supply paper-specific measurement uncertainties.
-/

namespace GeoLean.Statistics.WeightedArithmeticIndexError

open scoped BigOperators
open GeoLean.Statistics.WeightedArithmeticIndex

/-- With a fixed ideal and a standard strictly above it, a uniform observation
error bounds the normalized-departure rating error after division by the
positive standard-to-ideal separation. -/
theorem abs_qualityRating_sub_le (observed reference ideal standard tolerance : ℝ)
    (hregime : ideal < standard)
    (hobserved : |observed - reference| ≤ tolerance) :
    |qualityRating observed ideal standard - qualityRating reference ideal standard| ≤
      tolerance / (standard - ideal) := by
  have hseparation : 0 < standard - ideal := sub_pos.mpr hregime
  have hnumerator : observed - ideal - (reference - ideal) = observed - reference := by
    ring
  unfold qualityRating NormalizedDeparture.departure
  rw [← sub_div, hnumerator, abs_div, abs_of_pos hseparation]
  exact (div_le_div_iff_of_pos_right hseparation).2 hobserved

/-- A uniform rating error is preserved by the printed weighted-mean subindex
when weights are nonnegative and have a positive sum. -/
theorem abs_printedSubindex_sub_le {Index : Type*} [Fintype Index]
    (weight quality reference : Index → ℝ) (tolerance : ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hsum : 0 < ∑ i, weight i)
    (hquality : ∀ i, |quality i - reference i| ≤ tolerance) :
    |printedSubindex weight quality - printedSubindex weight reference| ≤ tolerance := by
  unfold printedSubindex
  rw [← sub_div, abs_div, abs_of_pos hsum]
  rw [div_le_iff₀ hsum]
  calc
    |(∑ i, weight i * quality i) - ∑ i, weight i * reference i| =
        |∑ i, weight i * (quality i - reference i)| := by
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, |weight i * (quality i - reference i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, weight i * |quality i - reference i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (hweight i)]
    _ ≤ ∑ i, weight i * tolerance := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hquality i) (hweight i)
    _ = tolerance * ∑ i, weight i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The source-defined outer sum multiplies a uniform subindex error by the
finite parameter count. -/
theorem abs_printedWqi_sub_le {Index : Type*} [Fintype Index]
    (weight quality reference : Index → ℝ) (tolerance : ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hsum : 0 < ∑ i, weight i)
    (hquality : ∀ i, |quality i - reference i| ≤ tolerance) :
    |printedWqi weight quality - printedWqi weight reference| ≤
      (Fintype.card Index : ℝ) * tolerance := by
  unfold printedWqi
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Index,
        (printedSubindex weight quality - printedSubindex weight reference)| ≤
        ∑ i : Index,
          |printedSubindex weight quality - printedSubindex weight reference| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Index, tolerance := by
      exact Finset.sum_le_sum fun _ _ =>
        abs_printedSubindex_sub_le weight quality reference tolerance hweight hsum hquality
    _ = (Fintype.card Index : ℝ) * tolerance := by
      simp [nsmul_eq_mul]

#print axioms abs_qualityRating_sub_le
#print axioms abs_printedSubindex_sub_le
#print axioms abs_printedWqi_sub_le

end GeoLean.Statistics.WeightedArithmeticIndexError
