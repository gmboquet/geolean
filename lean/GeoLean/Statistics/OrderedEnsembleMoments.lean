import GeoLean.Statistics.VariogramPairWeights
import Mathlib.Order.Interval.Finset.Fin

/-!
# Rank-weighted moments of a finite ordered sample

The sum of absolute differences over distinct pairs in a sorted sample
is twice a linear combination of the ordered observations. The
coefficients count smaller and larger indices, including ties in value.
-/

namespace GeoLean.Statistics.OrderedEnsembleMoments

open scoped BigOperators

noncomputable section

private theorem strict_upper_right {n : ℕ} (x : Fin n → ℝ) :
    (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2), x ij.2) =
      ∑ j : Fin n, (j.val : ℝ) * x j := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun i : Fin n => i < j) = Finset.Iio j := by
    ext i
    simp
  rw [h]
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, Fin.card_Iio]

private theorem strict_upper_left {n : ℕ} (x : Fin n → ℝ) :
    (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2), x ij.1) =
      ∑ i : Fin n, ((n : ℝ) - 1 - i.val) * x i := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun j : Fin n => i < j) = Finset.Ioi i := by
    ext j
    simp
  rw [h]
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, Fin.card_Ioi,
    Nat.cast_sub (by omega : i.val ≤ n - 1),
    Nat.cast_sub (by have := i.isLt; omega : 1 ≤ n), Nat.cast_one]

theorem sorted_absolute_pair_sum {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x) :
    (∑ i, ∑ j, |x i - x j|) = 2 * ∑ i : Fin n, (2 * (i.val : ℝ) + 1 - n) * x i := by
  rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n => |x ij.1 - x ij.2|),
    VariogramPairWeights.symmetric_pair_sum _ (fun i j => abs_sub_comm (x i) (x j))
      (fun i => by simp)]
  congr 1
  have h : (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2), |x ij.1 - x ij.2|) =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2), (x ij.2 - x ij.1) := by
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [abs_of_nonpos (sub_nonpos.mpr (hx (Finset.mem_filter.mp hij).2.le)), neg_sub]
  rw [h, Finset.sum_sub_distrib, strict_upper_right, strict_upper_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

end GeoLean.Statistics.OrderedEnsembleMoments
