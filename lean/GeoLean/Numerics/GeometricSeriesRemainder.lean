import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Remainder bounds for nonnegative series

An eventual bound on successive terms by a fixed ratio below one gives
an error bound from the first omitted term.
-/

namespace GeoLean.Numerics.GeometricSeriesRemainder

open scoped BigOperators

theorem term_bound (term : ℕ → ℝ) (n : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ k, n ≤ k → term (k + 1) ≤ q * term k) (k : ℕ) :
    term (k + n) ≤ term n * q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hstep (k + n) (by omega)
    rw [show k + n + 1 = k + 1 + n by omega] at h
    calc
      term (k + 1 + n) ≤ q * term (k + n) := h
      _ ≤ q * (term n * q ^ k) := mul_le_mul_of_nonneg_left ih hq
      _ = term n * q ^ (k + 1) := by rw [pow_succ]; ring

theorem partial_sum_remainder (term : ℕ → ℝ) (hs : Summable term)
    (hnonneg : ∀ k, 0 ≤ term k) (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hstep : ∀ k, n ≤ k → term (k + 1) ≤ q * term k) :
    0 ≤ (∑' k, term k) - (∑ k ∈ Finset.range n, term k) ∧
      (∑' k, term k) - (∑ k ∈ Finset.range n, term k) ≤ term n / (1 - q) := by
  have htail : Summable (fun k => term (k + n)) := (summable_nat_add_iff n).2 hs
  have hgeom : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq hq'
  have heq := hs.sum_add_tsum_nat_add n
  have hdiff : (∑' k, term k) - (∑ k ∈ Finset.range n, term k) =
      ∑' k, term (k + n) := by rw [← heq, add_sub_cancel_left]
  rw [hdiff]
  refine ⟨tsum_nonneg fun k => hnonneg (k + n), ?_⟩
  calc
    _ ≤ ∑' k : ℕ, term n * q ^ k := htail.tsum_le_tsum (term_bound term n hq hstep) (hgeom.mul_left _)
    _ = term n / (1 - q) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq', div_eq_mul_inv]

end GeoLean.Numerics.GeometricSeriesRemainder
