import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Exact prefix sums and conditional enclosures for signed slab increments. -/

namespace GeoLean.Numerics.SignedSlabPrefixes

open Finset
open scoped BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A truncated block of at most `width` increments ending just before `n`. -/
def blockSum (increment : ℕ → K) (n width : ℕ) : K :=
  ∑ i ∈ Ico (n - width) n, increment i

theorem blockSum_one (increment : ℕ → K) {n : ℕ} (present : 0 < n) :
    blockSum increment n 1 = increment (n - 1) := by
  have single : Ico (n - 1) n = {n - 1} := by
    ext i
    simp only [mem_Ico, mem_singleton]
    omega
  simp [blockSum, single]

theorem blockSum_complete (increment : ℕ → K) {n width : ℕ} (enough : n ≤ width) :
    blockSum increment n width = ∑ i ∈ range n, increment i := by
  simp only [blockSum, Nat.sub_eq_zero_of_le enough, range_eq_Ico]

/-- A doubling pass can join two adjacent blocks without reassociating the
physical trajectory or changing any signed increment. -/
theorem blockSum_double (increment : ℕ → K) (n width : ℕ) :
    blockSum increment n (2 * width) =
      if n ≤ width then blockSum increment n width
      else blockSum increment (n - width) width + blockSum increment n width := by
  by_cases h : n ≤ width
  · have enough : n ≤ 2 * width := by omega
    rw [if_pos h, blockSum_complete increment enough, blockSum_complete increment h]
  · rw [if_neg h]
    have start : n - width - width ≤ n - width := by omega
    have finish : n - width ≤ n := by omega
    have edge : n - width - width = n - 2 * width := by omega
    unfold blockSum
    exact (by simpa only [edge] using (Finset.sum_Ico_consecutive increment start finish).symm)

theorem sum_increments (trajectory : ℕ → K) (n : ℕ) :
    trajectory 0 + (∑ i ∈ range n, (trajectory (i + 1) - trajectory i)) = trajectory n := by
  induction n with
  | zero => simp
  | succ n previous =>
    rw [sum_range_succ, ← add_assoc, previous]
    ring

/-- Pointwise signed increment bounds imply marginal endpoint bounds on
the same trajectory, with no independence premise. -/
theorem closed_prefix_enclosure (trajectory lower upper : ℕ → K) (openingLo openingHi : K)
    (opening : openingLo ≤ trajectory 0 ∧ trajectory 0 ≤ openingHi)
    (n : ℕ)
    (covered : ∀ i < n, lower i ≤ trajectory (i + 1) - trajectory i ∧
                       trajectory (i + 1) - trajectory i ≤ upper i) :
    openingLo + (∑ i ∈ range n, lower i) ≤ trajectory n ∧
      trajectory n ≤ openingHi + (∑ i ∈ range n, upper i) := by
  have lo : (∑ i ∈ range n, lower i) ≤ ∑ i ∈ range n, (trajectory (i + 1) - trajectory i) :=
    sum_le_sum fun i hi => (covered i (mem_range.mp hi)).1
  have hi : (∑ i ∈ range n, (trajectory (i + 1) - trajectory i)) ≤ ∑ i ∈ range n, upper i :=
    sum_le_sum fun i hi => (covered i (mem_range.mp hi)).2
  exact ⟨(add_le_add opening.1 lo).trans_eq (sum_increments trajectory n),
    (sum_increments trajectory n).symm.trans_le (add_le_add opening.2 hi)⟩

end GeoLean.Numerics.SignedSlabPrefixes
