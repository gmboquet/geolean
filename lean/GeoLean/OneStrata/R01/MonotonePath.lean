import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! Finite monotone section inference for OneStrata R01.

Age bins increase in Ma. A path from a lower to a higher horizon may stay
at its age or move to a younger bin. The mass at a selected horizon is the
product of its forward weight and the backward weight of later horizons.
-/
namespace GeoLean.OneStrata.R01.MonotonePath

open scoped BigOperators

variable {bins : ℕ}

abbrev Weights (bins : ℕ) := Fin bins → ℝ

noncomputable def atLeast (weight : Weights bins) (bin : Fin bins) : ℝ :=
  ∑ older ∈ Finset.univ.filter (bin ≤ ·), weight older

noncomputable def atMost (weight : Weights bins) (bin : Fin bins) : ℝ :=
  ∑ younger ∈ Finset.univ.filter (· ≤ bin), weight younger

/-- Extend the weighted prefix by one horizon. -/
noncomputable def forwardStep (previous horizon : Weights bins) : Weights bins :=
  fun bin => horizon bin * atLeast previous bin

/-- Extend the tail backward across one horizon. The current bin's own
likelihood is already in its forward weight. -/
noncomputable def backwardStep (horizon tail : Weights bins) : Weights bins :=
  fun bin => atMost (fun next => horizon next * tail next) bin

theorem cut_move (previous horizon tail : Weights bins) :
    (∑ bin, forwardStep previous horizon bin * tail bin) =
      ∑ bin, previous bin * backwardStep horizon tail bin := by
  unfold forwardStep backwardStep atLeast atMost
  simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro older _
  apply Finset.sum_congr rfl
  intro younger _
  by_cases ordered : younger ≤ older
  · simp [ordered, mul_assoc, mul_left_comm]
  · simp [ordered]

noncomputable def backwardTail : List (Weights bins) → Weights bins
  | [] => fun _ => 1
  | horizon :: tail => backwardStep horizon (backwardTail tail)

noncomputable def totalPathWeight (forwardMass : Weights bins)
    (remaining : List (Weights bins)) : ℝ :=
  ∑ bin, (remaining.foldl forwardStep forwardMass) bin

/-- The forward total equals the sum of masses from any prefix and its
matching suffix. In both calculations the head of `remaining` is the
first higher horizon. -/
theorem total_eq_cut (forwardMass : Weights bins) (remaining : List (Weights bins)) :
    totalPathWeight forwardMass remaining = ∑ bin, forwardMass bin * backwardTail remaining bin := by
  induction remaining generalizing forwardMass with
  | nil => simp [totalPathWeight, backwardTail]
  | cons horizon tail ih =>
      change totalPathWeight (forwardStep forwardMass horizon) tail = _
      rw [ih]
      exact cut_move forwardMass horizon (backwardTail tail)

noncomputable def massAt (forwardMass : Weights bins) (remaining : List (Weights bins))
    (selected : Fin bins) : ℝ :=
  totalPathWeight (fun bin => if bin = selected then forwardMass bin else 0) remaining

/-- Conditioning by retaining only the selected bin in the forward vector
gives the same unnormalized weight as the local forward/backward product. -/
theorem massAt_eq_product (forwardMass : Weights bins) (remaining : List (Weights bins))
    (selected : Fin bins) :
    massAt forwardMass remaining selected = forwardMass selected * backwardTail remaining selected := by
  rw [massAt, total_eq_cut]
  simp [ite_mul]

theorem sum_normalized_masses (forwardMass : Weights bins) (remaining : List (Weights bins))
    (positive : 0 < totalPathWeight forwardMass remaining) :
    (∑ bin, massAt forwardMass remaining bin / totalPathWeight forwardMass remaining) = 1 := by
  simp only [massAt_eq_product, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← total_eq_cut, mul_inv_cancel₀ (ne_of_gt positive)]

end GeoLean.OneStrata.R01.MonotonePath
