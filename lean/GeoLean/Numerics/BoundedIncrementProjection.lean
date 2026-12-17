import Mathlib
import GeoLean.Numerics.OneSidedPathClosure

/-! # Projection of closed bounded increments

State variables may represent an inventory and increment bounds its signed
accumulation. A backward pass projects a covered interval onto the preceding
state. Eliminating an interior state keeps both induced endpoint constraints
and the total increment.
-/

namespace GeoLean.Numerics.BoundedIncrementProjection

/-- A closed state reachable from the next interval is precisely in its
backward image by the bounded increment. -/
theorem predecessor_projection {x nextLow nextHigh incLow incHigh : ℝ}
    (hnext : nextLow ≤ nextHigh) (hinc : incLow ≤ incHigh) :
    (∃ y : ℝ, nextLow ≤ y ∧ y ≤ nextHigh ∧ incLow ≤ y - x ∧ y - x ≤ incHigh) ↔
      nextLow - incHigh ≤ x ∧ x ≤ nextHigh - incLow := by
  constructor
  · rintro ⟨y, hy₁, hy₂, hy₃, hy₄⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx₁, hx₂⟩
    have h₁ : nextLow ≤ x + incHigh := by linarith
    have h₂ : x + incLow ≤ nextHigh := by linarith
    refine ⟨max nextLow (x + incLow), le_max_left _ _, max_le hnext h₂, ?_, ?_⟩
    · have hh := le_max_right nextLow (x + incLow)
      linarith
    · have hh : max nextLow (x + incLow) ≤ x + incHigh :=
        max_le h₁ (add_le_add_left hinc x)
      linarith

/-- Exact elimination of a state constrained by its own interval and by
adjacent increment intervals. Both induced endpoint intervals are needed. -/
theorem interior_elimination {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x z a b c d lower upper : K}
    (hab : a ≤ b) (hcd : c ≤ d) (hbox : lower ≤ upper) :
    (∃ y : K, lower ≤ y ∧ y ≤ upper ∧ a ≤ y - x ∧ y - x ≤ b ∧
        c ≤ z - y ∧ z - y ≤ d) ↔
      (lower - b ≤ x ∧ x ≤ upper - a) ∧
      (lower + c ≤ z ∧ z ≤ upper + d) ∧
      (a + c ≤ z - x ∧ z - x ≤ b + d) := by
  constructor
  · rintro ⟨y, hy₁, hy₂, hy₃, hy₄, hy₅, hy₆⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx₁, hx₂⟩, ⟨hz₁, hz₂⟩, ⟨hδ₁, hδ₂⟩⟩
    let y := max lower (max (x + a) (z - d))
    have h₁ : lower ≤ y := le_max_left _ _
    have h₂ : y ≤ upper := max_le hbox (max_le (by linarith) (by linarith))
    have h₃ : x + a ≤ y := le_trans (le_max_left _ _) (le_max_right _ _)
    have h₄ : y ≤ x + b := max_le (by linarith) (max_le (by linarith) (by linarith))
    have h₅ : y ≤ z - c := max_le (by linarith) (max_le (by linarith) (by linarith))
    have h₆ : z - d ≤ y := le_trans (le_max_right _ _) (le_max_right _ _)
    exact ⟨y, h₁, h₂, by linarith, by linarith, by linarith, by linarith⟩

section AdjacentMarginals

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The image of two independent face intervals under right minus left,
intersected with the declared increment interval. -/
theorem box_difference_intersection {leftLo leftHi rightLo rightHi incLo incHi d : K}
    (leftOrdered : leftLo ≤ leftHi) (rightOrdered : rightLo ≤ rightHi) :
    (∃ x y : K, leftLo ≤ x ∧ x ≤ leftHi ∧ rightLo ≤ y ∧ y ≤ rightHi ∧
      incLo ≤ d ∧ d ≤ incHi ∧ y - x = d) ↔
      max incLo (rightLo - leftHi) ≤ d ∧ d ≤ min incHi (rightHi - leftLo) := by
  constructor
  · rintro ⟨x, y, xl, xh, yl, yh, il, ih, diff⟩
    exact ⟨max_le il (by linarith), le_min ih (by linarith)⟩
  · rintro ⟨lower, upper⟩
    have lowDiff : rightLo - leftHi ≤ d := le_trans (le_max_right _ _) lower
    have highDiff : d ≤ rightHi - leftLo := le_trans upper (min_le_right _ _)
    let x := max leftLo (rightLo - d)
    have leftLower : leftLo ≤ x := le_max_left _ _
    have leftUpper : x ≤ leftHi := max_le leftOrdered (by linarith)
    have rightLower : rightLo ≤ x + d := by
      have cross : rightLo - d ≤ x := le_max_right _ _
      linarith
    have rightUpper : x + d ≤ rightHi := by
      have cap : x ≤ rightHi - d := max_le (by linarith) (by linarith)
      linarith
    exact ⟨x, x + d, leftLower, leftUpper, rightLower, rightUpper,
      le_trans (le_max_left _ _) lower, le_trans upper (min_le_left _ _), by ring⟩

/-- Complete path admissibility for the state and adjacent step predicates.
A finite chain can take the predicates to be unconstrained beyond its end. -/
def ChainAdmissible (state : ℕ → K → Prop) (step : ℕ → K → K → Prop)
    (path : ℕ → K) : Prop :=
  (∀ i, state i (path i)) ∧ (∀ i, step i (path i) (path (i + 1)))

/-- A difference in the intersected band is realized by one complete path.
Retain the prefix of a complete witness for the selected left value and the
suffix of a complete witness for the selected right value. They join using
the declared adjacent increment constraint. -/
theorem adjacent_increment_marginal
    {state : ℕ → K → Prop} {step : ℕ → K → K → Prop} {k : ℕ}
    {leftLo leftHi rightLo rightHi incLo incHi d : K}
    (leftOrdered : leftLo ≤ leftHi) (rightOrdered : rightLo ≤ rightHi)
    (leftMarginal : ∀ x, (∃ path, ChainAdmissible state step path ∧ path k = x) ↔
      leftLo ≤ x ∧ x ≤ leftHi)
    (rightMarginal : ∀ y, (∃ path, ChainAdmissible state step path ∧ path (k + 1) = y) ↔
      rightLo ≤ y ∧ y ≤ rightHi)
    (cutStep : ∀ x y, step k x y ↔ incLo ≤ y - x ∧ y - x ≤ incHi) :
    (∃ path, ChainAdmissible state step path ∧ path (k + 1) - path k = d) ↔
      max incLo (rightLo - leftHi) ≤ d ∧ d ≤ min incHi (rightHi - leftLo) := by
  constructor
  · rintro ⟨path, admitted, diff⟩
    obtain ⟨xl, xh⟩ := (leftMarginal (path k)).mp ⟨path, admitted, rfl⟩
    obtain ⟨yl, yh⟩ := (rightMarginal (path (k + 1))).mp ⟨path, admitted, rfl⟩
    have middle := (cutStep _ _).mp (admitted.2 k)
    rw [diff] at middle
    exact (box_difference_intersection leftOrdered rightOrdered).mp
      ⟨path k, path (k + 1), xl, xh, yl, yh, middle.1, middle.2, diff⟩
  · intro target
    obtain ⟨x, y, xl, xh, yl, yh, il, ih, diff⟩ :=
      (box_difference_intersection leftOrdered rightOrdered).mpr target
    obtain ⟨p, hp, leftValue⟩ := (leftMarginal x).mpr ⟨xl, xh⟩
    obtain ⟨q, hq, rightValue⟩ := (rightMarginal y).mpr ⟨yl, yh⟩
    have bridge : step k (p k) (q (k + 1)) := by
      apply (cutStep _ _).mpr
      rw [leftValue, rightValue, diff]
      exact ⟨il, ih⟩
    obtain ⟨r, states, steps, keepLeft, keepRight⟩ :=
      GeoLean.Numerics.OneSidedPathClosure.splice_adjacent
        (fun i _ => hp.1 i) (fun i _ => hq.1 i)
        (fun i _ => hp.2 i) (fun i _ => hq.2 i) bridge
    refine ⟨r, ⟨states, steps⟩, ?_⟩
    rw [keepRight (k + 1) (Nat.lt_succ_self k), keepLeft k le_rfl, leftValue, rightValue]
    exact diff

end AdjacentMarginals

end GeoLean.Numerics.BoundedIncrementProjection
