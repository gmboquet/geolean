import Mathlib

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

end GeoLean.Numerics.BoundedIncrementProjection
