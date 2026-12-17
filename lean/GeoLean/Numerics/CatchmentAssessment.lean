import Mathlib.Tactic

/-! Balance, error transport and support for the GC040 campaign. -/
namespace GeoLean.Numerics.CatchmentAssessment

/-- Two Euler images use the same rate over the same interval. Averaging
the opening and second image charges the precipitation only once. -/
theorem two_stage_balance {x y z supply loss₁ loss₂ : ℚ}
    (first : y - x = supply - loss₁)
    (second : z - y = supply - loss₂) :
    (x + z)/2 - x = supply - (loss₁ + loss₂)/2 := by
  linarith

theorem two_stage_positive {x z capacity : ℚ}
    (a : 0 ≤ x) (b : x ≤ capacity) (c : 0 ≤ z) (d : z ≤ capacity) :
    0 ≤ (x + z)/2 ∧ (x + z)/2 ≤ capacity := by
  constructor <;> linarith

/-- A conservative transfer of an existing component error bound.
No assertion about asymptotic order follows. -/
theorem transfer_error {exactValue first revised radius : ℚ}
    (prior : |first - exactValue| ≤ radius) :
    |revised - exactValue| ≤ radius + |revised - first| := by
  rw [show revised - exactValue = (first - exactValue) + (revised - first) by ring]
  exact (abs_add_le _ _).trans (add_le_add prior le_rfl)

/-- A claimed first maximum must exceed every earlier lower bound,
including at a flat crest. A later tie is permissible. -/
theorem possible_first {early peak later lo₁ hi lo₂ : ℚ}
    (before : early < peak) (after : later ≤ peak)
    (a : lo₁ ≤ early) (b : peak ≤ hi) (c : lo₂ ≤ later) :
    lo₁ < hi ∧ lo₂ ≤ hi := by
  exact ⟨lt_of_le_of_lt a (lt_of_lt_of_le before b), c.trans (after.trans b)⟩

theorem signed_error {prediction observation lo hi : ℚ}
    (a : lo ≤ observation) (b : observation ≤ hi) :
    prediction - hi ≤ prediction - observation ∧
    prediction - observation ≤ prediction - lo := by
  constructor <;> linarith

end GeoLean.Numerics.CatchmentAssessment
