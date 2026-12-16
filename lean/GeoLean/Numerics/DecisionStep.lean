import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Conditional transfer between a numerical state, its exact step map
and an observation. Construction of the step map, its stability and the
two defects are caller premises. No assumption about physical fit. -/
namespace GeoLean.Numerics.DecisionStep

theorem transfer {F : ℝ → ℝ} {x u y v a e d r b : ℝ}
    (nonneg : 0 ≤ a) (opening : |x - u| ≤ e)
    (stable : |F x - F u| ≤ a * |x - u|)
    (defect : |y - F x| ≤ d) (solve : |F u - v| ≤ r)
    (limit : d + a * e + r ≤ b) :
    |y - v| ≤ b := by
  calc
    |y - v| = |(y - F x) + (F x - F u) + (F u - v)| := by congr 1 <;> ring
    _ ≤ |(y - F x) + (F x - F u)| + |F u - v| := abs_add_le _ _
    _ ≤ (|y - F x| + |F x - F u|) + r := add_le_add (abs_add_le _ _) solve
    _ ≤ d + a * e + r :=
      add_le_add (add_le_add defect (le_trans stable (mul_le_mul_of_nonneg_left opening nonneg))) le_rfl
    _ ≤ b := limit

theorem below {x c r t : ℝ} (bound : |x - c| ≤ r) (margin : c + r ≤ t) :
    x ≤ t := by
  linarith [(abs_le.mp bound).2]

theorem above {x c r t : ℝ} (bound : |x - c| ≤ r) (margin : t ≤ c - r) :
    t ≤ x := by
  linarith [(abs_le.mp bound).1]

theorem missesBelow {x c r t : ℝ} (bound : |x - c| ≤ r) (margin : t < c - r) :
    t < x := by
  linarith [(abs_le.mp bound).1]

theorem missesAbove {x c r t : ℝ} (bound : |x - c| ≤ r) (margin : c + r < t) :
    x < t := by
  linarith [(abs_le.mp bound).2]

/-- Opposite decisions are consistent with this error interval alone.
The endpoints need not both be attainable by a given physical solution. -/
theorem spansBelow {c r t : ℝ} (low : c - r ≤ t) (high : t < c + r) :
    ∃ a b : ℝ, |a - c| ≤ r ∧ |b - c| ≤ r ∧ a ≤ t ∧ t < b := by
  refine ⟨c - r, c + r, ?_, ?_, low, high⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem spansAbove {c r t : ℝ} (low : c - r < t) (high : t ≤ c + r) :
    ∃ a b : ℝ, |a - c| ≤ r ∧ |b - c| ≤ r ∧ a < t ∧ t ≤ b := by
  refine ⟨c - r, c + r, ?_, ?_, low, high⟩ <;> rw [abs_le] <;> constructor <;> linarith

end GeoLean.Numerics.DecisionStep
