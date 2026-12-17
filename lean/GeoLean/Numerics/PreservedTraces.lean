import Mathlib.Tactic

namespace GeoLean.Numerics.PreservedTraces

def loss (occupancy first second : ℚ) :=
  (1-occupancy*first)^2 + (occupancy*second)^2

theorem reversal :
    loss (3/4) (1/2) (3/4) < loss (1/4) (1/2) (3/4) ∧
    loss (1/4) (1/4) (3/4) < loss (3/4) (1/4) (3/4) := by
  norm_num [loss]

theorem order_not_robust (u v a b : ℚ) (hu : u < v) (ha : b < a) :
    ¬ ((u < v ∧ a < b) ∨ (v < u ∧ b < a)) := by
  rintro (h | h)
  · exact (not_lt.mpr ha.le) h.2
  · exact (not_lt.mpr hu.le) h.1

theorem touching (u v a b : ℚ) (left : u ≤ a) (right : a ≤ v) (h : a ≤ b) :
    ¬ (v < a ∨ b < u) := by
  intro bad
  rcases bad with firstCase | secondCase <;> linarith

theorem nonidentification (u v : ℚ) : u*0 = v*0 := by simp

theorem shared_date (o e u v : ℚ) :
    (e+v) - (o+u) = e-o+(v-u) := by ring

end GeoLean.Numerics.PreservedTraces
