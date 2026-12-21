import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Convex.Combination

/-! Rational convex combinations and separation of possible values.
Membership in a convex hull alone does not determine a unique readout. -/
namespace GeoLean.Geometry.ConvexWitness

open scoped BigOperators

abbrev Point := ℚ × ℚ

/-- Nonnegative weights with unit sum witness membership in a finite hull. -/
theorem weightedPoint_mem (vertices : List Point) (weight : Fin vertices.length → ℚ)
    (nonnegative : ∀ i, 0 ≤ weight i) (unitMass : (∑ i, weight i) = 1) :
    (∑ i, weight i • vertices.get i) ∈ convexHull ℚ {v | v ∈ vertices} := by
  exact mem_convexHull_of_exists_fintype weight (fun i => vertices.get i)
    nonnegative unitMass (fun i => List.get_mem _ _) rfl

/-- Two separated evaluations on feasible points rule out a constant value
on the feasible set. The functions and the separation must use the same units. -/
theorem nonconstant_of_separated {support : Set Point} {left right : Point}
    (readout : Point → ℚ) (a : left ∈ support) (b : right ∈ support)
    {gap : ℚ} (positive : 0 < gap) (separation : gap ≤ |readout left - readout right|) :
    ¬ ∃ value : ℚ, ∀ p ∈ support, readout p = value := by
  rintro ⟨value, fixed⟩
  rw [fixed left a, fixed right b, sub_self, abs_zero] at separation
  exact (not_le_of_gt positive) separation

end GeoLean.Geometry.ConvexWitness
