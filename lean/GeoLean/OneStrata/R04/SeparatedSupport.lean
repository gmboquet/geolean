import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Convex.Combination

/-! Conditional OneStrata R04 nonuniqueness from two original joint cells.
The verified cell roster and the positive fossil probability enclosure must
come from independent admission of the exact selected observations and law. -/
namespace GeoLean.OneStrata.R04.SeparatedSupport

open scoped BigOperators

abbrev Point := ℚ × ℚ

structure EventAge where
  intercept : ℚ
  slope : ℚ
  deriving DecidableEq, Repr

def EventAge.atPoint (age : EventAge) (point : Point) : ℚ :=
  age.intercept + age.slope * point.2

structure OriginalCell where
  history : String
  event : String
  calibrationCell : Nat
  vertices : List Point
  age : EventAge
  deriving DecidableEq, Repr

structure Mass where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Mass.PositiveBand (mass : Mass) : Prop :=
  0 < mass.lower ∧ mass.lower ≤ mass.upper ∧ mass.upper ≤ 1

instance (mass : Mass) : Decidable mass.PositiveBand := by
  unfold Mass.PositiveBand
  infer_instance

structure Witness where
  history : String
  calibrationCell : Nat
  weights : List ℚ
  fossilEventMass : Mass
  fossilObservationsComplete : Bool
  deriving DecidableEq, Repr

private def weightAt (weights : List ℚ) {n : Nat} (lengths : weights.length = n)
    (i : Fin n) : ℚ :=
  weights.get (Fin.cast lengths.symm i)

def witnessPoint (selected : OriginalCell) (witness : Witness) : Option Point :=
  if lengths : witness.weights.length = selected.vertices.length then
    let weight := weightAt witness.weights lengths
    if witness.history = selected.history ∧ witness.calibrationCell = selected.calibrationCell ∧
        selected.vertices ≠ [] ∧ (∀ i, 0 ≤ weight i) ∧ (∑ i, weight i) = 1 then
      some (∑ i, weight i • selected.vertices.get i)
    else none
  else none

/-- Exact ordered weights establish membership in their selected original
joint cell, including both the calibration and deposition coordinates. -/
theorem witnessPoint_sound {selected : OriginalCell} {witness : Witness} {point : Point}
    (accepted : witnessPoint selected witness = some point) :
    witness.history = selected.history ∧ witness.calibrationCell = selected.calibrationCell ∧
      point ∈ convexHull ℚ {vertex | vertex ∈ selected.vertices} := by
  unfold witnessPoint at accepted
  split at accepted
  · rename_i lengths
    dsimp only at accepted
    split at accepted
    · rename_i checked
      refine ⟨checked.1, checked.2.1, ?_⟩
      exact mem_convexHull_of_exists_fintype (weightAt witness.weights lengths)
        (fun i => selected.vertices.get i) checked.2.2.2.1 checked.2.2.2.2
        (fun i => List.get_mem _ _) (Option.some.inj accepted)
    · contradiction
  · contradiction

structure Scope where
  event : String
  minimumSeparation : ℚ
  releasedBandsComplete : Bool

structure PairReport where
  leftPoint : Point
  rightPoint : Point
  leftAge : ℚ
  rightAge : ℚ
  deriving DecidableEq, Repr

set_option synthInstance.maxSize 256 in
def checkPair (scope : Scope) (left right : OriginalCell) (first second : Witness) :
    Option PairReport :=
  (witnessPoint left first).bind fun leftPoint =>
    (witnessPoint right second).bind fun rightPoint =>
      let leftAge := left.age.atPoint leftPoint
      let rightAge := right.age.atPoint rightPoint
      if (left.event = scope.event ∧ right.event = scope.event) ∧
          (left.history ≠ right.history ∧ left.age ≠ right.age) ∧
          (scope.releasedBandsComplete = true ∧
           first.fossilObservationsComplete = true ∧ second.fossilObservationsComplete = true) ∧
          (first.fossilEventMass.PositiveBand ∧ second.fossilEventMass.PositiveBand) ∧
          0 < scope.minimumSeparation ∧ scope.minimumSeparation ≤ |leftAge - rightAge| then
        some ⟨leftPoint, rightPoint, leftAge, rightAge⟩
      else none

/-- Two distinct registered event functions have genuinely distinct,
separated feasible ages, with positively supported common observations. -/
theorem checkedNonunique {scope : Scope} {left right : OriginalCell} {first second : Witness}
    {report : PairReport} (accepted : checkPair scope left right first second = some report) :
    (left.event = scope.event ∧ right.event = scope.event) ∧
    (left.history ≠ right.history ∧ left.age ≠ right.age) ∧
    (report.leftPoint ∈ convexHull ℚ {vertex | vertex ∈ left.vertices} ∧
      report.rightPoint ∈ convexHull ℚ {vertex | vertex ∈ right.vertices}) ∧
    (report.leftAge = left.age.atPoint report.leftPoint ∧ report.rightAge = right.age.atPoint report.rightPoint) ∧
    (scope.releasedBandsComplete = true ∧ first.fossilObservationsComplete = true ∧
      second.fossilObservationsComplete = true) ∧
    (first.fossilEventMass.PositiveBand ∧ second.fossilEventMass.PositiveBand) ∧
    0 < scope.minimumSeparation ∧ scope.minimumSeparation ≤ |report.leftAge - report.rightAge| ∧
    report.leftAge ≠ report.rightAge := by
  simp only [checkPair, Option.bind_eq_some_iff] at accepted
  obtain ⟨leftPoint, leftChecked, rightPoint, rightChecked, accepted⟩ := accepted
  split at accepted
  · rename_i checked
    obtain ⟨sameEvent, distinct, complete, mass, positive, separated⟩ := checked
    have reportShape := Option.some.inj accepted
    subst report
    refine ⟨sameEvent, distinct, ⟨(witnessPoint_sound leftChecked).2.2, (witnessPoint_sound rightChecked).2.2⟩,
      ⟨rfl, rfl⟩, complete, mass, positive, separated, ?_⟩
    intro collapsed
    change left.age.atPoint leftPoint = right.age.atPoint rightPoint at collapsed
    rw [collapsed, sub_self, abs_zero] at separated
    exact (not_le_of_gt positive) separated
  · contradiction

end GeoLean.OneStrata.R04.SeparatedSupport
