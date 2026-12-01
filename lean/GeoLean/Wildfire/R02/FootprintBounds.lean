import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Order.Ring.Rat

/-! Weighted area bounds for the registered three-state Wildfire footprint. -/

namespace GeoLean.Wildfire.R02.FootprintBounds

inductive State where
  | inside
  | outside
  | unresolved
  deriving DecidableEq, Repr

structure Cell where
  weight : ℚ
  forecast : State
  observation : State
  deriving DecidableEq, Repr

structure RealizedCell where
  reported : Cell
  forecastInside : Bool
  observedInside : Bool

def State.admits (state : State) (insideCell : Bool) : Prop :=
  match state with
  | .inside => insideCell = true
  | .outside => insideCell = false
  | .unresolved => True

def RealizedCell.valid (cell : RealizedCell) : Prop :=
  0 ≤ cell.reported.weight ∧ cell.reported.forecast.admits cell.forecastInside ∧
    cell.reported.observation.admits cell.observedInside

def sumArea {α : Type} (weight : α → ℚ) (included : α → Bool) (rows : List α) : ℚ :=
  (rows.map fun row => if included row then weight row else 0).sum

private theorem sumArea_mono {α : Type} (rows : List α) (weight : α → ℚ)
    (left right : α → Bool) (nonneg : ∀ x ∈ rows, 0 ≤ weight x)
    (subset : ∀ x ∈ rows, left x = true → right x = true) :
    sumArea weight left rows ≤ sumArea weight right rows := by
  induction rows with
  | nil => simp [sumArea]
  | cons x xs ih =>
    have tail := ih (fun y hy => nonneg y (List.mem_cons_of_mem x hy))
      (fun y hy => subset y (List.mem_cons_of_mem x hy))
    have head : (if left x then weight x else 0) ≤ (if right x then weight x else 0) := by
      cases l : left x
      · cases right x
        · simp
        · simpa using nonneg x (by simp)
      · simp [subset x (by simp) l]
    exact add_le_add head tail

private theorem sumArea_nonneg {α : Type} {rows : List α} {weight : α → ℚ}
    (predicate : α → Bool) (nonneg : ∀ x ∈ rows, 0 ≤ weight x) :
    0 ≤ sumArea weight predicate rows := by
  have h := sumArea_mono rows weight (fun _ => false) predicate nonneg (by simp)
  simpa [sumArea, List.map_const', List.sum_replicate] using h

private theorem sumArea_map {α β : Type} {rows : List α} (project : α → β)
    (weight : β → ℚ) (predicate : β → Bool) :
    sumArea weight predicate (rows.map project) =
      sumArea (weight ∘ project) (predicate ∘ project) rows := by
  simp [sumArea, List.map_map, Function.comp_def]

def guaranteedIntersection (cell : Cell) : Bool :=
  cell.forecast == .inside && cell.observation == .inside

def possibleIntersection (cell : Cell) : Bool :=
  cell.forecast != .outside && cell.observation != .outside

def possibleUnion (cell : Cell) : Bool :=
  cell.forecast != .outside || cell.observation != .outside

def guaranteedMissed (cell : Cell) : Bool :=
  cell.forecast == .outside && cell.observation == .inside

def possibleMissed (cell : Cell) : Bool :=
  cell.forecast != .inside && cell.observation != .outside

def guaranteedExtra (cell : Cell) : Bool :=
  cell.forecast == .inside && cell.observation == .outside

def possibleExtra (cell : Cell) : Bool :=
  cell.forecast != .outside && cell.observation != .inside

def actualIntersection (cell : RealizedCell) : Bool :=
  cell.forecastInside && cell.observedInside

def actualUnion (cell : RealizedCell) : Bool :=
  cell.forecastInside || cell.observedInside

def actualMissed (cell : RealizedCell) : Bool :=
  !cell.forecastInside && cell.observedInside

def actualExtra (cell : RealizedCell) : Bool :=
  cell.forecastInside && !cell.observedInside

def unresolvedObservation (cell : Cell) : Bool :=
  cell.observation == .unresolved

private theorem completion_order {cell : RealizedCell} (valid : cell.valid) :
    (guaranteedIntersection cell.reported = true → actualIntersection cell = true) ∧
    (actualIntersection cell = true → possibleIntersection cell.reported = true) ∧
    (actualUnion cell = true → possibleUnion cell.reported = true) ∧
    (guaranteedMissed cell.reported = true → actualMissed cell = true) ∧
    (actualMissed cell = true → possibleMissed cell.reported = true) ∧
    (guaranteedExtra cell.reported = true → actualExtra cell = true) ∧
    (actualExtra cell = true → possibleExtra cell.reported = true) := by
  rcases cell with ⟨⟨w, f, o⟩, x, y⟩
  cases f <;> cases o <;> cases x <;> cases y <;>
    simp_all [RealizedCell.valid, State.admits, guaranteedIntersection, actualIntersection,
      possibleIntersection, actualUnion, possibleUnion, guaranteedMissed, actualMissed,
      possibleMissed, guaranteedExtra, actualExtra, possibleExtra]

private theorem actual_union_partition (rows : List RealizedCell) :
    sumArea (fun row => row.reported.weight) actualUnion rows =
      sumArea (fun row => row.reported.weight) actualIntersection rows +
        (sumArea (fun row => row.reported.weight) actualMissed rows +
          sumArea (fun row => row.reported.weight) actualExtra rows) := by
  induction rows with
  | nil => simp [sumArea]
  | cons row rest ih =>
    rcases row with ⟨cell, x, y⟩
    cases x <;> cases y <;>
      simp [sumArea, actualUnion, actualIntersection, actualMissed, actualExtra] at ih ⊢ <;>
      linarith

def iou (overlap union : ℚ) : ℚ :=
  if union = 0 then 1 else overlap / union

private theorem lower_iou {low intersection union possible : ℚ}
    (hLow : 0 ≤ low) (lowLe : low ≤ intersection)
    (iLe : intersection ≤ union) (uLe : union ≤ possible) :
    iou low possible ≤ iou intersection union := by
  have hUnion : 0 ≤ union := hLow.trans (lowLe.trans iLe)
  by_cases possibleZero : possible = 0
  · have unionZero : union = 0 := le_antisymm (possibleZero ▸ uLe) hUnion
    simp [iou, possibleZero, unionZero]
  · have hPossible : 0 < possible := lt_of_le_of_ne (hUnion.trans uLe) (Ne.symm possibleZero)
    by_cases unionZero : union = 0
    · rw [iou, if_neg possibleZero, iou, if_pos unionZero]
      exact (div_le_iff₀ hPossible).2 (by linarith)
    · have hUnionPos : 0 < union := lt_of_le_of_ne hUnion (Ne.symm unionZero)
      rw [iou, if_neg possibleZero, iou, if_neg unionZero]
      exact (div_le_div_iff₀ hPossible hUnionPos).2
        ((mul_le_mul_of_nonneg_right lowLe hUnion).trans
          (mul_le_mul_of_nonneg_left uLe (hLow.trans lowLe)))

private theorem upper_iou {intersection maximum definite actual : ℚ}
    (hIntersection : 0 ≤ intersection) (iLe : intersection ≤ maximum)
    (hDefinite : 0 ≤ definite) (dLe : definite ≤ actual) :
    iou intersection (intersection + actual) ≤ iou maximum (maximum + definite) := by
  have hMaximum : 0 ≤ maximum := hIntersection.trans iLe
  have hActual : 0 ≤ actual := hDefinite.trans dLe
  have hUnion := add_nonneg hIntersection hActual
  have hUpper := add_nonneg hMaximum hDefinite
  by_cases upperZero : maximum + definite = 0
  · rw [show iou maximum (maximum + definite) = 1 by simp [iou, upperZero]]
    by_cases unionZero : intersection + actual = 0
    · simp [iou, unionZero]
    · rw [iou, if_neg unionZero]
      exact (div_le_iff₀ (lt_of_le_of_ne hUnion (Ne.symm unionZero))).2 (by linarith)
  · have hUpperPos := lt_of_le_of_ne hUpper (Ne.symm upperZero)
    by_cases unionZero : intersection + actual = 0
    · rw [iou, if_pos unionZero, iou, if_neg upperZero]
      exact (le_div_iff₀ hUpperPos).2 (by linarith)
    · have hUnionPos := lt_of_le_of_ne hUnion (Ne.symm unionZero)
      rw [iou, if_neg unionZero, iou, if_neg upperZero]
      apply (div_le_div_iff₀ hUnionPos hUpperPos).2
      have claim : intersection * definite ≤ maximum * actual :=
        (mul_le_mul_of_nonneg_right iLe hDefinite).trans
          (mul_le_mul_of_nonneg_left dLe hMaximum)
      linarith only [claim]

structure Report where
  iouLower : ℚ
  iouUpper : ℚ
  missedLower : ℚ
  missedUpper : ℚ
  extraLower : ℚ
  extraUpper : ℚ
  unresolvedObservationArea : ℚ
  deriving DecidableEq, Repr

def compare (cells : List Cell) : Report :=
  let area := fun p => sumArea Cell.weight p cells
  ⟨iou (area guaranteedIntersection) (area possibleUnion),
    iou (area possibleIntersection)
      (area possibleIntersection + (area guaranteedMissed + area guaranteedExtra)),
    area guaranteedMissed, area possibleMissed, area guaranteedExtra, area possibleExtra,
    area unresolvedObservation⟩

/-- Each distinct physical completion is enclosed by the same published bounds.
    Unresolved observation area measures the published unknown cells themselves. -/
theorem compare_encloses (rows : List RealizedCell)
    (valid : ∀ row ∈ rows, row.valid) :
    let reported := compare (rows.map RealizedCell.reported)
    let area := fun p => sumArea (fun row : RealizedCell => row.reported.weight) p rows
    let observedIoU := iou (area actualIntersection) (area actualUnion)
    reported.iouLower ≤ observedIoU ∧ observedIoU ≤ reported.iouUpper ∧
      reported.missedLower ≤ area actualMissed ∧ area actualMissed ≤ reported.missedUpper ∧
      reported.extraLower ≤ area actualExtra ∧ area actualExtra ≤ reported.extraUpper ∧
      reported.unresolvedObservationArea = area (unresolvedObservation ∘ RealizedCell.reported) := by
  intro report area observedIoU
  have nonneg : ∀ row ∈ rows, 0 ≤ row.reported.weight := fun row inRows => (valid row inRows).1
  have bound (p q : RealizedCell → Bool) (subset : ∀ row ∈ rows, p row = true → q row = true) :
      area p ≤ area q := sumArea_mono rows _ _ _ nonneg subset
  have zeroLe (p : RealizedCell → Bool) : 0 ≤ area p := sumArea_nonneg p nonneg
  have lowI := bound (guaranteedIntersection ∘ RealizedCell.reported) actualIntersection
    (fun row h => (completion_order (valid row h)).1)
  have highI := bound actualIntersection (possibleIntersection ∘ RealizedCell.reported)
    (fun row h => (completion_order (valid row h)).2.1)
  have highU := bound actualUnion (possibleUnion ∘ RealizedCell.reported)
    (fun row h => (completion_order (valid row h)).2.2.1)
  have lowM := bound (guaranteedMissed ∘ RealizedCell.reported) actualMissed
    (fun row h => (completion_order (valid row h)).2.2.2.1)
  have highM := bound actualMissed (possibleMissed ∘ RealizedCell.reported)
    (fun row h => (completion_order (valid row h)).2.2.2.2.1)
  have lowE := bound (guaranteedExtra ∘ RealizedCell.reported) actualExtra
    (fun row h => (completion_order (valid row h)).2.2.2.2.2.1)
  have highE := bound actualExtra (possibleExtra ∘ RealizedCell.reported)
    (fun row h => (completion_order (valid row h)).2.2.2.2.2.2)
  have union := actual_union_partition rows
  change area actualUnion = area actualIntersection + (area actualMissed + area actualExtra) at union
  have low := lower_iou (zeroLe _) lowI
    (show area actualIntersection ≤ area actualUnion by
      rw [union]
      linarith only [zeroLe actualMissed, zeroLe actualExtra]) highU
  have high := upper_iou (zeroLe _) highI
    (add_nonneg (zeroLe _) (zeroLe _)) (add_le_add lowM lowE)
  dsimp [report, observedIoU, compare]
  simp only [sumArea_map]
  exact ⟨low, by rwa [union], lowM, highM, lowE, highE, rfl⟩

#print axioms compare_encloses

end GeoLean.Wildfire.R02.FootprintBounds
