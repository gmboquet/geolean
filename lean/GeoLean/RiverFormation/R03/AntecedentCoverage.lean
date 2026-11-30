import Init.Data.List.Count
import Init.Data.String.Basic

/-!
# Antecedent ground-return coverage

The bitmap records point-return evidence on a host-selected grid. `g` records at least one
classified ground return, `r` records returns with no classified ground return, and `.` records
no returns. The checker consumes the projected bitmap. Physical survey coverage and channel
state require separate evidence.
-/

namespace GeoLean.RiverFormation.R03.AntecedentCoverage

private def splitRows : (chars reversedRow : List Char) → List (List Char)
  | [], [] => []
  | [], reversedRow => [reversedRow.reverse]
  | '\n' :: rest, reversedRow => reversedRow.reverse :: splitRows rest []
  | char :: rest, reversedRow => splitRows rest (char :: reversedRow)

/-- Split the LF-separated bitmap, allowing one terminal LF. -/
def bitmapRows (raw : String) : List (List Char) :=
  splitRows raw.toList []

private def validCell (cell : Char) : Bool :=
  cell == '.' || cell == 'r' || cell == 'g'

/-- Check positive rectangular dimensions, the exact cell alphabet, and the three counts. -/
def check (raw : String) (columns rows expectedDot expectedReturnsOnly expectedGround : Nat) :
    Bool :=
  let parsed := bitmapRows raw
  let cells := parsed.flatten
  decide (0 < columns ∧ 0 < rows ∧ parsed.length = rows ∧
    parsed.all (fun row => row.length == columns && row.all validCell) = true ∧
    cells.count '.' = expectedDot ∧ cells.count 'r' = expectedReturnsOnly ∧
    cells.count 'g' = expectedGround)

theorem accepted_counts {raw : String}
    {columns rows expectedDot expectedReturnsOnly expectedGround : Nat}
    (accepted : check raw columns rows expectedDot expectedReturnsOnly expectedGround = true) :
    (bitmapRows raw).flatten.count '.' = expectedDot ∧
      (bitmapRows raw).flatten.count 'r' = expectedReturnsOnly ∧
      (bitmapRows raw).flatten.count 'g' = expectedGround := by
  unfold check at accepted
  exact (of_decide_eq_true accepted).2.2.2.2

theorem accepted_has_uncovered_cell {raw : String}
    {columns rows expectedDot expectedReturnsOnly expectedGround : Nat}
    (accepted : check raw columns rows expectedDot expectedReturnsOnly expectedGround = true)
    (uncovered : 0 < expectedDot + expectedReturnsOnly) :
    ∃ cell ∈ (bitmapRows raw).flatten, cell = '.' ∨ cell = 'r' := by
  obtain ⟨dots, returnsOnly, _⟩ := accepted_counts accepted
  by_cases positiveDots : 0 < expectedDot
  · exact ⟨'.', List.count_pos_iff.mp (dots.symm ▸ positiveDots), Or.inl rfl⟩
  · have noDots := Nat.eq_zero_of_not_pos positiveDots
    have positiveReturns : 0 < expectedReturnsOnly := by
      simpa [noDots] using uncovered
    exact ⟨'r', List.count_pos_iff.mp (returnsOnly.symm ▸ positiveReturns), Or.inr rfl⟩

/-- Full ground-return coverage requires a positive ground return in each grid cell. -/
def FullGroundReturnCoverage (raw : String) : Prop :=
  ∀ cell ∈ (bitmapRows raw).flatten, cell = 'g'

theorem accepted_full_ground_return_coverage {raw : String}
    {columns rows expectedGround : Nat}
    (accepted : check raw columns rows 0 0 expectedGround = true) :
    FullGroundReturnCoverage raw := by
  obtain ⟨noDots, noReturnsOnly, _⟩ := accepted_counts accepted
  unfold check at accepted
  have validRows := (of_decide_eq_true accepted).2.2.2.1
  intro cell present
  obtain ⟨row, rowPresent, cellPresent⟩ := List.mem_flatten.mp present
  have validRow := List.all_eq_true.mp validRows row rowPresent
  have cellValid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp validRow).2 cell cellPresent
  have notDot : cell ≠ '.' := by
    intro dot
    have positive : 0 < (bitmapRows raw).flatten.count '.' :=
      List.count_pos_iff.mpr (dot ▸ present)
    simp [noDots] at positive
  have notReturnsOnly : cell ≠ 'r' := by
    intro returnsOnly
    have positive : 0 < (bitmapRows raw).flatten.count 'r' :=
      List.count_pos_iff.mpr (returnsOnly ▸ present)
    simp [noReturnsOnly] at positive
  simpa [validCell, notDot, notReturnsOnly] using cellValid

theorem accepted_not_full_ground_return_coverage {raw : String}
    {columns rows expectedDot expectedReturnsOnly expectedGround : Nat}
    (accepted : check raw columns rows expectedDot expectedReturnsOnly expectedGround = true)
    (uncovered : 0 < expectedDot + expectedReturnsOnly) : ¬ FullGroundReturnCoverage raw := by
  obtain ⟨cell, present, symbol⟩ := accepted_has_uncovered_cell accepted uncovered
  intro covered
  have ground := covered cell present
  rcases symbol with dot | returnsOnly <;> simp_all

end GeoLean.RiverFormation.R03.AntecedentCoverage
