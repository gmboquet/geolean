import GeoLean.Language.Types

/-! Exact reference readings for accepted sourced quantity comparisons. -/
namespace GeoLean.Language.TypedIR

/-- The checked Boolean is computed from the actual operand denotations.
The original span and common measure and reference contexts are retained. -/
theorem SourcedExpr.checked_quantity_comparison_readings
    {sourced : SourcedExpr} {left right : Expr} {operator : CompareOp} {result : Value}
    {leftUnit rightUnit : Unit} {leftFrame rightFrame : Option FrameId}
    {leftCoordinate rightCoordinate : Option CoordinateId} {leftTime rightTime : Option TimeId}
    {leftReading rightReading : ℚ}
    (original : sourced.expression = .comparison operator left right)
    (leftTyped : typeOf left = some (.quantity leftUnit leftFrame leftCoordinate leftTime))
    (rightTyped : typeOf right = some (.quantity rightUnit rightFrame rightCoordinate rightTime))
    (leftDenoted : denote left = some (.quantity leftUnit.type leftReading))
    (rightDenoted : denote right = some (.quantity rightUnit.type rightReading))
    (accepted : sourced.checkPure = some (.boolean, result)) :
    sourced.span.Valid = true ∧ result = .boolean (applyComparison operator leftReading rightReading) ∧
      leftUnit.type = rightUnit.type ∧ leftFrame = rightFrame ∧
      leftCoordinate = rightCoordinate ∧ leftTime = rightTime := by
  obtain ⟨span, evaluated, sameType, frame, coordinate, time⟩ :=
    SourcedExpr.checked_comparison_context original leftTyped rightTyped accepted
  have exactReading : result = .boolean (applyComparison operator leftReading rightReading) := by
    rw [original] at evaluated
    simpa [denote, leftDenoted, rightDenoted, compareNumeric, sameType] using evaluated.symm
  exact ⟨span, exactReading, sameType, frame, coordinate, time⟩

#print axioms SourcedExpr.checked_quantity_comparison_readings

end GeoLean.Language.TypedIR
