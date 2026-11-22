import GeoLean.Language.Types

namespace GeoLean.TypedQuantityContextFixture
open GeoLean.Language.TypedIR

private def frame : Option FrameId := some ⟨"original-frame"⟩
private def coordinate : Option CoordinateId := some ⟨"original-coordinate"⟩
private def sharedTime : Option TimeId := some ⟨"original-clock"⟩
private def foreignTime : Option TimeId := some ⟨"foreign-clock"⟩
private def timeUnit (scale : ℚ) : GeoLean.Language.TypedIR.Unit := ⟨.difference {time := 1}, scale, 0⟩

private def reading (time : Option TimeId) (scale value : ℚ) : Expr :=
  .quantity (.quantity (timeUnit scale) frame coordinate time) value

private def compare (left right : Option TimeId) : Expr :=
  .comparison .lt (reading left 2 2) (reading right 1 5)

private def checkedBoolean (expression : Expr) : Option Bool :=
  match checkPure expression with
  | some (.boolean, .boolean result) => some result
  | _ => none

theorem same_original_time_compares_exact_readings :
    checkedBoolean (compare sharedTime sharedTime) = some true := by
  decide +kernel

theorem distinct_original_clocks_refused :
    (checkPure (compare sharedTime foreignTime)).isNone = true := by
  decide +kernel

theorem missing_original_clock_refused :
    (checkPure (compare sharedTime none)).isNone = true := by
  decide +kernel

theorem nontemporal_quantities_admitted :
    checkedBoolean (compare none none) = some true := by
  decide +kernel

private def originalSource : SourcedExpr := ⟨⟨"original-source", 5, 19⟩, compare sharedTime sharedTime⟩

theorem exact_sourced_comparison_admitted :
    (match originalSource.checkPure with
     | some (.boolean, .boolean value) => some value
     | _ => none) = some true := by
  decide +kernel

theorem reversed_original_span_refused :
    ({originalSource with span := ⟨"original-source", 19, 5⟩}.checkPure).isNone = true := by
  decide +kernel

private def quantityInterval (time : Option TimeId) : Expr :=
  .interval (reading sharedTime 2 2) (reading time 1 5)

private def intervalValues (expected : Ty) (checked : Option (Ty × Value)) : Option (Bool × ℚ × ℚ) :=
  match checked with
  | some (type, .interval (.quantity _ lower) (.quantity _ upper)) => some (type == expected, lower, upper)
  | _ => none

theorem original_interval_has_exact_type_and_ordered_readings :
    intervalValues (.interval (.quantity (timeUnit 1) frame coordinate sharedTime))
      (checkPure (quantityInterval sharedTime)) = some (true, 4, 5) := by
  decide +kernel

theorem original_interval_foreign_clock_refused :
    (checkPure (quantityInterval foreignTime)).isNone = true := by
  decide +kernel

theorem original_interval_reversed_readings_refused :
    (checkPure (.interval (reading sharedTime 1 5) (reading sharedTime 2 2))).isNone = true := by
  decide +kernel

private def sourcedInterval : SourcedExpr := ⟨⟨"original-source", 21, 36⟩, quantityInterval sharedTime⟩

theorem original_sourced_interval_has_exact_values :
    intervalValues (.interval (.quantity (timeUnit 1) frame coordinate sharedTime))
      sourcedInterval.checkPure = some (true, 4, 5) := by
  decide +kernel

theorem sourced_interval_reversed_span_refused :
    ({sourcedInterval with span := ⟨"original-source", 36, 21⟩}.checkPure).isNone = true := by
  decide +kernel

theorem sourced_interval_foreign_clock_refused :
    ({sourcedInterval with expression := quantityInterval foreignTime}.checkPure).isNone = true := by
  decide +kernel

#print axioms exact_sourced_comparison_admitted
#print axioms reversed_original_span_refused
#print axioms same_original_time_compares_exact_readings
#print axioms distinct_original_clocks_refused
#print axioms missing_original_clock_refused
#print axioms nontemporal_quantities_admitted
#print axioms original_interval_has_exact_type_and_ordered_readings
#print axioms original_interval_foreign_clock_refused
#print axioms original_interval_reversed_readings_refused
#print axioms original_sourced_interval_has_exact_values
#print axioms sourced_interval_reversed_span_refused
#print axioms sourced_interval_foreign_clock_refused

end GeoLean.TypedQuantityContextFixture
