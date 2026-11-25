import GeoLean.Scientific.QuantityComparison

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

theorem sourced_comparison_uses_exact_reference_readings :
    originalSource.checkPure = some (.boolean, .boolean (applyComparison .lt 4 5)) := by
  have accepted : originalSource.checkPure = some (.boolean, .boolean true) := by
    have projected := exact_sourced_comparison_admitted
    split at projected <;> simp_all
  have leftDenoted :
      denote (reading sharedTime 2 2) = some (.quantity (timeUnit 2).type 4) := by
    have valid : (timeUnit 2).Valid := by decide +kernel
    simp only [reading, denote, if_pos valid]
    norm_num [timeUnit]
  have rightDenoted :
      denote (reading sharedTime 1 5) = some (.quantity (timeUnit 1).type 5) := by
    have valid : (timeUnit 1).Valid := by decide +kernel
    simp only [reading, denote, if_pos valid]
    norm_num [timeUnit]
  have exactReading := (SourcedExpr.checked_quantity_comparison_readings
    (sourced := originalSource) (operator := .lt) (left := reading sharedTime 2 2) (right := reading sharedTime 1 5)
    (leftUnit := timeUnit 2) (rightUnit := timeUnit 1)
    (leftFrame := frame) (rightFrame := frame) (leftCoordinate := coordinate)
    (rightCoordinate := coordinate) (leftTime := sharedTime) (rightTime := sharedTime)
    rfl rfl rfl leftDenoted rightDenoted accepted).2.1
  rw [accepted, exactReading]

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
#print axioms sourced_comparison_uses_exact_reference_readings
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
