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

#print axioms same_original_time_compares_exact_readings
#print axioms distinct_original_clocks_refused
#print axioms missing_original_clock_refused
#print axioms nontemporal_quantities_admitted

end GeoLean.TypedQuantityContextFixture
