import GeoLean.Scientific.MeasureSource

namespace GeoLean.AffineUnitSourceFixture
open GeoLean.Wire GeoLean.Scientific

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

private def point :=
  r#"{"offset":"3/1","scale":"2/1","type":{"dimension":[0,0,0,0,1,0,0],"kind":"point","origin":"sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}}"#

private def difference :=
  r#"{"offset":"0/1","scale":"2/1","type":{"dimension":[0,0,0,0,1,0,0],"kind":"difference"}}"#

private def shiftedDifference :=
  r#"{"offset":"3/1","scale":"2/1","type":{"dimension":[0,0,0,0,1,0,0],"kind":"difference"}}"#

private def zeroScale :=
  r#"{"offset":"0/1","scale":"0/1","type":{"dimension":[0,0,0,0,1,0,0],"kind":"difference"}}"#

private def pointWithoutOrigin :=
  r#"{"offset":"3/1","scale":"2/1","type":{"dimension":[0,0,0,0,1,0,0],"kind":"point"}}"#

private def limits : Limits := {bytes := 512, depth := 16, nodes := 64}

private def decode (source : String) : Option Measures.Unit :=
  Fields.decodeBytes (MeasureSource.unit? 16) source.toUTF8.data.toList limits

private def referenceReading (source : String) : Option ℚ :=
  (decode source).map fun unit => (Measures.toReferenceQ unit ⟨4⟩).value

theorem point_and_difference_use_exact_reference_readings :
    referenceReading point = some 11 ∧ referenceReading difference = some 8 := by
  decide +kernel

theorem shifted_difference_refused : (decode shiftedDifference).isNone = true := by
  decide +kernel

theorem zero_scale_refused : (decode zeroScale).isNone = true := by
  decide +kernel

theorem missing_point_origin_refused : (decode pointWithoutOrigin).isNone = true := by
  decide +kernel

private def datum (unit reading : String) : String :=
  r#"{"unit":"# ++ unit ++ r#","value":""# ++ reading ++ r#""}"#

private def calculation (operation left right result : String) : String :=
  r#"{"format":"scicert-measure-calculation/0.1","left":"# ++ left ++ r#","operation":""# ++ operation ++
    r#"","result":"# ++ result ++ r#","right":"# ++ right ++ "}"

private def originalLeft := datum point "4/1"
private def originalRight := datum difference "3/1"
private def originalResult := datum point "7/1"
private def originalCalculation := calculation "add" originalLeft originalRight originalResult

private def changedResult := calculation "add" originalLeft originalRight (datum point "8/1")
private def changedOriginUnit :=
  r#"{"offset":"3/1","scale":"2/1","type":{"dimension":[0,0,0,0,1,0,0],"kind":"point","origin":"sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"}}"#
private def changedOrigin := calculation "add" originalLeft originalRight (datum changedOriginUnit "7/1")
private def unknownOperation := calculation "unknown" originalLeft originalRight originalResult

private def calculationLimits : Limits := {bytes := 1024, depth := 16, nodes := 128}

private def decodeCalculation (source : String) : Option MeasureCalculation.Claim :=
  Fields.decodeBytes (MeasureSource.calculation? 16) source.toUTF8.data.toList calculationLimits

private def calculationChecked (source : String) : Bool :=
  match decodeCalculation source with
  | none => false
  | some claim => (MeasureCalculation.check claim).isSome

private def temperature : GeoLean.Dimension := {temperature := 1}
private def pointUnit : Measures.Unit :=
  ⟨.point temperature "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", 2, 3⟩
private def differenceUnit : Measures.Unit := ⟨.difference temperature, 2, 0⟩
private def expectedAddition : MeasureCalculation.Claim :=
  ⟨.add, ⟨pointUnit, 4⟩, some ⟨differenceUnit, 3⟩, ⟨pointUnit, 7⟩⟩

theorem original_point_addition_has_real_meaning :
    decodeCalculation originalCalculation = some expectedAddition ∧ expectedAddition.denotation := by
  have original : decodeCalculation originalCalculation = some expectedAddition := by decide +kernel
  have checked : (MeasureCalculation.check expectedAddition).isSome = true := by decide +kernel
  exact ⟨original, (MeasureSource.calculation_original_bytes_sound original checked).2⟩

theorem wrong_calculated_result_refused :
    (decodeCalculation changedResult).isSome = true ∧ calculationChecked changedResult = false := by
  decide +kernel

theorem changed_calculation_origin_refused :
    (decodeCalculation changedOrigin).isSome = true ∧ calculationChecked changedOrigin = false := by
  decide +kernel

theorem unknown_calculation_operation_refused : (decodeCalculation unknownOperation).isNone = true := by
  decide +kernel

#print axioms point_and_difference_use_exact_reference_readings
#print axioms shifted_difference_refused
#print axioms zero_scale_refused
#print axioms missing_point_origin_refused
#print axioms original_point_addition_has_real_meaning
#print axioms wrong_calculated_result_refused
#print axioms changed_calculation_origin_refused
#print axioms unknown_calculation_operation_refused

end GeoLean.AffineUnitSourceFixture
