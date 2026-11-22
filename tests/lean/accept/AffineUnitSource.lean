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

#print axioms point_and_difference_use_exact_reference_readings
#print axioms shifted_difference_refused
#print axioms zero_scale_refused
#print axioms missing_point_origin_refused

end GeoLean.AffineUnitSourceFixture
