import GeoLean.Scientific.MeasureSource

namespace GeoLean.LegacyMeasureDimensionRangeFixture

open GeoLean.Scientific.MeasureSource GeoLean.Wire

private def original : List UInt8 :=
  (include_str "../../fixtures/legacy_measure_dimension/out-of-range-axis.json").toUTF8.data.toList

private def limits : Limits := { bytes := 64, depth := 4, nodes := 16 }

private def readInteger : Value → Option Int
  | .integer number => some number
  | _ => none

theorem changed_original_still_has_seven_integer_axes :
    Fields.decodeBytes (Fields.array? readInteger) original limits =
      some [-127, 2, -3, 4, -5, 6, 128] := by
  decide +kernel

theorem changed_legacy_axis_is_rejected :
    Fields.decodeBytes dimension? original limits = none := by
  decide +kernel

theorem changed_canonical_axis_is_rejected :
    Fields.decodeBytes canonicalDimension? original limits = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

#print axioms changed_original_still_has_seven_integer_axes
#print axioms changed_legacy_axis_is_rejected
#print axioms changed_canonical_axis_is_rejected

end GeoLean.LegacyMeasureDimensionRangeFixture
