import GeoLean.Scientific.DimensionSource

namespace GeoLean.ScientificDimensionSourceFixture
open GeoLean.Wire GeoLean.Scientific.DimensionSource

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

private def original := r#"["1/2","-3/2","2/3","0/1","7/4","-1/8","1/3"]"#
private def missingAxis := r#"["1/2","-3/2","2/3","0/1","7/4","-1/8"]"#
private def numericAxis := r#"["1/2","-3/2","2/3",0,"7/4","-1/8","1/3"]"#
private def limits : Limits := {bytes := 128, depth := 4, nodes := 16}

private def decode (source : String) (bits : Nat) (resources : Limits := limits) :=
  Fields.decodeBytes (exponents? bits) source.toUTF8.data.toList resources

theorem original_axes_are_ordered :
    (decode original 16).map (fun axes => (List.finRange 7).map axes) =
      some [1 / 2, -3 / 2, 2 / 3, 0, 7 / 4, -1 / 8, 1 / 3] := by
  decide +kernel

theorem missing_axis_refused : (decode missingAxis 16).isNone = true := by
  decide +kernel

theorem numeric_axis_refused : (decode numericAxis 16).isNone = true := by
  decide +kernel

theorem short_rational_bit_bound_refused : (decode original 2).isNone = true := by
  decide +kernel

theorem short_original_byte_bound_refused :
    (decode original 16 { limits with bytes := 32 }).isNone = true := by
  decide +kernel

#print axioms original_axes_are_ordered
#print axioms missing_axis_refused
#print axioms numeric_axis_refused
#print axioms short_rational_bit_bound_refused
#print axioms short_original_byte_bound_refused

end GeoLean.ScientificDimensionSourceFixture
