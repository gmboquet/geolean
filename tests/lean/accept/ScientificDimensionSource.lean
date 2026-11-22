import GeoLean.Scientific.TypedFEMSource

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

private def frameDigest := "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"

private def densityField := r#""density":["0/1","1/1","-3/1","0/1","0/1","0/1","0/1"],"#

private def femContext (frame : String) (density : String) : String :=
  r#"{"coordinate_system":"normalized-cartesian/v1","format":"scicert-fem-reference-context/0.1","frame":""# ++ frame ++ r#"","signature":{"# ++ density ++
  r#""diffusion":["1/1","1/1","-3/1","0/1","-1/1","0/1","0/1"],"length":["1/1","0/1","0/1","0/1","0/1","0/1","0/1"],"spatial_dimension":2,"state":["0/1","0/1","0/1","0/1","1/1","0/1","0/1"]}}"#

private def femOriginal := femContext frameDigest densityField

private def femLimits : Limits := {bytes := 1024, depth := 16, nodes := 96}

private def decodeFEM (source : String) :=
  Fields.decodeBytes (GeoLean.Scientific.TypedFEMSource.declaration? 16)
    source.toUTF8.data.toList femLimits

private def axesList (axes : GeoLean.Scientific.Dimensions.Exponents) : List ℚ :=
  (List.finRange 7).map axes

theorem fem_frame_and_dimensions_keep_original_names :
    (decodeFEM femOriginal).map (fun declaration =>
      (declaration.frame, declaration.signature.spatialDimension,
        (GeoLean.Scientific.TypedFEMSource.signatureDimensions declaration.signature).map
          (fun row => (row.1, axesList row.2)))) =
        some (frameDigest, 2, [
          ("length", [1, 0, 0, 0, 0, 0, 0]), ("state", [0, 0, 0, 0, 1, 0, 0]),
          ("diffusion", [1, 1, -3, 0, -1, 0, 0]), ("density", [0, 1, -3, 0, 0, 0, 0])]) := by
  decide +kernel

theorem fem_refuses_malformed_frame :
    (decodeFEM (femContext "sha256:bad" densityField)).isNone = true := by
  decide +kernel

theorem fem_refuses_missing_density :
    (decodeFEM (femContext frameDigest "")).isNone = true := by
  decide +kernel

private def magnitude :=
  r#"{"dimension":["1/1","1/1","-3/1","0/1","-1/1","0/1","0/1"],"kind":"magnitude"}"#

private def decodeFEMQuantity (kind : String) :=
  Fields.decodeBytes (GeoLean.Scientific.TypedFEMSource.type? 16 kind)
    magnitude.toUTF8.data.toList femLimits

theorem fem_quantity_refuses_kind_substitution :
    (decodeFEMQuantity "magnitude").map axesList = some [1, 1, -3, 0, -1, 0, 0] ∧
      (decodeFEMQuantity "difference").isNone = true := by
  decide +kernel

#print axioms original_axes_are_ordered
#print axioms missing_axis_refused
#print axioms numeric_axis_refused
#print axioms short_rational_bit_bound_refused
#print axioms short_original_byte_bound_refused

#print axioms fem_frame_and_dimensions_keep_original_names
#print axioms fem_refuses_malformed_frame
#print axioms fem_refuses_missing_density
#print axioms fem_quantity_refuses_kind_substitution

end GeoLean.ScientificDimensionSourceFixture
