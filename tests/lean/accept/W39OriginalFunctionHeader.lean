import GeoLean.Language.V1.FunctionHeaderSource

namespace GeoLean.W39OriginalFunctionHeaderFixture

open GeoLean.Language.V1.Parser GeoLean.Language.V1.RecordSource GeoLean.Language.V1.FunctionHeaderSource

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def original : List UInt8 :=
  (include_str "../../fixtures/language_v1_original_imports/relativity.sci").toUTF8.data.toList

private def record : PositionedRecord :=
  ⟨⟨175, 229, 7, 1⟩, "Separation", [
    ⟨⟨195, 209, 7, 21⟩, "time", .primitive ⟨201, 209, 7, 27⟩ "Rational"⟩,
    ⟨⟨211, 226, 7, 37⟩, "space", .primitive ⟨218, 226, 7, 44⟩ "Rational"⟩]⟩

private def expected : PositionedFunctionHeader :=
  ⟨⟨230, 271, 8, 1⟩, "boost",
    ⟨⟨239, 256, 8, 10⟩, "event", ⟨⟨246, 256, 8, 17⟩, "Separation"⟩⟩,
    ⟨⟨261, 271, 8, 32⟩, "Separation"⟩⟩

theorem original_boost_header :
    checkOriginalFollowingFunctionHeader defaultLimits original record expected = true := by
  decide +kernel

theorem changed_function_name_refused :
    checkOriginalFollowingFunctionHeader defaultLimits original record
      { expected with name := "shift" } = false := by
  decide +kernel

theorem changed_parameter_name_refused :
    checkOriginalFollowingFunctionHeader defaultLimits original record
      { expected with parameter := { expected.parameter with name := "sample" } } = false := by
  decide +kernel

theorem changed_parameter_type_refused :
    checkOriginalFollowingFunctionHeader defaultLimits original record
      { expected with parameter := { expected.parameter with
          annotation := { expected.parameter.annotation with name := "Rational" } } } = false := by
  decide +kernel

theorem changed_result_type_refused :
    checkOriginalFollowingFunctionHeader defaultLimits original record
      { expected with result := { expected.result with name := "Rational" } } = false := by
  decide +kernel

theorem wrong_header_extent_refused :
    checkOriginalFollowingFunctionHeader defaultLimits original record
      { expected with location := { expected.location with finish := 272 } } = false := by
  decide +kernel

theorem changed_body_opening_refused :
    checkOriginalFollowingFunctionHeader defaultLimits
      (original.take 272 ++ [UInt8.ofNat 40] ++ original.drop 273) record expected = false := by
  decide +kernel

#print axioms original_boost_header
#print axioms changed_function_name_refused
#print axioms changed_parameter_name_refused
#print axioms changed_parameter_type_refused
#print axioms changed_result_type_refused
#print axioms wrong_header_extent_refused
#print axioms changed_body_opening_refused

end GeoLean.W39OriginalFunctionHeaderFixture
