import GeoLean.Language.V1.RecordSource

namespace GeoLean.W39OriginalRecordFixture

open GeoLean.Language.V1.Parser GeoLean.Language.V1.RecordSource

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def original : List UInt8 :=
  (include_str "../../fixtures/language_v1_original_imports/relativity.sci").toUTF8.data.toList

private def timeField : Parameter :=
  ⟨⟨195, 209, 7, 21⟩, "time", .primitive ⟨201, 209, 7, 27⟩ "Rational"⟩

private def spaceField : Parameter :=
  ⟨⟨211, 226, 7, 37⟩, "space", .primitive ⟨218, 226, 7, 44⟩ "Rational"⟩

private def expected : PositionedRecord :=
  ⟨⟨175, 229, 7, 1⟩, "Separation", [timeField, spaceField]⟩

theorem original_record_fields :
    checkOriginalFirstRecord defaultLimits original expected = true := by
  decide +kernel

theorem changed_annotation_refused :
    checkOriginalFirstRecord defaultLimits original
      { expected with members := [
          { timeField with annotation := .primitive ⟨201, 209, 7, 27⟩ "Real" }, spaceField] } = false := by
  decide +kernel

theorem reordered_fields_refused :
    checkOriginalFirstRecord defaultLimits original
      { expected with members := [spaceField, timeField] } = false := by
  decide +kernel

theorem omitted_field_refused :
    checkOriginalFirstRecord defaultLimits original { expected with members := [timeField] } = false := by
  decide +kernel

#print axioms original_record_fields
#print axioms changed_annotation_refused
#print axioms reordered_fields_refused
#print axioms omitted_field_refused

end GeoLean.W39OriginalRecordFixture
