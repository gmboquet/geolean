import GeoLean.Validation.DatedControlHorizonSource

namespace GeoLean.ChronologyArchiveSamplingFixture
open GeoLean.General (SourceIndex)
open GeoLean.Statistics.ChronologyOriginals
open GeoLean.Validation.DatedControls
open GeoLean.Validation.SharedBiasOriginals (Document)

private def archive : String := r#"{
  "format":"scicert-joint-age-depth-histories/1",
  "time_axis":"calendar-year-BP1950",
  "depth_axis":"metre-positive-down",
  "deposition_parameter":"shared-age",
  "parameter_range":["0/1","2/1"],
  "histories":[{"id":"history-original","sections":{"section-original":[
    {"depth":["0/1","2/1"],"start_age":["10/1","1/1"],"end_age":["14/1","1/1"],"contact":"top"},
    {"depth":["2/1","4/1"],"start_age":["18/1","2/1"],"end_age":["22/1","2/1"],"contact":"hiatus"}
  ]}}]
}"#

private def location (depth side : String) : String :=
  r#"{"id":"original-event","section":"section-original","depth":""# ++ depth ++
    r#"","side":""# ++ side ++ r#"","family":"event"}"#

private def sample (depth side : String) : Option (ℚ × ℚ) :=
  sampleOriginalArchive archive.toUTF8.data.toList (location depth side).toUTF8.data.toList "history-original"

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem original_interior_sample_has_exact_affine_age :
    sample "1/1" "unique" = some (12, 1) := by
  decide +kernel

theorem original_hiatus_requires_explicit_side :
    sample "2/1" "unique" = none := by
  decide +kernel

theorem original_hiatus_sides_retain_distinct_ages :
    sample "2/1" "shallower" = some (14, 1) ∧ sample "2/1" "deeper" = some (18, 2) := by
  decide +kernel

private def original (digest text : String) : Document :=
  let bytes := text.toUTF8.data.toList
  ⟨bytes, ⟨"sha256:" ++ digest, bytes.length⟩⟩

private def hiatusArchive :=
  original "f6b8891c501a1a6d89f49bc985811d7e70b3734870e6d579c285021fd2ecd41f" archive

private def continuousArchive :=
  let newStart := archive.replace "\"start_age\":[\"18/1\",\"2/1\"]" "\"start_age\":[\"14/1\",\"1/1\"]"
  original "76647d887906c892ccdff8b886905a0bab0693fc2594a8bfa7aed5411b8907b9"
    (newStart.replace "\"contact\":\"hiatus\"" "\"contact\":\"continuous\"")

private def shallower :=
  original "e6a76189c4d259bd9408bb28ba1d3ec627f15e23e146544564ccfa247f254906" (location "2/1" "shallower")

private def deeper :=
  original "8a65b27e99c4b7a4af73999c0f0b74bd6949b26e6bf1caf462bedf9e5b685e4c" (location "2/1" "deeper")

private def interiorShallower :=
  original "ce988e23a480bbc99b5bbdbb8d6f5c6f396430d7d004ce8cf46aa8e60814b8d8" (location "1/1" "shallower")

private def interiorDeeper :=
  original "bb595eb0c9852a9a2542b93f6a86511327e5927ab5f40632c7ac2447aadc8eed" (location "1/1" "deeper")

private def contactGap (model upper lower : Document) (kind : ContactKind)
    (archivePin : SourceIndex := model.measured) (upperPin : SourceIndex := upper.measured)
    (lowerPin : SourceIndex := lower.measured) : Except HorizonFailure (ℚ × ℚ) :=
  let scope : StudyScope := ⟨archivePin, archivePin, archivePin, "history-original", archivePin⟩
  let target : RegisteredContact := ⟨"contact", upperPin, lowerPin, kind⟩
  (checkContact scope target model upper lower).map
    (fun checked => (Contact.mk checked.first.projected checked.second.projected).gap)

private def contactFailure : Except HorizonFailure (ℚ × ℚ) → Option HorizonFailure
  | .ok _ => none
  | .error reason => some reason

#guard (contactGap hiatusArchive shallower deeper .hiatus).toOption == some (4, 6)
#guard (contactGap continuousArchive shallower deeper .continuous).toOption == some (0, 0)
#guard contactFailure (contactGap hiatusArchive shallower deeper .continuous) == some .gapMismatch
#guard contactFailure (contactGap hiatusArchive interiorShallower interiorDeeper .continuous) == some .contactMismatch
#guard contactFailure (contactGap continuousArchive shallower deeper .hiatus
  (archivePin := hiatusArchive.measured)) == some .originalMismatch
#guard contactFailure (contactGap hiatusArchive interiorShallower deeper .hiatus
  (upperPin := shallower.measured)) == some .originalMismatch
#guard contactFailure (contactGap hiatusArchive shallower interiorDeeper .hiatus
  (lowerPin := deeper.measured)) == some .originalMismatch

#print axioms original_interior_sample_has_exact_affine_age
#print axioms original_hiatus_requires_explicit_side
#print axioms original_hiatus_sides_retain_distinct_ages
#print axioms CheckedHorizon.coefficients_exact
#print axioms CheckedContact.hiatus_order

end GeoLean.ChronologyArchiveSamplingFixture
