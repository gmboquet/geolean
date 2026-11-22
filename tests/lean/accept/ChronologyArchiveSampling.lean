import GeoLean.Statistics.ChronologyOriginals

namespace GeoLean.ChronologyArchiveSamplingFixture
open GeoLean.Statistics.ChronologyOriginals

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

#print axioms original_interior_sample_has_exact_affine_age
#print axioms original_hiatus_requires_explicit_side
#print axioms original_hiatus_sides_retain_distinct_ages

end GeoLean.ChronologyArchiveSamplingFixture
