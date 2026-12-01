import GeoLean.Scientific.ForecastChronology

namespace GeoLean.OneStrata.R01.OhridStudyCustody

open GeoLean.General

private def studyClock : SourceIndex := ⟨"sha256:37144122cf380cfe6401f9bd8f070c6460648f657d4b185e8777f765def6a061", 2135⟩
private def fitted : List (ClockedMilestone .inputAvailability) := [
  ⟨⟨"sha256:e1e417493d66769c96653ee8fa0a0ed43c7e6a029e224e9b1e31f2cde91d1e40", 2479⟩, studyClock, 1796111994⟩,
  ⟨⟨"sha256:6890f317dc550eb05322bd84788853b3c5f51548e5e27a726e4475efa676cbd4", 6678⟩, studyClock, 1796112522⟩,
  ⟨⟨"sha256:c0af8a3569e3b7c40f305f3cbd385b02cf2e43067f5cb06b54157775e02d1ec0", 1740⟩, studyClock, 1796112625⟩]
private def issue : ClockedMilestone .forecastIssue := ⟨⟨"sha256:9e2ca8f114fb2887224f638ea3271c572d84d6e4aac8f3ddeba44fc5e077d7a1", 1562⟩, studyClock, 1796112705⟩
private def releasedAge : ClockedMilestone .targetAvailability := ⟨⟨"sha256:a1c866f472b4aab1b94e9171c9e3d127e07b24c091302f8841b95a3a4ea1d278", 2333⟩, studyClock, 1796112837⟩
private def releasedCounts : ClockedMilestone .targetAvailability := ⟨⟨"sha256:3248c79fcdc7b7f2c17562931310fa0fd1c94054c0d4b812ff0e91fc87f6e6cc", 10014⟩, studyClock, 1796112837⟩

/-- The forecast was frozen before either reserve entered the study release.
The coordinates describe local custody, not public publication time. -/
theorem local_issue_precedes_both_releases :
    (ForecastRoster.check issue fitted releasedAge).isSome = true ∧
    (ForecastRoster.check issue fitted releasedCounts).isSome = true ∧
    releasedAge.source ≠ releasedCounts.source := by
  decide +kernel

theorem target_at_issue_refused :
    (ForecastRoster.check issue fitted { releasedCounts with coordinate := issue.coordinate }).isNone = true := by
  decide +kernel

#print axioms local_issue_precedes_both_releases
#print axioms target_at_issue_refused

end GeoLean.OneStrata.R01.OhridStudyCustody
