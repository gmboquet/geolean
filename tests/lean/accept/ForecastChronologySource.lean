import GeoLean.General.AuthorityEffects

namespace GeoLean.ForecastChronologySourceFixture
open GeoLean.General

private def clock : SourceIndex := ⟨"original-clock", 31⟩
private def issue : ClockedMilestone .forecastIssue := ⟨⟨"issue", 8⟩, clock, 12⟩
private def input : ClockedMilestone .inputAvailability := ⟨⟨"input", 9⟩, clock, 12⟩
private def target : ClockedMilestone .targetAvailability := ⟨⟨"target", 10⟩, clock, 13⟩

theorem original_same_clock_milestones_retained :
    (ForecastChronology.check issue input target).map
        (fun result => (result.issue, result.input, result.target)) = some (issue, input, target) := by
  decide +kernel

theorem changed_clock_identity_refused :
    (ForecastChronology.check issue {input with clock := {clock with bytes := 32}} target).isNone = true := by
  decide +kernel

theorem input_available_after_issue_refused :
    (ForecastChronology.check issue {input with coordinate := 13} target).isNone = true := by
  decide +kernel

theorem target_already_available_at_issue_refused :
    (ForecastChronology.check issue input {target with coordinate := 12}).isNone = true := by
  decide +kernel

private def earlierInput : ClockedMilestone .inputAvailability := ⟨⟨"earlier-input", 12⟩, clock, 10⟩

theorem original_forecast_roster_order_retained :
    (ForecastRoster.check issue [input, earlierInput] target).map
      (fun result => (result.issue, result.inputs, result.target)) =
        some (issue, [input, earlierInput], target) := by
  decide +kernel

theorem changed_second_input_clock_refused :
    (ForecastRoster.check issue [input, {earlierInput with clock := {clock with bytes := 32}}] target).isNone =
      true := by
  decide +kernel

theorem empty_original_roster_accepts_valid_issue_and_target :
    (ForecastRoster.check issue [] target).isSome = true := by
  decide +kernel

theorem empty_roster_retains_issue_target_boundary :
    (ForecastRoster.check issue [] {target with coordinate := 12}).isNone = true := by
  decide +kernel

#print axioms original_same_clock_milestones_retained
#print axioms changed_clock_identity_refused
#print axioms input_available_after_issue_refused
#print axioms target_already_available_at_issue_refused
#print axioms original_forecast_roster_order_retained
#print axioms changed_second_input_clock_refused
#print axioms empty_original_roster_accepts_valid_issue_and_target
#print axioms empty_roster_retains_issue_target_boundary

end GeoLean.ForecastChronologySourceFixture
