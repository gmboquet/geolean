import ControlCountsFixture
import ControlCountsFixtureNegative

namespace GeoLean.ControlCountsAudit

open GeoLean.HAB.R03.ControlCounts
open GeoLean.ControlCountsFixture

def checkedOriginal : Checked original original :=
  (check original original).get exact_control_roster_admitted

theorem admitted_count_two_is_in_exact_selected_report :
    original.report.registeredSamples = 6 ∧
      (noBloomAboveMarker, ⟨1, 2⟩) ∈ original.report.cells ∧ (⟨1, 2⟩ : CountBand).Contains 2 := by
  have report := checkedOriginal.cell_count_enclosed two_no_bloom_above_marker_samples_are_compatible
  have exactBand : countBand original.criterion noBloomAboveMarker original.rows = ⟨1, 2⟩ := by
    decide +kernel
  rw [exactBand] at report
  exact ⟨by decide +kernel, report.2⟩

theorem finite_censoring_and_missing_upper_remain_distinct :
    ((original.rows[3]?).map (fun row => row.marker.upper)) = some (some 2) ∧
    ((original.rows[5]?).map (fun row => row.marker.upper)) = some none := by
  decide +kernel

end GeoLean.ControlCountsAudit

set_option pp.fullNames true

#check @GeoLean.HAB.R03.ControlCounts.Reading.canMatch_contains
#check @GeoLean.HAB.R03.ControlCounts.Row.physical_pair_possible
#check @GeoLean.HAB.R03.ControlCounts.Completion.enclosed
#check @GeoLean.HAB.R03.ControlCounts.check_accepts
#check @GeoLean.HAB.R03.ControlCounts.Checked.cell_count_enclosed
#check @GeoLean.ControlCountsFixture.exact_control_roster_admitted
#check @GeoLean.ControlCountsFixture.synthetic_cell_bands
#check @GeoLean.ControlCountsFixture.censored_and_missing_choices_retained
#check @GeoLean.ControlCountsFixture.two_no_bloom_above_marker_samples_are_compatible
#check @GeoLean.ControlCountsFixture.narrowed_count_refused
#check @GeoLean.ControlCountsFixture.same_readings_thresholds_and_denominator
#check @GeoLean.ControlCountsFixture.narrowed_count_refused_under_reselection
#check @GeoLean.ControlCountsFixture.selected_readings_admit_count_above_submitted_band
#check @GeoLean.ControlCountsAudit.admitted_count_two_is_in_exact_selected_report
#check @GeoLean.ControlCountsAudit.finite_censoring_and_missing_upper_remain_distinct

#print axioms GeoLean.HAB.R03.ControlCounts.Reading.canMatch_contains
#print axioms GeoLean.HAB.R03.ControlCounts.Row.physical_pair_possible
#print axioms GeoLean.HAB.R03.ControlCounts.Completion.enclosed
#print axioms GeoLean.HAB.R03.ControlCounts.check_accepts
#print axioms GeoLean.HAB.R03.ControlCounts.Checked.cell_count_enclosed
#print axioms GeoLean.ControlCountsFixture.exact_control_roster_admitted
#print axioms GeoLean.ControlCountsFixture.synthetic_cell_bands
#print axioms GeoLean.ControlCountsFixture.censored_and_missing_choices_retained
#print axioms GeoLean.ControlCountsFixture.two_no_bloom_above_marker_samples_are_compatible
#print axioms GeoLean.ControlCountsFixture.narrowed_count_refused
#print axioms GeoLean.ControlCountsFixture.same_readings_thresholds_and_denominator
#print axioms GeoLean.ControlCountsFixture.narrowed_count_refused_under_reselection
#print axioms GeoLean.ControlCountsFixture.selected_readings_admit_count_above_submitted_band
#print axioms GeoLean.ControlCountsAudit.admitted_count_two_is_in_exact_selected_report
#print axioms GeoLean.ControlCountsAudit.finite_censoring_and_missing_upper_remain_distinct
