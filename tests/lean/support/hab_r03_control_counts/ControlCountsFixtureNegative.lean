import ControlCountsFixture

namespace GeoLean.ControlCountsFixture

open GeoLean.HAB.R03.ControlCounts

-- The only changed report coordinate is one possible cell count.
def altered : Selection :=
  { original with
    origins := { original.origins with report := ⟨"sha256:2528d508c7b1dab2fd5a01d0357c9479d790322769abc2d42ddc5fd76a2dedae", 593⟩ }
    report := { original.report with
      cells := original.report.cells.modify 1 fun entry => (entry.1, { entry.2 with upper := 1 }) }
  }

theorem narrowed_count_refused : (check original altered).isNone = true := by
  decide +kernel

theorem same_readings_thresholds_and_denominator :
    altered.rows = original.rows ∧ altered.criterion = original.criterion ∧
    altered.report.registeredSamples = original.report.registeredSamples ∧
    ((altered.report.cells[1]?).map Prod.snd) = some ⟨1, 1⟩ := by
  decide +kernel

theorem narrowed_count_refused_under_reselection : (check altered altered).isNone = true := by
  decide +kernel

theorem selected_readings_admit_count_above_submitted_band :
    Completion altered.criterion noBloomAboveMarker altered.rows 2 ∧
      ((altered.report.cells[1]?).map (fun entry => entry.2.upper)) = some 1 := by
  exact ⟨two_no_bloom_above_marker_samples_are_compatible, by decide +kernel⟩

#print axioms narrowed_count_refused
#print axioms same_readings_thresholds_and_denominator
#print axioms narrowed_count_refused_under_reselection
#print axioms selected_readings_admit_count_above_submitted_band

end GeoLean.ControlCountsFixture
