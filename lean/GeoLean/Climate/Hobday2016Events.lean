import GeoLean.Statistics.ThresholdRuns
import GeoLean.Statistics.NormalizedDeparture

/-!
# Hobday et al. (2016), marine heatwave event detection

DOI 10.1016/j.pocean.2015.12.014, pp. 230–231, Section 2 and Table 2.
The input is an aligned daily record with a local seasonally varying
threshold from the reference period. Filtering contiguous runs precedes
gap joining. Windows use an exclusive stop as in the printed duration.
-/

namespace GeoLean.Climate.Hobday2016Events

open GeoLean.Statistics.ThresholdRuns

noncomputable def classifyExceedances (temperatureAndThreshold : List (ℝ × ℝ)) :
    List Bool := by
  classical
  exact temperatureAndThreshold.map (fun (temperature, threshold) => decide (threshold < temperature))

def detect (dailyExceedances : List Bool) : List Window :=
  events 5 2 dailyExceedances

private def warm (days : Nat) : List Bool :=
  List.replicate days true

private def cool (days : Nat) : List Bool :=
  List.replicate days false

/-- Every run and endpoint in the examples in Section 2 is checked by
kernel reduction, including the cases where the shorter run is removed. -/
theorem section_two_detection_examples :
    detect (warm 5 ++ cool 2 ++ warm 6) = [⟨0, 13⟩] ∧
    detect (warm 5 ++ cool 1 ++ warm 2) = [⟨0, 5⟩] ∧
    detect (warm 2 ++ cool 1 ++ warm 5) = [⟨3, 8⟩] ∧
    detect (warm 5 ++ cool 4 ++ warm 6) = [⟨0, 5⟩, ⟨9, 15⟩] := by
  decide

/-- The 2018 extension and the binary definition use the same strict
threshold when the local scale (percentile minus mean) is positive. -/
theorem exceedance_iff_departure_gt_one (sample mean threshold : ℝ)
    (hgap : mean < threshold) :
    threshold < sample ↔ 1 < GeoLean.Statistics.NormalizedDeparture.departure sample mean threshold := by
  have h := GeoLean.Statistics.NormalizedDeparture.multiple_lt_iff sample mean threshold 1 hgap
  rwa [one_mul, add_sub_cancel] at h

#print axioms section_two_detection_examples
#print axioms exceedance_iff_departure_gt_one

end GeoLean.Climate.Hobday2016Events
