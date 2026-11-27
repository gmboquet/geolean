import GeoLean.OneStrata.R01.GaussianScore
import GeoLean.OneStrata.R01.StudyDecision
import GeoLean.OneStrata.Richness

namespace OneStrataStatisticsControls

open GeoLean.OneStrata.R01.StudyDecision
open GeoLean.OneStrata.Richness

theorem confidence_bound_crossing_cutoff_is_inconclusive :
    minimumVerdict (1 / 10) (7 / 100) (16 / 100) = .inconclusive := by decide +kernel

theorem stage_keeps_boundary_and_counts_each_taxon_once :
    stageRichness ⟨100, 120⟩ [(2, ⟨90, 100⟩), (2, ⟨110, 120⟩),
      (3, ⟨120, 140⟩), (4, ⟨140, 150⟩)] = 2 := by decide +kernel

end OneStrataStatisticsControls

#print axioms GeoLean.OneStrata.R01.GaussianScore.gaussianPDFReal_from_standard_deviation
#print axioms GeoLean.OneStrata.R01.GaussianScore.density_integral_eq_one
#print axioms GeoLean.OneStrata.R01.GaussianScore.density_pos
#print axioms GeoLean.OneStrata.R01.GaussianScore.shifted_exponential_sum
#print axioms GeoLean.OneStrata.R01.GaussianScore.expected_log_gain_against_truth_nonpositive
#print axioms GeoLean.OneStrata.R01.GaussianScore.paired_gain_bounds
#print axioms GeoLean.OneStrata.R01.StudyDecision.minimumVerdict_sound
#print axioms GeoLean.OneStrata.R01.StudyDecision.minimumVerdict_straddles
#print axioms GeoLean.OneStrata.R01.StudyDecision.failure_rate_with_unresolved
#print axioms GeoLean.OneStrata.R01.StudyDecision.zero_failure_design_5_percent
#print axioms GeoLean.OneStrata.Richness.differenceContribution_eq_indicator
#print axioms GeoLean.OneStrata.Richness.closed_singleton_and_half_open_empty
#print axioms GeoLean.OneStrata.Richness.overlapsStage_iff_common_age
#print axioms GeoLean.OneStrata.Richness.stageRichness_same_taxon
#print axioms OneStrataStatisticsControls.confidence_bound_crossing_cutoff_is_inconclusive
#print axioms OneStrataStatisticsControls.stage_keeps_boundary_and_counts_each_taxon_once
