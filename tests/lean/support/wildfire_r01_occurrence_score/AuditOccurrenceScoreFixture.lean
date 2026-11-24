import OccurrenceScoreFixture
import OccurrenceScoreFixtureNegative

namespace GeoLean.OccurrenceScoreAudit

open GeoLean.Wildfire.R01.OccurrenceScore
open GeoLean.OccurrenceScoreFixture

theorem concrete_extremal_completions :
    Completion original.rows (-7 / 8) ∧ Completion original.rows (1 / 8) := by
  have lower : (sumBand original.rows).lower = -7 / 8 := by decide +kernel
  have upper : (sumBand original.rows).upper = 1 / 8 := by decide +kernel
  rw [← lower, ← upper]
  exact sum_endpoints_attained original.rows

theorem verified_no_fire_differs_from_unresolved :
    Observation.verifiedNoFire.Allows false ∧ ¬ Observation.verifiedNoFire.Allows true ∧
      Observation.unresolved.Allows false ∧ Observation.unresolved.Allows true := by
  simp [Observation.Allows, Observation.event]

end GeoLean.OccurrenceScoreAudit

set_option pp.fullNames true

#check @GeoLean.Wildfire.R01.OccurrenceScore.Row.difference_enclosed
#check @GeoLean.Wildfire.R01.OccurrenceScore.Row.score_endpoints_attained
#check @GeoLean.Wildfire.R01.OccurrenceScore.Completion.enclosed
#check @GeoLean.Wildfire.R01.OccurrenceScore.sum_endpoints_attained
#check @GeoLean.Wildfire.R01.OccurrenceScore.check_accepts
#check @GeoLean.Wildfire.R01.OccurrenceScore.Checked.retains_registered_denominator
#check @GeoLean.Wildfire.R01.OccurrenceScore.Checked.mean_score_encloses
#check @GeoLean.Wildfire.R01.OccurrenceScore.Checked.mean_score_endpoints_attained
#check @GeoLean.OccurrenceScoreFixture.exact_registered_rows_admitted
#check @GeoLean.OccurrenceScoreFixture.exact_verified_and_unresolved_counts
#check @GeoLean.OccurrenceScoreFixture.exact_score_difference_bounds
#check @GeoLean.OccurrenceScoreFixture.narrowed_upper_refused
#check @GeoLean.OccurrenceScoreFixture.same_rows_counts_and_lower_bound
#check @GeoLean.OccurrenceScoreFixture.narrowed_upper_refused_under_reselection
#check @GeoLean.OccurrenceScoreFixture.feasible_completion_exceeds_submitted_upper
#check @GeoLean.OccurrenceScoreAudit.concrete_extremal_completions
#check @GeoLean.OccurrenceScoreAudit.verified_no_fire_differs_from_unresolved

#print axioms GeoLean.Wildfire.R01.OccurrenceScore.Row.difference_enclosed
#print axioms GeoLean.Wildfire.R01.OccurrenceScore.Row.score_endpoints_attained
#print axioms GeoLean.Wildfire.R01.OccurrenceScore.Completion.enclosed
#print axioms GeoLean.Wildfire.R01.OccurrenceScore.sum_endpoints_attained
#print axioms GeoLean.Wildfire.R01.OccurrenceScore.check_accepts
#print axioms GeoLean.Wildfire.R01.OccurrenceScore.Checked.retains_registered_denominator
#print axioms GeoLean.Wildfire.R01.OccurrenceScore.Checked.mean_score_encloses
#print axioms GeoLean.Wildfire.R01.OccurrenceScore.Checked.mean_score_endpoints_attained
#print axioms GeoLean.OccurrenceScoreFixture.exact_registered_rows_admitted
#print axioms GeoLean.OccurrenceScoreFixture.exact_verified_and_unresolved_counts
#print axioms GeoLean.OccurrenceScoreFixture.exact_score_difference_bounds
#print axioms GeoLean.OccurrenceScoreFixture.narrowed_upper_refused
#print axioms GeoLean.OccurrenceScoreFixture.same_rows_counts_and_lower_bound
#print axioms GeoLean.OccurrenceScoreFixture.narrowed_upper_refused_under_reselection
#print axioms GeoLean.OccurrenceScoreFixture.feasible_completion_exceeds_submitted_upper
#print axioms GeoLean.OccurrenceScoreAudit.concrete_extremal_completions
#print axioms GeoLean.OccurrenceScoreAudit.verified_no_fire_differs_from_unresolved
