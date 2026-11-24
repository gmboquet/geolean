import OccurrenceScoreFixture

namespace GeoLean.OccurrenceScoreFixture

open GeoLean.Wildfire.R01.OccurrenceScore

-- Only the reported upper bound and its enclosing document's pin are replaced.
def altered : Selection :=
  { original with
    origins := { original.origins with summary := ⟨"sha256:0616d45e7c74436588fc16c8b8db7e3703797c3fc2494410fccfae2ed62a5c03", 590⟩ }
    report := { original.report with scoreDifference := ⟨-7 / 32, -7 / 32⟩ }
  }

theorem narrowed_upper_refused : (check original altered).isNone = true := by
  decide +kernel

theorem same_rows_counts_and_lower_bound :
    altered.rows = original.rows ∧ altered.report.registeredPeriods = original.report.registeredPeriods ∧
      altered.report.verifiedNoFire = original.report.verifiedNoFire ∧
      altered.report.unresolved = original.report.unresolved ∧
      altered.report.scoreDifference.lower = original.report.scoreDifference.lower ∧
      altered.report.scoreDifference.upper = -7 / 32 := by
  decide +kernel

theorem narrowed_upper_refused_under_reselection : (check altered altered).isNone = true := by
  decide +kernel

theorem feasible_completion_exceeds_submitted_upper :
    ∃ total, Completion original.rows total ∧
      altered.report.scoreDifference.upper < total / original.report.registeredPeriods := by
  let checked := (check original original).get exact_registered_rows_admitted
  obtain ⟨_, upper, _, possible, _, exactUpper⟩ := checked.mean_score_endpoints_attained
  refine ⟨upper, possible, ?_⟩
  rw [← exactUpper]
  decide +kernel

#print axioms narrowed_upper_refused
#print axioms same_rows_counts_and_lower_bound
#print axioms narrowed_upper_refused_under_reselection
#print axioms feasible_completion_exceeds_submitted_upper

end GeoLean.OccurrenceScoreFixture
