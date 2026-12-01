import LakeOhridChart
import OhridFitReference
import OhridRelease
import OhridStudyCustody

/-! Join the checked original producer chart and released observation scopes.
The host reopens and matches the archive bytes attached to these declarations. -/
namespace GeoLean.OneStrata.R01.OhridApplication

open GeoLean.OneStrata.R01

theorem fit_and_producer_use_the_same_two_supports :
    OhridFitReference.dateDepth = LakeOhridChart.dating.depthMcd ∧
    OhridFitReference.fossilDepth = LakeOhridChart.count.depthMcd ∧
    LakeOhridChart.producerHeight OhridFitReference.fossilDepth <
      LakeOhridChart.producerHeight OhridFitReference.dateDepth := by
  decide +kernel

theorem observation_operators_remain_separate :
    LakeOhridChart.admitsSupport LakeOhridChart.dating LakeOhridChart.count = false ∧
    LakeOhridChart.admitsSupport LakeOhridChart.count LakeOhridChart.dating = false ∧
    OhridRelease.focalHeld = (0, 77) ∧
    7 / 10 < OhridRelease.labLower ∧ OhridRelease.labLower < OhridRelease.labUpper ∧
    OhridRelease.labUpper < 8 / 10 := by
  have roles := LakeOhridChart.admit_exact_refuse_substituted_observation
  exact ⟨roles.2.2.1, roles.2.2.2.1, OhridRelease.original_census_result.2.1,
    OhridRelease.lab_interval_in_cell_seven⟩

theorem focal_count_charts_use_one_law (p : ℚ) (law : p = OhridRelease.commonFocalRate) :
    (1 - p) ^ OhridRelease.focalHeld.2 = (1 - (1 / 17262 : ℚ)) ^ 77 := by
  rw [law, OhridRelease.original_census_result.2.2, OhridRelease.original_census_result.2.1]

#print axioms fit_and_producer_use_the_same_two_supports
#print axioms observation_operators_remain_separate
#print axioms focal_count_charts_use_one_law
#print axioms OhridRelease.original_date_band_score_order
#print axioms OhridStudyCustody.local_issue_precedes_both_releases
#print axioms OhridStudyCustody.target_at_issue_refused

end GeoLean.OneStrata.R01.OhridApplication
