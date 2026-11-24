import GeoLean.Wildfire.R01.OccurrenceScore

namespace GeoLean.OccurrenceScoreFixture

open GeoLean.Wildfire.R01.OccurrenceScore

-- Retrospective synthetic records and exact role pins from periods-v1.json.
def original : Selection where
  origins := {
    protocol := ⟨"sha256:6b02ee380a0f4d11a1b673bdeefa513ffec99cd86e4c31503a7b271e66e50677", 200⟩
    roster := ⟨"sha256:a5b2f48199824d9792a1cc7de572fc78463c428316bdc40a155ce99f696ad634", 142⟩
    candidate := ⟨"sha256:6be79506bf48836bc68b9ab8fd022b3e93a88b701658f5efb9e9e33a8c4ad4da", 163⟩
    reference := ⟨"sha256:7acaaceeb2cd82e1c574131f774096567b0f3e48af03da211eaffbbf778ad844", 163⟩
    observations := ⟨"sha256:df62840dbe34c32940e177ac070d8dfec4fbe4d11082c16cbf927e10cafe572a", 189⟩
    summary := ⟨"sha256:a372d312e3454f609c91a92502cdb5e44e59b511076ce6091f082bea980aae01", 589⟩
  }
  rows := [
    ⟨"period-a", 3 / 4, 1 / 2, .lightning⟩,
    ⟨"period-b", 3 / 4, 1 / 2, .human⟩,
    ⟨"period-c", 1 / 2, 1 / 2, .verifiedNoFire⟩,
    ⟨"period-d", 1 / 4, 3 / 4, .unresolved⟩
  ]
  report := {
    registeredPeriods := 4
    lightning := 1
    human := 1
    unattributed := 0
    verifiedNoFire := 1
    unresolved := 1
    scoreDifference := ⟨-7 / 32, 1 / 32⟩
  }

theorem exact_registered_rows_admitted : (check original original).isSome = true := by
  decide +kernel

theorem exact_verified_and_unresolved_counts :
    original.report.registeredPeriods = 4 ∧ original.report.lightning = 1 ∧
      original.report.human = 1 ∧ original.report.unattributed = 0 ∧
      original.report.verifiedNoFire = 1 ∧ original.report.unresolved = 1 := by
  decide +kernel

theorem exact_score_difference_bounds :
    original.report.scoreDifference.lower = -7 / 32 ∧
      original.report.scoreDifference.upper = 1 / 32 := by
  decide +kernel

#print axioms exact_registered_rows_admitted
#print axioms exact_verified_and_unresolved_counts
#print axioms exact_score_difference_bounds

end GeoLean.OccurrenceScoreFixture
