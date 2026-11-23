import GeoLean.Statistics.SharedHistoryCoverage

namespace GeoLean.SharedHistoryCoverageFixture

open GeoLean.Statistics.SharedHistoryCoverage MeasureTheory

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def design : Design :=
  ⟨⟨256, 0, 1, 0, 1/10, 1/10, 1/80, 10⟩, grid / 2, ⟨1/2, 1/2⟩, 0, 1/10,
    fun _ => ⟨3/4, 3/4⟩, fun _ => ⟨1/4, 1/4⟩⟩

private def words : List (Option String) :=
  List.replicate 128 (some "0000000000000000") ++ List.replicate 127 (some "ffffffffffffffff") ++ [none]

private def counts : Counts := ⟨128, 127, 1⟩

theorem frozen_design_valid : design.Valid := by decide +kernel

theorem retained_word_counts : countWords design.cut words = some counts := by decide +kernel

theorem noncanonical_word_refused : (countWords design.cut [some "FFFFFFFFFFFFFFFF", none]).isNone := by decide +kernel

theorem retained_failure_keeps_full_support : (report design counts 0).average.upper -
    (report design counts 0).average.lower = 1/256 := by decide +kernel

theorem four_targets_share_the_risk_bound (retain : Words design → Fin design.params.count → Bool) :
    (79/80 : ℝ) ≤ (law design.params.count).real {words | ∀ j,
      (report design (tally design words (retain words)) j).interval.Contains (mix (1/2) (3/4) (1/4))} := by
  have posterior : design.posterior.Contains (1/2 : ℝ) := by norm_num [design, Band.Contains]
  have values (j : Target) : (design.first j).Contains (3/4 : ℝ) ∧ (design.second j).Contains (1/4 : ℝ) := by
    norm_num [design, Band.Contains]
  have bound := simultaneous_report design frozen_design_valid (1/2) (fun _ => 3/4) (fun _ => 1/4)
    posterior values retain
  convert bound using 1
  norm_num [design]

#print axioms frozen_design_valid
#print axioms retained_word_counts
#print axioms noncanonical_word_refused
#print axioms retained_failure_keeps_full_support
#print axioms four_targets_share_the_risk_bound

end GeoLean.SharedHistoryCoverageFixture
