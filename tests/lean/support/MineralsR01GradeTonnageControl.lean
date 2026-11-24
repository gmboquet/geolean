import MineralsR01GradeTonnage

/-! Shrink only the second assay's interval. Block geometry, grade bounds,
assay identity and the original cutoff remain fixed. -/
namespace GeoLean.MineralsR01GradeControl

open GeoLean.Minerals.R01.GradeTonnage GeoLean.MineralsR01GradeFixture

def shortened : Assay :=
  { rowB.assay with support :=
      { rowB.assay.support with depth := { rowB.assay.support.depth with upper := 9 / 2 } } }

def changedRows : List Row := [rowA, { rowB with assay := shortened }, rowC]

theorem computed_bounds_equal_despite_shortened_support :
    calculate scope changedRows = report := by decide +kernel

theorem insufficient_whole_block_support_refused :
    accepts scope changedRows report = false := by decide +kernel

#print axioms computed_bounds_equal_despite_shortened_support
#print axioms insufficient_whole_block_support_refused

end GeoLean.MineralsR01GradeControl
