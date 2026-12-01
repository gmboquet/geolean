import GeoLean.Minerals.R01.BlockPartition

namespace GeoLean.Minerals.R01.BlockPartition.FrozenControl

open GeoLean.Minerals.R01.GradeTonnage (Band)

-- This is the first original development alternative from SciCert's R01 control.
private def slab (lower upper : ℚ) : Box := ⟨⟨lower, upper⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩
private def target : Box := slab 0 3
private def left : Block := ⟨"left", "facies-A", slab (-1) 1, ⟨1000, 2000⟩, ⟨1 / 10, 1 / 5⟩⟩
private def right : Block := ⟨"right", "facies-B", slab 1 4, ⟨500, 1000⟩, ⟨2 / 5, 1 / 2⟩⟩
private def firstResult : Contribution :=
  ⟨"left", "facies-A", slab 0 1, 1, ⟨1000, 2000⟩, ⟨1 / 10, 1 / 5⟩, ⟨100, 400⟩⟩
private def secondResult : Contribution :=
  ⟨"right", "facies-B", slab 1 3, 2, ⟨1000, 2000⟩, ⟨2 / 5, 1 / 2⟩, ⟨400, 1000⟩⟩

theorem exact_contributions : checkedPartition target [left, right] = some [firstResult, secondResult] := by
  decide +kernel

theorem exact_tonnes :
    tonnes ([firstResult, secondResult].map Contribution.dryKg) = ⟨2, 4⟩ ∧
    tonnes ([firstResult, secondResult].map Contribution.commodityKg) = ⟨1 / 2, 7 / 5⟩ := by
  decide +kernel

theorem clips_all_three_axes :
    let lower : Box := ⟨⟨-2, 4⟩, ⟨0, 4⟩, ⟨3, 6⟩⟩
    let higher : Box := ⟨⟨1, 6⟩, ⟨2, 5⟩, ⟨1, 5⟩⟩
    (lower.intersection higher).map Box.volume = some 12 := by
  decide +kernel

theorem equal_volume_with_overlap_refused :
    checkedPartition target [{left with bounds := slab 0 2}, {right with bounds := slab 1 2}] = none := by
  decide +kernel

theorem uncovered_target_refused :
    checkedPartition target [left, {right with bounds := slab 2 4}] = none := by decide +kernel

theorem outside_block_still_checks_density :
    checkedPartition target [left, right,
      {left with name := "outside", bounds := slab 3 4, density := ⟨0, 1⟩}] = none := by decide +kernel

#print axioms exact_contributions
#print axioms exact_tonnes
#print axioms clips_all_three_axes
#print axioms equal_volume_with_overlap_refused
#print axioms uncovered_target_refused
#print axioms outside_block_still_checks_density

end GeoLean.Minerals.R01.BlockPartition.FrozenControl
