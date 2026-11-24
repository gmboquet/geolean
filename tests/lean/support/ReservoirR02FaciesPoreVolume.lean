import GeoLean.ReservoirFormation.R02.FaciesPoreVolume

namespace GeoLean.ReservoirR02FaciesFixture

open GeoLean.General GeoLean.ReservoirFormation.R02.FaciesPoreVolume

private def source (name : String) : SourceIndex := ⟨"fixture:" ++ name, name.utf8ByteSize⟩

private def frame : SourceIndex := source "common coordinate frame"

private def clasticCell : Cell where
  geometry := ⟨source "clastic geometry", frame, source "clastic chart", "fixture clastic", ⟨0, 2⟩⟩
  law := ⟨source "clastic law", source "clastic chart", "fixture clastic", .clastic, ⟨0, 1⟩, ⟨1 / 4, -1 / 4⟩⟩
  extentOriginal := source "clastic extents"
  opening := ⟨0, 1 / 4⟩
  closing := ⟨1 / 2, 3 / 4⟩
  tube := [⟨0, 1 / 2⟩, ⟨1 / 4, 3 / 4⟩]

private def carbonateCell : Cell where
  geometry := ⟨source "carbonate geometry", frame, source "carbonate chart", "fixture carbonate", ⟨2, 3⟩⟩
  law := ⟨source "carbonate law", source "carbonate chart", "fixture carbonate", .carbonate, ⟨0, 1⟩, ⟨1 / 5, 1 / 5⟩⟩
  extentOriginal := source "carbonate extents"
  opening := ⟨1 / 4, 1 / 2⟩
  closing := ⟨3 / 4, 1⟩
  tube := [⟨1 / 4, 3 / 4⟩, ⟨1 / 2, 1⟩]

def selection : Selection :=
  ⟨"geolean-reservoir-r02-facies-pore-volume/1",
    ⟨source "request", source "support partition", frame, source "clock", 4, 0, 10⟩, clasticCell, carbonateCell⟩

def independentlyExpected : Report :=
  ⟨⟨⟨3 / 2, 2⟩, ⟨1 / 2, 1⟩, ⟨-3 / 2, -1 / 2⟩⟩,
    ⟨⟨1, 6 / 5⟩, ⟨7 / 5, 8 / 5⟩, ⟨1 / 5, 3 / 5⟩⟩, ⟨-13 / 10, 1 / 10⟩⟩

theorem exact_cell_volumes : selection.clastic.geometry.bulkVolume selection.support.area = 8 ∧
    selection.carbonate.geometry.bulkVolume selection.support.area = 4 := by decide +kernel

theorem exact_opposite_facies_change_enclosures : accepts selection selection independentlyExpected = true := by
  decide +kernel

theorem all_joint_changes_are_enclosed {cb ca kb ka : ℚ}
    (oldC : selection.clastic.opening.Contains cb) (newC : selection.clastic.closing.Contains ca)
    (oldK : selection.carbonate.opening.Contains kb) (newK : selection.carbonate.closing.Contains ka) :
    independentlyExpected.combinedChange.Contains
      ((selection.clastic.poreVolume 4 ca + selection.carbonate.poreVolume 4 ka) -
        (selection.clastic.poreVolume 4 cb + selection.carbonate.poreVolume 4 kb)) :=
  (checked_pore_volumes exact_opposite_facies_change_enclosures oldC newC oldK newK).2.2.2.2.2

#print axioms exact_cell_volumes
#print axioms exact_opposite_facies_change_enclosures
#print axioms all_joint_changes_are_enclosed

end GeoLean.ReservoirR02FaciesFixture
