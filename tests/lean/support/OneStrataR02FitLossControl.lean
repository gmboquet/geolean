import OneStrataR02FitLoss

/-! Change only the reported reference deposition coordinate in the first
pair. Both authentic fit points and every supplied loss range remain fixed. -/
namespace GeoLean.OneStrataR02FitLossControl

open GeoLean.OneStrata.R02.ReworkingDecision GeoLean.OneStrataR02FitLossFixture

def movedReference : Loss :=
  { firstRow.reference with point := { firstRow.reference.point with deposition := second.deposition } }

def changedFirst : PairedLoss := { firstRow with reference := movedReference }
def changedRows : List PairedLoss := [changedFirst, secondRow]

theorem one_coordinate_changed :
    changedFirst.reference.point = second ∧ changedFirst.reference.band = firstRow.reference.band ∧
      changedFirst.candidate = firstRow.candidate ∧ changedFirst.point = firstRow.point ∧
      (changedRows.map PairedLoss.point = selected) := by decide +kernel

theorem reference_from_different_point_refused :
    compare criteria selected changedRows = none := by decide +kernel

#print axioms one_coordinate_changed
#print axioms reference_from_different_point_refused

end GeoLean.OneStrataR02FitLossControl
