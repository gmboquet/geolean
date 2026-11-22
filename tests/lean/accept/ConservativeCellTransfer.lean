import GeoLean.FEM.ConservativeCellTransfer

namespace GeoLean.ConservativeCellTransferFixture
open GeoLean.FEM.ConservativeCellTransfer MeasureTheory
open scoped BigOperators

private def sourceGrid : Grid := ⟨⟨"selected-donor-geometry", 19⟩, [⟨0, 1⟩, ⟨1, 2⟩]⟩
private def receivingGrid : Grid :=
  ⟨⟨"selected-receiver-geometry", 23⟩, [⟨0, 1 / 2⟩, ⟨1 / 2, 3 / 2⟩, ⟨3 / 2, 2⟩]⟩
private def selected : Selection :=
  ⟨⟨"original-scalar-transfer-context", 29⟩, sourceGrid, receivingGrid,
    ⟨"original-piecewise-donor-field", 31⟩, [2, 6]⟩

theorem original_geometry_and_donor_admitted : (CheckedTransfer.check selected selected).isSome = true := by
  decide +kernel

private def checked : CheckedTransfer selected selected :=
  (CheckedTransfer.check selected selected).get original_geometry_and_donor_admitted

theorem derived_receiver_field_has_exact_cell_means : List.ofFn checked.remap = [2, 4, 6] :=
  ((checked.matchesReceiver_exact [2, 4, 6]).mp (by decide +kernel)).symm

private theorem original_donor_integral :
    (∫ point, selected.donor.piecewiseConstant (fun cell => (checked.donorValue cell : ℝ)) point) = 8 := by
  rw [Grid.integral_piecewiseConstant]
  change (∑ cell : Fin 2, volume.real (selected.donor.cell cell).domain * (checked.donorValue cell : ℝ)) = 8
  rw [Fin.sum_univ_two]
  norm_num [selected, sourceGrid, Grid.cell, Interval.domain, CheckedTransfer.donorValue]

theorem receiver_real_integral_preserved :
    (∫ point, selected.receiver.piecewiseConstant (fun cell => (checked.remap cell : ℝ)) point) = 8 :=
  checked.conserves_real_integral.trans original_donor_integral

private def middle : Fin selected.receiver.cells.length := ⟨1, by decide +kernel⟩

theorem original_field_integrates_on_middle_receiver :
    (∫ point in (selected.receiver.cell middle).domain,
        selected.donor.piecewiseConstant (fun cell => (checked.donorValue cell : ℝ)) point) = 4 := by
  rw [checked.receiver_integrates_donor]
  have average : checked.remap middle = 4 := by decide +kernel
  rw [average]
  norm_num [selected, receivingGrid, middle, Grid.cell, Interval.domain]

theorem middle_receiver_uses_independent_local_donor_bounds :
    |checked.remap middle - 4| ≤ 2 := by
  apply selected.weights.remap_local_error checked.valid.2.2.2
  intro donor _
  fin_cases donor <;> decide +kernel

theorem foreign_donor_identity_refused :
    (CheckedTransfer.check selected {selected with originalField := ⟨"foreign-donor-field", 31⟩}).isNone = true := by
  decide +kernel

theorem reordered_donor_values_refused_at_original_identity :
    (CheckedTransfer.check selected {selected with values := [6, 2]}).isNone = true := by
  decide +kernel

theorem overlapping_source_cells_refused :
    let amended := {selected with donor := {sourceGrid with cells := [⟨0, 5 / 4⟩, ⟨1, 2⟩]}}
    (CheckedTransfer.check amended amended).isNone = true := by
  decide +kernel

theorem uncovered_original_donor_volume_refused :
    let shortened := {receivingGrid with cells := [⟨0, 1 / 2⟩, ⟨1 / 2, 3 / 2⟩, ⟨3 / 2, 7 / 4⟩]}
    let amended := {selected with receiver := shortened}
    (CheckedTransfer.check amended amended).isNone = true := by
  decide +kernel

theorem same_total_forged_means_refused :
    (∑ receiver, selected.weights.destinationVolume receiver * (4 : ℚ)) = 8 ∧
      checked.matchesReceiver [4, 4, 4] = false := by
  decide +kernel

#print axioms original_geometry_and_donor_admitted
#print axioms derived_receiver_field_has_exact_cell_means
#print axioms receiver_real_integral_preserved
#print axioms original_field_integrates_on_middle_receiver
#print axioms middle_receiver_uses_independent_local_donor_bounds
#print axioms foreign_donor_identity_refused
#print axioms reordered_donor_values_refused_at_original_identity
#print axioms overlapping_source_cells_refused
#print axioms uncovered_original_donor_volume_refused
#print axioms same_total_forged_means_refused

end GeoLean.ConservativeCellTransferFixture
