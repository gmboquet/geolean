import FiniteVolumeTransport

namespace GeoLean.OriginalPeriodicFluxFixture

open GeoLean.FEM.FiniteVolumeTransport
open scoped BigOperators
open private GeoLean.FiniteVolumeTransportFixture.selected from FiniteVolumeTransport

private abbrev selected := GeoLean.FiniteVolumeTransportFixture.selected

private def checked : CheckedStep selected selected :=
  (CheckedStep.check selected selected).get
    GeoLean.FiniteVolumeTransportFixture.exact_original_periodic_step_admitted

private def incoming (cell : Fin selected.initial.length) : ℚ :=
  selected.parameters.outgoing selected.value (selected.periodic cell)

private def net (cell : Fin selected.initial.length) : ℚ :=
  selected.parameters.duration * (incoming cell - selected.parameters.outgoing selected.value cell)

theorem exact_periodic_face_fluxes :
    List.ofFn incoming = [1, 2, 0] ∧ checked.report.outgoing = [2, 0, 1] ∧
      List.ofFn net = [-1, 2, -1] := by
  decide +kernel

theorem exact_periodic_cell_updates :
    checked.report.values = [3, 2, 1] ∧ checked.report.initiallyWet = [true, false, true] ∧
      checked.report.finallyWet = [true, true, true] := by
  decide +kernel

theorem periodic_cell_changes_follow_face_fluxes :
    List.ofFn (fun cell => selected.parameters.width * (selected.next cell - selected.value cell)) =
      List.ofFn net := by
  congr 1
  funext cell
  exact selected.parameters.local_flux_balance checked.valid.1 selected.periodic selected.value cell

theorem exact_periodic_total_mass :
    (∑ cell, selected.parameters.width * selected.value cell) = 6 ∧
      (∑ cell, selected.parameters.width * selected.next cell) = 6 := by
  have original : (∑ cell, selected.parameters.width * selected.value cell) = 6 := by
    decide +kernel
  exact ⟨original, (selected.parameters.mass_conserved selected.periodic selected.value).trans original⟩

#print axioms exact_periodic_face_fluxes
#print axioms exact_periodic_cell_updates
#print axioms periodic_cell_changes_follow_face_fluxes
#print axioms exact_periodic_total_mass

end GeoLean.OriginalPeriodicFluxFixture
