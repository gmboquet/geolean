import GeoLean.FEM.FiniteVolumeTransport

namespace GeoLean.FiniteVolumeTransportFixture
open GeoLean.FEM.FiniteVolumeTransport
open scoped BigOperators

private def selected : Selection :=
  ⟨⟨"selected-periodic-scalar-upwind", 19⟩, ⟨"original-equal-width-grid", 23⟩,
    ⟨"original-duration-clock", 29⟩, ⟨"original-three-cell-depths", 31⟩,
    ⟨1, 0, 1, 1 / 2⟩, [4, 0, 2], [2, 0, 1]⟩

theorem exact_original_periodic_step_admitted :
    (CheckedStep.check selected selected).isSome = true := by decide +kernel

private def checked : CheckedStep selected selected :=
  (CheckedStep.check selected selected).get exact_original_periodic_step_admitted

private def agreed : Report := ⟨[3, 2, 1], [2, 0, 1], [true, false, true], [true, true, true]⟩

theorem exact_admitted_report_matches :
    checked.report = agreed :=
  ((checked.matchesReport_exact agreed).mp (by decide +kernel)).symm

private def dryCell : Fin selected.initial.length := ⟨1, by decide +kernel⟩

theorem initially_dry_cell_wets_with_no_outflow :
    selected.value dryCell = 0 ∧ selected.parameters.outgoing selected.value dryCell = 0 ∧
      selected.next dryCell = 2 := by
  have dry : selected.value dryCell = 0 := by decide +kernel
  exact ⟨dry, checked.no_dry_outflow dryCell dry, by decide +kernel⟩

theorem actual_dry_cell_balance_uses_incoming_flux :
    selected.parameters.width * (selected.next dryCell - selected.value dryCell) = 2 :=
  (selected.parameters.local_flux_balance checked.valid.1 selected.periodic selected.value dryCell).trans
    (by decide +kernel)

theorem conservative_and_quadratic_entropy_checked :
    (∑ cell, selected.parameters.width * selected.next cell) = 6 ∧
      (∑ cell, (selected.next cell) ^ 2) = 14 ∧
      (∑ cell, selected.value cell ^ 2) = 20 ∧
      ∀ cell : Fin selected.initial.length, 0 ≤ selected.next cell := by
  refine ⟨(selected.parameters.mass_conserved selected.periodic selected.value).trans (by decide +kernel),
    by decide +kernel, by decide +kernel, checked.nonnegative_output⟩

theorem actual_entropy_dissipation_under_original_courant :
    (∑ cell, (selected.next cell) ^ 2) ≤ ∑ cell, selected.value cell ^ 2 :=
  selected.parameters.quadratic_entropy_nonincreasing checked.valid.1 selected.periodic selected.value

theorem supercritical_courant_refused :
    let invalid := {selected with parameters := {selected.parameters with finish := 3}}
    (CheckedStep.check invalid invalid).isNone = true := by
  decide +kernel

theorem zero_width_refused :
    let invalid := {selected with parameters := {selected.parameters with width := 0}}
    (CheckedStep.check invalid invalid).isNone = true := by
  decide +kernel

theorem wrong_periodic_stencil_refused :
    let invalid := {selected with upstream := [1, 2, 0]}
    (CheckedStep.check invalid invalid).isNone = true := by
  decide +kernel

theorem foreign_source_clock_refused :
    (CheckedStep.check selected {selected with clock := ⟨"different-duration-clock", 29⟩}).isNone = true := by
  decide +kernel

theorem false_dry_outflow_refused :
    checked.matchesReport {agreed with outgoing := [2, 1 / 4, 1]} = false := by
  decide +kernel

theorem false_final_dry_flag_refused :
    checked.matchesReport {agreed with finallyWet := [true, false, true]} = false := by
  decide +kernel

theorem same_mass_and_lower_entropy_cannot_replace_local_update :
    let wrong := {agreed with values := [2, 2, 2]}
    wrong.values.sum = 6 ∧ (wrong.values.map fun value => value ^ 2).sum ≤ (agreed.values.map fun value => value ^ 2).sum ∧
      checked.matchesReport wrong = false := by
  decide +kernel

#print axioms exact_original_periodic_step_admitted
#print axioms exact_admitted_report_matches
#print axioms initially_dry_cell_wets_with_no_outflow
#print axioms actual_dry_cell_balance_uses_incoming_flux
#print axioms conservative_and_quadratic_entropy_checked
#print axioms actual_entropy_dissipation_under_original_courant
#print axioms supercritical_courant_refused
#print axioms zero_width_refused
#print axioms wrong_periodic_stencil_refused
#print axioms foreign_source_clock_refused
#print axioms false_dry_outflow_refused
#print axioms false_final_dry_flag_refused
#print axioms same_mass_and_lower_entropy_cannot_replace_local_update

end GeoLean.FiniteVolumeTransportFixture
