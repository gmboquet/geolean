import ConservativeCellTransfer

namespace GeoLean.SelectedConservativeReceiverNegative

open GeoLean.FEM.ConservativeCellTransfer
open private GeoLean.ConservativeCellTransferFixture.selected
  GeoLean.ConservativeCellTransferFixture.checked from ConservativeCellTransfer

private abbrev selected := GeoLean.ConservativeCellTransferFixture.selected
private abbrev checked := GeoLean.ConservativeCellTransferFixture.checked
private def changed : Selection :=
  { selected with receiver :=
      { selected.receiver with original :=
          { selected.receiver.original with digest := "foreign-receiver-geometry" } } }

theorem changed_receiver_is_admitted_under_its_own_selection :
    (CheckedTransfer.check changed changed).isSome = true := by
  decide +kernel

private def changedChecked : CheckedTransfer changed changed :=
  (CheckedTransfer.check changed changed).get changed_receiver_is_admitted_under_its_own_selection

theorem changed_receiver_keeps_coordinates_and_output :
    changed.receiver.original.digest ≠ selected.receiver.original.digest ∧
      changed.receiver.original.bytes = selected.receiver.original.bytes ∧
      changed.receiver.cells = selected.receiver.cells ∧
      List.ofFn changedChecked.remap = List.ofFn checked.remap := by
  decide +kernel

theorem changed_receiver_is_refused_under_the_original_selection :
    (CheckedTransfer.check selected changed).isNone = true := by
  decide +kernel

#print axioms changed_receiver_is_admitted_under_its_own_selection
#print axioms changed_receiver_keeps_coordinates_and_output
#print axioms changed_receiver_is_refused_under_the_original_selection

end GeoLean.SelectedConservativeReceiverNegative
