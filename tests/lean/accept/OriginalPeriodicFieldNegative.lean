import FiniteVolumeTransport

namespace GeoLean.OriginalPeriodicFieldNegative

open GeoLean.FEM.FiniteVolumeTransport
open private GeoLean.FiniteVolumeTransportFixture.selected from FiniteVolumeTransport

private abbrev selected := GeoLean.FiniteVolumeTransportFixture.selected

private def changed : Selection :=
  { selected with originalField := { selected.originalField with digest := "foreign-three-cell-depths" } }

theorem changed_digest_keeps_the_numeric_fixture :
    changed.originalField.digest ≠ selected.originalField.digest ∧
      changed.originalField.bytes = selected.originalField.bytes ∧
      changed.initial = selected.initial ∧
      changed.parameters = selected.parameters ∧
      changed.upstream = selected.upstream := by
  decide +kernel

theorem changed_field_is_admissible_under_its_own_selection :
    (CheckedStep.check changed changed).isSome = true := by
  decide +kernel

theorem changed_field_is_refused_under_the_original_selection :
    (CheckedStep.check selected changed).isNone = true := by
  decide +kernel

#print axioms changed_digest_keeps_the_numeric_fixture
#print axioms changed_field_is_admissible_under_its_own_selection
#print axioms changed_field_is_refused_under_the_original_selection

end GeoLean.OriginalPeriodicFieldNegative
