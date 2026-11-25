import ImplicitPhaseTransfer

namespace ImplicitPhaseForeignSwitch

open GeoLean.General.ImplicitPhaseTransfer
open private GeoLean.ImplicitPhaseTransferFixture.second GeoLean.ImplicitPhaseTransferFixture.startEvent
  GeoLean.ImplicitPhaseTransferFixture.rateChange GeoLean.ImplicitPhaseTransferFixture.finalCandidate
  from ImplicitPhaseTransfer

private abbrev second := GeoLean.ImplicitPhaseTransferFixture.second
private abbrev finalCandidate := GeoLean.ImplicitPhaseTransferFixture.finalCandidate

private def changed : ScheduledStep :=
  { second with switches := [GeoLean.ImplicitPhaseTransferFixture.startEvent,
      { GeoLean.ImplicitPhaseTransferFixture.rateChange with source := ⟨"peer-switch", 31⟩ }] }

theorem changed_calendar_is_admissible_in_isolation :
    (CheckedScheduledStep.check changed changed finalCandidate).isSome = true := by
  decide +kernel

theorem original_registration_refuses_changed_switch :
    (CheckedScheduledStep.check second changed finalCandidate).isNone = true := by
  decide +kernel

#print axioms changed_calendar_is_admissible_in_isolation
#print axioms original_registration_refuses_changed_switch

end ImplicitPhaseForeignSwitch
