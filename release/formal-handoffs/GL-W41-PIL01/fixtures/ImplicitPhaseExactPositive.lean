import ImplicitPhaseTransfer

namespace ImplicitPhaseExactPositive

open GeoLean.General.ImplicitPhaseTransfer GeoLean.ImplicitPhaseTransferFixture
open private GeoLean.ImplicitPhaseTransferFixture.first GeoLean.ImplicitPhaseTransferFixture.second
  GeoLean.ImplicitPhaseTransferFixture.firstCandidate GeoLean.ImplicitPhaseTransferFixture.finalCandidate
  from ImplicitPhaseTransfer

private abbrev first := GeoLean.ImplicitPhaseTransferFixture.first
private abbrev second := GeoLean.ImplicitPhaseTransferFixture.second
private abbrev firstCandidate := GeoLean.ImplicitPhaseTransferFixture.firstCandidate
private abbrev finalCandidate := GeoLean.ImplicitPhaseTransferFixture.finalCandidate
private abbrev rebased : Step := { second.step with before := first.step.exact }

theorem exact_original_residuals :
    first.step.residual firstCandidate = 101 / 100 ∧ second.step.residual finalCandidate = 1 / 100 := by
  decide +kernel

theorem exact_reference_and_reported_errors :
    first.step.exact = ⟨1, 100⟩ ∧ rebased.exact = ⟨1 / 2, 201 / 2⟩ ∧
      finalCandidate.donor - rebased.exact.donor = 1 / 100 ∧
      finalCandidate.recipient - rebased.exact.recipient = -(1 / 100) := by
  decide +kernel

#print axioms GeoLean.ImplicitPhaseTransferFixture.consecutive_switch_steps_are_checked
#print axioms GeoLean.ImplicitPhaseTransferFixture.switched_second_step_propagates_first_error
#print axioms exact_original_residuals
#print axioms exact_reference_and_reported_errors

end ImplicitPhaseExactPositive
