import RiverElementalReceiver
import RiverElementalReceiverNegative

open GeoLean.Coupling.RiverElementalReceiver
open GeoLean.RiverElementalReceiverFixture

set_option pp.fullNames true

namespace GeoLean.RiverElementalReceiverAudit

def checkedOriginal : Checked original original :=
  (check original original).get selected_original_arrival_admitted

theorem original_arrivals_equal_selected_total : original.step.arrivals = 6 :=
  checkedOriginal.retains_arrival_budget.2.2.1.trans (by decide +kernel)

theorem aggregate_closure_keeps_local_refusal :
    altered.step.elementResidual = 0 ∧ ¬altered.LocalWithin := by
  refine ⟨aggregate_closure_retains_adverse_local_budgets.1, ?_⟩
  intro inTolerance
  have pass := altered.local_pass_iff.mpr inTolerance
  rw [aggregate_closure_retains_adverse_local_budgets.2.2.2.2.2] at pass
  contradiction

end GeoLean.RiverElementalReceiverAudit

#check @GeoLean.Coupling.RiverElementalReceiver.Step.internal_exchange_cancels
#check @GeoLean.Coupling.RiverElementalReceiver.Step.element_residual_enclosed
#check @GeoLean.Coupling.RiverElementalReceiver.check_accepts
#check @GeoLean.Coupling.RiverElementalReceiver.Checked.retains_arrival_budget
#check @GeoLean.Coupling.RiverElementalReceiver.Selection.local_pass_iff
#check @GeoLean.RiverElementalReceiverFixture.selected_original_arrival_admitted
#check @GeoLean.RiverElementalReceiverFixture.exact_elemental_and_local_balances
#check @GeoLean.RiverElementalReceiverFixture.external_enclosure_without_internal_offsets
#check @GeoLean.RiverElementalReceiverFixture.substituted_phase_transfer_refused
#check @GeoLean.RiverElementalReceiverFixture.aggregate_closure_retains_adverse_local_budgets
#check @GeoLean.RiverElementalReceiverFixture.original_arrival_and_external_amounts_fixed
#check @GeoLean.RiverElementalReceiverAudit.original_arrivals_equal_selected_total
#check @GeoLean.RiverElementalReceiverAudit.aggregate_closure_keeps_local_refusal

#print axioms GeoLean.Coupling.RiverElementalReceiver.Step.internal_exchange_cancels
#print axioms GeoLean.Coupling.RiverElementalReceiver.Step.element_residual_enclosed
#print axioms GeoLean.Coupling.RiverElementalReceiver.check_accepts
#print axioms GeoLean.Coupling.RiverElementalReceiver.Checked.retains_arrival_budget
#print axioms GeoLean.Coupling.RiverElementalReceiver.Selection.local_pass_iff
#print axioms GeoLean.RiverElementalReceiverFixture.selected_original_arrival_admitted
#print axioms GeoLean.RiverElementalReceiverFixture.exact_elemental_and_local_balances
#print axioms GeoLean.RiverElementalReceiverFixture.external_enclosure_without_internal_offsets
#print axioms GeoLean.RiverElementalReceiverFixture.substituted_phase_transfer_refused
#print axioms GeoLean.RiverElementalReceiverFixture.aggregate_closure_retains_adverse_local_budgets
#print axioms GeoLean.RiverElementalReceiverFixture.original_arrival_and_external_amounts_fixed
#print axioms GeoLean.RiverElementalReceiverAudit.original_arrivals_equal_selected_total
#print axioms GeoLean.RiverElementalReceiverAudit.aggregate_closure_keeps_local_refusal
