import PostfireRunoffRecovery
import PostfireRunoffRecoveryNegative

open GeoLean.Coupling.PostfireRunoffRecovery
open GeoLean.PostfireRunoffRecoveryFixture

set_option pp.fullNames true

namespace GeoLean.PostfireRunoffRecoveryAudit

def checkedOriginal : Checked original original :=
  (check original original).get selected_runoff_imports_admitted

theorem selected_receiver_budget_closes :
    (original.rows.map Row.input).sum - (original.imports.map RunoffImport.amount).sum -
      (original.rows.map Row.retained).sum - (original.rows.map Row.storageChange).sum = 0 :=
  checkedOriginal.receiving_budget.2.2.trans (by decide +kernel)

theorem each_local_window_fails_narrowed_tolerance :
    |altered.horizonResidual| ≤ altered.tolerance ∧
      (∀ row ∈ altered.rows, altered.tolerance < |row.residual|) := by
  decide +kernel

end GeoLean.PostfireRunoffRecoveryAudit

#check @GeoLean.Coupling.PostfireRunoffRecovery.check_accepts
#check @GeoLean.Coupling.PostfireRunoffRecovery.Selection.budget_pass_iff
#check @GeoLean.Coupling.PostfireRunoffRecovery.Checked.receiving_budget
#check @GeoLean.Coupling.PostfireRunoffRecovery.Row.residual_enclosed
#check @GeoLean.Coupling.PostfireRunoffRecovery.Row.shared_input_storage_offset
#check @GeoLean.PostfireRunoffRecoveryFixture.selected_runoff_imports_admitted
#check @GeoLean.PostfireRunoffRecoveryFixture.local_and_horizon_balances
#check @GeoLean.PostfireRunoffRecoveryFixture.signed_second_window_residual_enclosed
#check @GeoLean.PostfireRunoffRecoveryFixture.substituted_tolerance_refused
#check @GeoLean.PostfireRunoffRecoveryFixture.zero_horizon_with_adverse_windows
#check @GeoLean.PostfireRunoffRecoveryFixture.volumes_and_original_support_fixed
#check @GeoLean.PostfireRunoffRecoveryAudit.selected_receiver_budget_closes
#check @GeoLean.PostfireRunoffRecoveryAudit.each_local_window_fails_narrowed_tolerance

#print axioms GeoLean.Coupling.PostfireRunoffRecovery.check_accepts
#print axioms GeoLean.Coupling.PostfireRunoffRecovery.Selection.budget_pass_iff
#print axioms GeoLean.Coupling.PostfireRunoffRecovery.Checked.receiving_budget
#print axioms GeoLean.Coupling.PostfireRunoffRecovery.Row.residual_enclosed
#print axioms GeoLean.Coupling.PostfireRunoffRecovery.Row.shared_input_storage_offset
#print axioms GeoLean.PostfireRunoffRecoveryFixture.selected_runoff_imports_admitted
#print axioms GeoLean.PostfireRunoffRecoveryFixture.local_and_horizon_balances
#print axioms GeoLean.PostfireRunoffRecoveryFixture.signed_second_window_residual_enclosed
#print axioms GeoLean.PostfireRunoffRecoveryFixture.substituted_tolerance_refused
#print axioms GeoLean.PostfireRunoffRecoveryFixture.zero_horizon_with_adverse_windows
#print axioms GeoLean.PostfireRunoffRecoveryFixture.volumes_and_original_support_fixed
#print axioms GeoLean.PostfireRunoffRecoveryAudit.selected_receiver_budget_closes
#print axioms GeoLean.PostfireRunoffRecoveryAudit.each_local_window_fails_narrowed_tolerance
