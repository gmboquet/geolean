import RecoverySedimentFixture
import RecoverySedimentFixtureNegative

namespace GeoLean.RecoverySedimentAudit

open GeoLean.Wildfire.R04.RecoverySediment
open GeoLean.RecoverySedimentFixture

def checkedOriginal : Checked original original :=
  (check original original).get exact_linked_rows_admitted

def middle : Window := original.rows[1]'(by decide +kernel)

theorem selected_horizon_closes_and_middle_window_fails :
    original.report.horizonResidual = 0 ∧ original.report.horizonWithinTolerance = true ∧
      original.report.allWindowsWithinTolerance = false := by
  have member : middle ∈ original.rows := by decide +kernel
  have adverse : original.tolerance < |middle.residual| := by decide +kernel
  exact ⟨by rw [checkedOriginal.horizon_residual_identity]; decide +kernel,
    by decide +kernel, checkedOriginal.adverse_window_precludes_local_tolerance member adverse⟩

theorem recomputed_gap_violates_end_to_end_balance :
    altered.report.horizonResidual ≠
      (altered.rows.map Window.input).sum - altered.report.totalOutlet -
      (altered.rows.map Window.stabilized).sum -
      (altered.origins.finalStock - altered.origins.initialStock) := by
  decide +kernel

end GeoLean.RecoverySedimentAudit

set_option pp.fullNames true

#check @GeoLean.Wildfire.R04.RecoverySediment.follows_storage_telescopes
#check @GeoLean.Wildfire.R04.RecoverySediment.sum_residual_balance
#check @GeoLean.Wildfire.R04.RecoverySediment.check_accepts
#check @GeoLean.Wildfire.R04.RecoverySediment.Checked.exact_window_reports
#check @GeoLean.Wildfire.R04.RecoverySediment.Checked.horizon_residual_identity
#check @GeoLean.Wildfire.R04.RecoverySediment.Checked.adverse_window_precludes_local_tolerance
#check @GeoLean.RecoverySedimentFixture.exact_linked_rows_admitted
#check @GeoLean.RecoverySedimentFixture.exact_window_and_horizon_balances
#check @GeoLean.RecoverySedimentFixture.exact_terminal_stock_change_and_outlet
#check @GeoLean.RecoverySedimentFixture.stock_gap_refused
#check @GeoLean.RecoverySedimentFixture.recomputed_report_retains_fluxes_and_terminal_stocks
#check @GeoLean.RecoverySedimentFixture.stock_gap_refused_under_reselection
#check @GeoLean.RecoverySedimentAudit.selected_horizon_closes_and_middle_window_fails
#check @GeoLean.RecoverySedimentAudit.recomputed_gap_violates_end_to_end_balance

#print axioms GeoLean.Wildfire.R04.RecoverySediment.follows_storage_telescopes
#print axioms GeoLean.Wildfire.R04.RecoverySediment.sum_residual_balance
#print axioms GeoLean.Wildfire.R04.RecoverySediment.check_accepts
#print axioms GeoLean.Wildfire.R04.RecoverySediment.Checked.exact_window_reports
#print axioms GeoLean.Wildfire.R04.RecoverySediment.Checked.horizon_residual_identity
#print axioms GeoLean.Wildfire.R04.RecoverySediment.Checked.adverse_window_precludes_local_tolerance
#print axioms GeoLean.RecoverySedimentFixture.exact_linked_rows_admitted
#print axioms GeoLean.RecoverySedimentFixture.exact_window_and_horizon_balances
#print axioms GeoLean.RecoverySedimentFixture.exact_terminal_stock_change_and_outlet
#print axioms GeoLean.RecoverySedimentFixture.stock_gap_refused
#print axioms GeoLean.RecoverySedimentFixture.recomputed_report_retains_fluxes_and_terminal_stocks
#print axioms GeoLean.RecoverySedimentFixture.stock_gap_refused_under_reselection
#print axioms GeoLean.RecoverySedimentAudit.selected_horizon_closes_and_middle_window_fails
#print axioms GeoLean.RecoverySedimentAudit.recomputed_gap_violates_end_to_end_balance
