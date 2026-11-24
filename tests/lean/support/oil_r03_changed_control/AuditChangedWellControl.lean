import ChangedWellControl
import ChangedWellControlNegative

namespace GeoLean.ChangedWellControlAudit

open GeoLean.Oil.R03.ChangedWellControl
open GeoLean.ChangedWellControlFixture

def checkedOriginal : Checked original original :=
  (check original original).get original_control_admits_both_independent_phase_rates

theorem original_single_slot_produces_exact_cumulative_contrast :
    (original.changed.map Row.liquidAmount).sum - (original.baseline.map Row.liquidAmount).sum = 15 / 2 ∧
    (original.changed.map Row.gasAmount).sum - (original.baseline.map Row.gasAmount).sum = 45 / 2 := by
  have h := checkedOriginal.exact_phase_changes
  exact ⟨h.2.1.trans (by decide +kernel), h.2.2.trans (by decide +kernel)⟩

theorem stale_liquid_rate_fails_despite_agreeing_pressure_and_gas :
    altered.changedEndpoints.map Endpoints.pressure = original.changedEndpoints.map Endpoints.pressure ∧
    altered.changedEndpoints.map Endpoints.gasRate = original.changedEndpoints.map Endpoints.gasRate ∧
    (check altered altered).isNone = true :=
  ⟨pressure_and_gas_still_match.1, pressure_and_gas_still_match.2.1, stale_rate_refused_under_reselection⟩

end GeoLean.ChangedWellControlAudit

set_option pp.fullNames true

#check @GeoLean.Oil.R03.ChangedWellControl.Row.phase_rates_sum
#check @GeoLean.Oil.R03.ChangedWellControl.Row.setpoint_antitone
#check @GeoLean.Oil.R03.ChangedWellControl.check_accepts
#check @GeoLean.Oil.R03.ChangedWellControl.Checked.exact_registrations
#check @GeoLean.Oil.R03.ChangedWellControl.Checked.exact_phase_changes
#check @GeoLean.ChangedWellControlFixture.original_control_admits_both_independent_phase_rates
#check @GeoLean.ChangedWellControlFixture.changed_slot_rate_cap_and_pressures
#check @GeoLean.ChangedWellControlFixture.exact_integrated_phase_amounts
#check @GeoLean.ChangedWellControlFixture.stale_liquid_rate_refused
#check @GeoLean.ChangedWellControlFixture.pressure_and_gas_still_match
#check @GeoLean.ChangedWellControlFixture.stale_rate_refused_under_reselection
#check @GeoLean.ChangedWellControlAudit.original_single_slot_produces_exact_cumulative_contrast
#check @GeoLean.ChangedWellControlAudit.stale_liquid_rate_fails_despite_agreeing_pressure_and_gas

#print axioms GeoLean.Oil.R03.ChangedWellControl.Row.phase_rates_sum
#print axioms GeoLean.Oil.R03.ChangedWellControl.Row.setpoint_antitone
#print axioms GeoLean.Oil.R03.ChangedWellControl.check_accepts
#print axioms GeoLean.Oil.R03.ChangedWellControl.Checked.exact_registrations
#print axioms GeoLean.Oil.R03.ChangedWellControl.Checked.exact_phase_changes
#print axioms GeoLean.ChangedWellControlFixture.original_control_admits_both_independent_phase_rates
#print axioms GeoLean.ChangedWellControlFixture.changed_slot_rate_cap_and_pressures
#print axioms GeoLean.ChangedWellControlFixture.exact_integrated_phase_amounts
#print axioms GeoLean.ChangedWellControlFixture.stale_liquid_rate_refused
#print axioms GeoLean.ChangedWellControlFixture.pressure_and_gas_still_match
#print axioms GeoLean.ChangedWellControlFixture.stale_rate_refused_under_reselection
#print axioms GeoLean.ChangedWellControlAudit.original_single_slot_produces_exact_cumulative_contrast
#print axioms GeoLean.ChangedWellControlAudit.stale_liquid_rate_fails_despite_agreeing_pressure_and_gas
