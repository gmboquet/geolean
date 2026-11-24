import SourceReservoirCharge
import SourceReservoirChargeNegative

open GeoLean.Coupling.SourceReservoirCharge
open GeoLean.SourceReservoirChargeFixture

set_option pp.fullNames true

namespace GeoLean.SourceReservoirChargeAudit

def checkedOriginal : Checked original original :=
  (check original original).get original_geological_support_accepted

theorem exact_selected_source_budget :
    original.unallocated + (oil.remainingSource + oil.retained + oil.losses) +
      (gas.remainingSource + gas.retained + gas.losses) = 100 :=
  checkedOriginal.closes_source_budget.2.2.2

theorem exact_selected_geological_order : original.ages.Ordered :=
  checkedOriginal.valid.1

end GeoLean.SourceReservoirChargeAudit

#check @GeoLean.Coupling.SourceReservoirCharge.Component.generated_conserves
#check @GeoLean.Coupling.SourceReservoirCharge.Component.source_conserves
#check @GeoLean.Coupling.SourceReservoirCharge.Component.losses_in_intersection
#check @GeoLean.Coupling.SourceReservoirCharge.check_accepts
#check @GeoLean.Coupling.SourceReservoirCharge.Checked.closes_source_budget
#check @GeoLean.SourceReservoirChargeFixture.original_geological_support_accepted
#check @GeoLean.SourceReservoirChargeFixture.retained_oil_gas_and_exclusive_losses
#check @GeoLean.SourceReservoirChargeFixture.exact_shared_cell_loss_enclosure
#check @GeoLean.SourceReservoirChargeFixture.substituted_charge_age_refused
#check @GeoLean.SourceReservoirChargeFixture.charge_before_seal_is_invalid
#check @GeoLean.SourceReservoirChargeFixture.material_values_unchanged
#check @GeoLean.SourceReservoirChargeAudit.exact_selected_source_budget
#check @GeoLean.SourceReservoirChargeAudit.exact_selected_geological_order

#print axioms GeoLean.Coupling.SourceReservoirCharge.Component.generated_conserves
#print axioms GeoLean.Coupling.SourceReservoirCharge.Component.source_conserves
#print axioms GeoLean.Coupling.SourceReservoirCharge.Component.losses_in_intersection
#print axioms GeoLean.Coupling.SourceReservoirCharge.check_accepts
#print axioms GeoLean.Coupling.SourceReservoirCharge.Checked.closes_source_budget
#print axioms GeoLean.SourceReservoirChargeFixture.original_geological_support_accepted
#print axioms GeoLean.SourceReservoirChargeFixture.retained_oil_gas_and_exclusive_losses
#print axioms GeoLean.SourceReservoirChargeFixture.exact_shared_cell_loss_enclosure
#print axioms GeoLean.SourceReservoirChargeFixture.substituted_charge_age_refused
#print axioms GeoLean.SourceReservoirChargeFixture.charge_before_seal_is_invalid
#print axioms GeoLean.SourceReservoirChargeFixture.material_values_unchanged
#print axioms GeoLean.SourceReservoirChargeAudit.exact_selected_source_budget
#print axioms GeoLean.SourceReservoirChargeAudit.exact_selected_geological_order
