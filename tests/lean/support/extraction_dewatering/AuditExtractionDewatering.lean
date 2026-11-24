import ExtractionDewatering
import ExtractionDewateringNegative

open GeoLean.Coupling.ExtractionDewatering
open GeoLean.ExtractionDewateringFixture

set_option pp.fullNames true

namespace GeoLean.ExtractionDewateringAudit

theorem original_external_budget_exact :
    |original.changed.externalResidual| ≤ 0 := by
  simpa only [add_zero] using original.changed.external_error 0 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem discrepant_receipt_external_bound :
    |altered.changed.externalResidual| ≤ 2 := by
  have bound := altered.changed.external_error 0 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact bound.trans_eq (by decide +kernel)

end GeoLean.ExtractionDewateringAudit

#check @GeoLean.Coupling.ExtractionDewatering.check_accepts
#check @GeoLean.Coupling.ExtractionDewatering.Window.external_residual_eq
#check @GeoLean.Coupling.ExtractionDewatering.Window.external_error
#check @GeoLean.Coupling.ExtractionDewatering.Window.handoff_shared_offset
#check @GeoLean.Coupling.ExtractionDewatering.Pair.drainage_delta_eq
#check @GeoLean.ExtractionDewateringFixture.exact_original_pair_admitted
#check @GeoLean.ExtractionDewateringFixture.matched_local_and_combined_budgets
#check @GeoLean.ExtractionDewateringFixture.paired_drainage_effect
#check @GeoLean.ExtractionDewateringFixture.one_changed_receipt_refused
#check @GeoLean.ExtractionDewateringFixture.external_balance_retains_local_failure
#check @GeoLean.ExtractionDewateringAudit.original_external_budget_exact
#check @GeoLean.ExtractionDewateringAudit.discrepant_receipt_external_bound

#print axioms GeoLean.Coupling.ExtractionDewatering.check_accepts
#print axioms GeoLean.Coupling.ExtractionDewatering.Window.external_residual_eq
#print axioms GeoLean.Coupling.ExtractionDewatering.Window.external_error
#print axioms GeoLean.Coupling.ExtractionDewatering.Window.handoff_shared_offset
#print axioms GeoLean.Coupling.ExtractionDewatering.Pair.drainage_delta_eq
#print axioms GeoLean.ExtractionDewateringFixture.exact_original_pair_admitted
#print axioms GeoLean.ExtractionDewateringFixture.matched_local_and_combined_budgets
#print axioms GeoLean.ExtractionDewateringFixture.paired_drainage_effect
#print axioms GeoLean.ExtractionDewateringFixture.one_changed_receipt_refused
#print axioms GeoLean.ExtractionDewateringFixture.external_balance_retains_local_failure

#print axioms GeoLean.ExtractionDewateringAudit.original_external_budget_exact
#print axioms GeoLean.ExtractionDewateringAudit.discrepant_receipt_external_bound
