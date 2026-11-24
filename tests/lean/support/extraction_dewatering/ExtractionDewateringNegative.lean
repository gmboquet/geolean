import ExtractionDewatering

namespace GeoLean.ExtractionDewateringFixture

open GeoLean.Coupling.ExtractionDewatering

-- The adopted route, clock and all other projected amounts stay fixed.
def altered : Pair :=
  {original with changed := {original.changed with receivedDewatering := 6}}

theorem one_changed_receipt_refused : (check original altered).isNone = true := by
  decide +kernel

theorem external_balance_retains_local_failure :
    altered.support = original.support ∧ altered.baseline = original.baseline ∧
    altered.changed.externalResidual = 0 ∧ altered.changed.siteResidual = 0 ∧
    altered.changed.handoffResidual = 1 ∧ altered.changed.receiverResidual = 1 := by
  decide +kernel

#print axioms one_changed_receipt_refused
#print axioms external_balance_retains_local_failure

end GeoLean.ExtractionDewateringFixture
