import PostfireRunoffRecovery

namespace GeoLean.PostfireRunoffRecoveryFixture

open GeoLean.Coupling.PostfireRunoffRecovery

-- Only the tolerance is altered. Both source windows and receiver slots stay fixed.
def altered : Selection := {original with tolerance := 1 / 2}

theorem substituted_tolerance_refused : (check original altered).isNone = true := by
  decide +kernel

theorem zero_horizon_with_adverse_windows :
    altered.horizonResidual = 0 ∧ (altered.rows.map Row.residual) = [1, -1] ∧
    altered.budgetPass = false := by
  decide +kernel

theorem volumes_and_original_support_fixed :
    altered.support = original.support ∧ altered.rows = original.rows ∧
    altered.imports = original.imports ∧ (check altered altered).isSome = true := by
  decide +kernel

#print axioms substituted_tolerance_refused
#print axioms zero_horizon_with_adverse_windows
#print axioms volumes_and_original_support_fixed

end GeoLean.PostfireRunoffRecoveryFixture
