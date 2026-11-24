import RiverElementalReceiver

namespace GeoLean.RiverElementalReceiverFixture

open GeoLean.Coupling.RiverElementalReceiver

-- Both original arrivals, physical coordinates and external amounts stay fixed.
def altered : Selection := {original with step := {original.step with toParticulate := 4}}

theorem substituted_phase_transfer_refused : (check original altered).isNone = true := by
  decide +kernel

theorem aggregate_closure_retains_adverse_local_budgets :
    altered.step.elementResidual = 0 ∧
    altered.step.dissolved.columnResidual altered.step.toParticulate altered.step.toDissolved = 1 ∧
    altered.step.particulate.columnResidual altered.step.toDissolved altered.step.toParticulate = -1 ∧
    altered.step.dissolved.bedResidual = 0 ∧ altered.step.particulate.bedResidual = 0 ∧
    altered.localPass = false := by
  decide +kernel

theorem original_arrival_and_external_amounts_fixed :
    altered.support = original.support ∧ altered.arrival = original.arrival ∧
    altered.step.opening = original.step.opening ∧ altered.step.closing = original.step.closing ∧
    altered.step.arrivals = original.step.arrivals ∧ altered.step.exports = original.step.exports ∧
    altered.step.burial = original.step.burial ∧ (check altered altered).isSome = true := by
  decide +kernel

#print axioms substituted_phase_transfer_refused
#print axioms aggregate_closure_retains_adverse_local_budgets
#print axioms original_arrival_and_external_amounts_fixed

end GeoLean.RiverElementalReceiverFixture
