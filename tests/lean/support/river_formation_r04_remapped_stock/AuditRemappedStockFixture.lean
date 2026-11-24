import RemappedStockFixture
import RemappedStockFixtureNegative

namespace GeoLean.RemappedStockAudit

open GeoLean.RiverFormation.R04.RemappedStock
open GeoLean.RemappedStockFixture

def checkedOriginal : Checked original original :=
  (check original original).get exact_changed_support_admitted

def east : Receiver := original.receivers[1]'(by decide +kernel)

theorem closed_combined_stock_retains_adverse_receiver :
    original.report.combinedResidual = 0 ∧
      ∃ row ∈ original.report.receivers, row.id = "new-east" ∧ row.residual = 1 ∧ row.withinTolerance = false := by
  have member : east ∈ original.receivers := by decide +kernel
  refine ⟨by rw [checkedOriginal.receiver_residual_identity]; decide +kernel,
    east.report (original.donors.flatMap Donor.allocations) original.tolerance,
    checkedOriginal.local_residual_retained member, ?_⟩
  decide +kernel

theorem zero_aggregate_persists_in_refused_overlap :
    altered.report.combinedResidual = original.report.combinedResidual ∧
      altered.report.receivers.map ReceiverReport.residual ≠ original.report.receivers.map ReceiverReport.residual ∧
      (check altered altered).isNone = true := by
  decide +kernel

end GeoLean.RemappedStockAudit

set_option pp.fullNames true

#check @GeoLean.RiverFormation.R04.RemappedStock.sum_registered_credits
#check @GeoLean.RiverFormation.R04.RemappedStock.donor_stock_identity
#check @GeoLean.RiverFormation.R04.RemappedStock.check_accepts
#check @GeoLean.RiverFormation.R04.RemappedStock.Checked.receiver_residual_identity
#check @GeoLean.RiverFormation.R04.RemappedStock.Checked.local_residual_retained
#check @GeoLean.RemappedStockFixture.exact_changed_support_admitted
#check @GeoLean.RemappedStockFixture.exact_receiver_credits_and_observed_discrepancies
#check @GeoLean.RemappedStockFixture.exact_combined_observed_boundaries
#check @GeoLean.RemappedStockFixture.unsupported_overlap_refused
#check @GeoLean.RemappedStockFixture.unchanged_boundaries_and_combined_balance
#check @GeoLean.RemappedStockFixture.registered_receiver_without_eligibility_refused_on_reselection
#check @GeoLean.RemappedStockAudit.closed_combined_stock_retains_adverse_receiver
#check @GeoLean.RemappedStockAudit.zero_aggregate_persists_in_refused_overlap

#print axioms GeoLean.RiverFormation.R04.RemappedStock.sum_registered_credits
#print axioms GeoLean.RiverFormation.R04.RemappedStock.donor_stock_identity
#print axioms GeoLean.RiverFormation.R04.RemappedStock.check_accepts
#print axioms GeoLean.RiverFormation.R04.RemappedStock.Checked.receiver_residual_identity
#print axioms GeoLean.RiverFormation.R04.RemappedStock.Checked.local_residual_retained
#print axioms GeoLean.RemappedStockFixture.exact_changed_support_admitted
#print axioms GeoLean.RemappedStockFixture.exact_receiver_credits_and_observed_discrepancies
#print axioms GeoLean.RemappedStockFixture.exact_combined_observed_boundaries
#print axioms GeoLean.RemappedStockFixture.unsupported_overlap_refused
#print axioms GeoLean.RemappedStockFixture.unchanged_boundaries_and_combined_balance
#print axioms GeoLean.RemappedStockFixture.registered_receiver_without_eligibility_refused_on_reselection
#print axioms GeoLean.RemappedStockAudit.closed_combined_stock_retains_adverse_receiver
#print axioms GeoLean.RemappedStockAudit.zero_aggregate_persists_in_refused_overlap
