import NetworkSedimentFixture
import NetworkSedimentFixtureNegative

namespace GeoLean.NetworkSedimentAudit

open GeoLean.RiverFormation.R02.NetworkSediment
open GeoLean.NetworkSedimentFixture

def checkedOriginal : Checked original original :=
  (check original original).get exact_network_admitted

def bedrock : Reach := original.reaches[0]'(by decide +kernel)

theorem selected_network_closes_with_adverse_bedrock_reach :
    original.report.networkResidual = 0 ∧ original.report.networkWithinTolerance = true ∧
      original.report.allReachesWithinTolerance = false := by
  have member : bedrock ∈ original.reaches := by decide +kernel
  have outside : original.tolerance < |bedrock.boundaryResidual + internalNet original.edges bedrock| := by
    decide +kernel
  exact ⟨by rw [checkedOriginal.network_residual_identity]; decide +kernel,
    by decide +kernel, (checkedOriginal.local_adverse_survives member outside).2⟩

theorem unregistered_receiver_disagrees_with_outer_balance :
    altered.report.networkResidual ≠
      (altered.reaches.map Reach.boundaryIn).sum + (altered.reaches.map Reach.localSupply).sum -
        (altered.reaches.map Reach.boundaryOut).sum -
          ((altered.reaches.map Reach.closing).sum - (altered.reaches.map Reach.opening).sum) := by
  decide +kernel

end GeoLean.NetworkSedimentAudit

set_option pp.fullNames true

#check @GeoLean.RiverFormation.R02.NetworkSediment.Transfer.cancels_in_roster
#check @GeoLean.RiverFormation.R02.NetworkSediment.internal_transfers_cancel
#check @GeoLean.RiverFormation.R02.NetworkSediment.check_accepts
#check @GeoLean.RiverFormation.R02.NetworkSediment.Checked.network_residual_identity
#check @GeoLean.RiverFormation.R02.NetworkSediment.Checked.local_adverse_survives
#check @GeoLean.NetworkSedimentFixture.exact_network_admitted
#check @GeoLean.NetworkSedimentFixture.exact_local_transfers_and_adverse_decisions
#check @GeoLean.NetworkSedimentFixture.exact_open_boundary_and_stock_totals
#check @GeoLean.NetworkSedimentFixture.outside_receiver_refused
#check @GeoLean.NetworkSedimentFixture.recomputed_report_keeps_original_roster_and_mass
#check @GeoLean.NetworkSedimentFixture.outside_receiver_refused_under_reselection
#check @GeoLean.NetworkSedimentAudit.selected_network_closes_with_adverse_bedrock_reach
#check @GeoLean.NetworkSedimentAudit.unregistered_receiver_disagrees_with_outer_balance

#print axioms GeoLean.RiverFormation.R02.NetworkSediment.Transfer.cancels_in_roster
#print axioms GeoLean.RiverFormation.R02.NetworkSediment.internal_transfers_cancel
#print axioms GeoLean.RiverFormation.R02.NetworkSediment.check_accepts
#print axioms GeoLean.RiverFormation.R02.NetworkSediment.Checked.network_residual_identity
#print axioms GeoLean.RiverFormation.R02.NetworkSediment.Checked.local_adverse_survives
#print axioms GeoLean.NetworkSedimentFixture.exact_network_admitted
#print axioms GeoLean.NetworkSedimentFixture.exact_local_transfers_and_adverse_decisions
#print axioms GeoLean.NetworkSedimentFixture.exact_open_boundary_and_stock_totals
#print axioms GeoLean.NetworkSedimentFixture.outside_receiver_refused
#print axioms GeoLean.NetworkSedimentFixture.recomputed_report_keeps_original_roster_and_mass
#print axioms GeoLean.NetworkSedimentFixture.outside_receiver_refused_under_reselection
#print axioms GeoLean.NetworkSedimentAudit.selected_network_closes_with_adverse_bedrock_reach
#print axioms GeoLean.NetworkSedimentAudit.unregistered_receiver_disagrees_with_outer_balance
