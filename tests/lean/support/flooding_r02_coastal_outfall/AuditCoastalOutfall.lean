import CoastalOutfall
import CoastalOutfallNegative

open GeoLean.Flooding.R02.CoastalOutfall
open GeoLean.CoastalOutfallFixture

set_option pp.fullNames true

namespace GeoLean.CoastalOutfallAudit

def checkedOriginal : Checked original original :=
  (check original original).get original_outfall_admitted

theorem selected_original_bands_enclose_realized_transfer :
    original.ledger.netIntoInland.Contains (original.netIntoInland 3 4 1) ∧
    original.ledger.netIntoCoast.Contains (-(original.netIntoInland 3 4 1)) ∧
    original.ledger.grossIntoInland.Contains (max 0 (original.netIntoInland 3 4 1)) ∧
    original.ledger.grossIntoCoast.Contains (max 0 (-(original.netIntoInland 3 4 1))) :=
  (checkedOriginal.encloses_exchange (coastal := 3) (inland := 4) (k := 1)
    (by unfold Band.Contains; decide +kernel) (by unfold Band.Contains; decide +kernel)
    (by unfold Band.Contains; decide +kernel)).2

theorem checked_shared_outfall_closes_local_sum :
    original.inlandBalance.residual (original.netIntoInland 3 4 1) +
      original.coastalBalance.residual (-(original.netIntoInland 3 4 1)) = 0 :=
  (checkedOriginal.shared_outfall_cancels 3 4 1).trans (by decide +kernel)

end GeoLean.CoastalOutfallAudit

#check @GeoLean.Flooding.R02.CoastalOutfall.Gate.flow_monotone
#check @GeoLean.Flooding.R02.CoastalOutfall.Band.conductance_product_contains
#check @GeoLean.Flooding.R02.CoastalOutfall.check_accepts
#check @GeoLean.Flooding.R02.CoastalOutfall.Checked.encloses_exchange
#check @GeoLean.Flooding.R02.CoastalOutfall.Checked.shared_outfall_cancels
#check @GeoLean.CoastalOutfallFixture.original_outfall_admitted
#check @GeoLean.CoastalOutfallFixture.exact_directional_bands
#check @GeoLean.CoastalOutfallFixture.exact_realized_period_balances
#check @GeoLean.CoastalOutfallFixture.gate_modes_have_distinct_forward_and_reverse_behaviour
#check @GeoLean.CoastalOutfallFixture.substituted_gate_refused
#check @GeoLean.CoastalOutfallFixture.closed_gate_reconstruction_is_zero
#check @GeoLean.CoastalOutfallFixture.old_posting_refused_under_reselection
#check @GeoLean.CoastalOutfallAudit.selected_original_bands_enclose_realized_transfer
#check @GeoLean.CoastalOutfallAudit.checked_shared_outfall_closes_local_sum

#print axioms GeoLean.Flooding.R02.CoastalOutfall.Gate.flow_monotone
#print axioms GeoLean.Flooding.R02.CoastalOutfall.Band.conductance_product_contains
#print axioms GeoLean.Flooding.R02.CoastalOutfall.check_accepts
#print axioms GeoLean.Flooding.R02.CoastalOutfall.Checked.encloses_exchange
#print axioms GeoLean.Flooding.R02.CoastalOutfall.Checked.shared_outfall_cancels
#print axioms GeoLean.CoastalOutfallFixture.original_outfall_admitted
#print axioms GeoLean.CoastalOutfallFixture.exact_directional_bands
#print axioms GeoLean.CoastalOutfallFixture.exact_realized_period_balances
#print axioms GeoLean.CoastalOutfallFixture.gate_modes_have_distinct_forward_and_reverse_behaviour
#print axioms GeoLean.CoastalOutfallFixture.substituted_gate_refused
#print axioms GeoLean.CoastalOutfallFixture.closed_gate_reconstruction_is_zero
#print axioms GeoLean.CoastalOutfallFixture.old_posting_refused_under_reselection
#print axioms GeoLean.CoastalOutfallAudit.selected_original_bands_enclose_realized_transfer
#print axioms GeoLean.CoastalOutfallAudit.checked_shared_outfall_closes_local_sum
