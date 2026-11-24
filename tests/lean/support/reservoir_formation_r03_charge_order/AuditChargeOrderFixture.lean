import ChargeOrderFixture
import ChargeOrderFixtureNegative

namespace GeoLean.ChargeOrderAudit

open GeoLean.ReservoirFormation.R03.ChargeOrder
open GeoLean.ChargeOrderFixture

def checkedOriginal : Checked original original :=
  (check original original).get exact_joint_cell_admitted

theorem shared_cell_has_strict_trap_and_seal_order {coordinate : ℚ}
    (inCell : original.first.coordinate ≤ coordinate ∧ coordinate ≤ original.last.coordinate) :
    let ages := original.agesAt coordinate
    ages.Ordered ∧ 0 < ages.trapAge - ages.chargeAge ∧ 0 < ages.sealAge - ages.chargeAge := by
  have bounds := checkedOriginal.gaps_enclosed inCell
  have trapLower : 0 < original.report.trapGap.lower := by decide +kernel
  have sealLower : 0 < original.report.sealGap.lower := by decide +kernel
  exact ⟨(checkedOriginal.shared_chronology_in_cell inCell).2,
    trapLower.trans_le bounds.1.1, sealLower.trans_le bounds.2.1⟩

theorem both_gap_envelopes_pair_exact_attaining_endpoints :
    (original.agesAt 2).trapAge - (original.agesAt 2).chargeAge = 15 ∧
      (original.agesAt 6).trapAge - (original.agesAt 6).chargeAge = 2 ∧
      (original.agesAt 2).sealAge - (original.agesAt 2).chargeAge = 5 ∧
      (original.agesAt 6).sealAge - (original.agesAt 6).chargeAge = 20 := by
  decide +kernel

end GeoLean.ChargeOrderAudit

set_option pp.fullNames true

#check @GeoLean.ReservoirFormation.R03.ChargeOrder.mixed_ages_ordered
#check @GeoLean.ReservoirFormation.R03.ChargeOrder.blend_in_endpoint_band
#check @GeoLean.ReservoirFormation.R03.ChargeOrder.check_accepts
#check @GeoLean.ReservoirFormation.R03.ChargeOrder.Selection.position_in_unit
#check @GeoLean.ReservoirFormation.R03.ChargeOrder.Checked.shared_chronology_in_cell
#check @GeoLean.ReservoirFormation.R03.ChargeOrder.Checked.gaps_enclosed
#check @GeoLean.ChargeOrderFixture.exact_joint_cell_admitted
#check @GeoLean.ChargeOrderFixture.exact_shared_midpoint
#check @GeoLean.ChargeOrderFixture.exact_distinct_gap_bounds_and_crossed_marginal_extrema
#check @GeoLean.ChargeOrderFixture.late_seal_refused
#check @GeoLean.ChargeOrderFixture.unchanged_charge_trap_and_coordinate
#check @GeoLean.ChargeOrderFixture.seal_younger_than_charge_refused_on_reselection
#check @GeoLean.ChargeOrderAudit.shared_cell_has_strict_trap_and_seal_order
#check @GeoLean.ChargeOrderAudit.both_gap_envelopes_pair_exact_attaining_endpoints

#print axioms GeoLean.ReservoirFormation.R03.ChargeOrder.mixed_ages_ordered
#print axioms GeoLean.ReservoirFormation.R03.ChargeOrder.blend_in_endpoint_band
#print axioms GeoLean.ReservoirFormation.R03.ChargeOrder.check_accepts
#print axioms GeoLean.ReservoirFormation.R03.ChargeOrder.Selection.position_in_unit
#print axioms GeoLean.ReservoirFormation.R03.ChargeOrder.Checked.shared_chronology_in_cell
#print axioms GeoLean.ReservoirFormation.R03.ChargeOrder.Checked.gaps_enclosed
#print axioms GeoLean.ChargeOrderFixture.exact_joint_cell_admitted
#print axioms GeoLean.ChargeOrderFixture.exact_shared_midpoint
#print axioms GeoLean.ChargeOrderFixture.exact_distinct_gap_bounds_and_crossed_marginal_extrema
#print axioms GeoLean.ChargeOrderFixture.late_seal_refused
#print axioms GeoLean.ChargeOrderFixture.unchanged_charge_trap_and_coordinate
#print axioms GeoLean.ChargeOrderFixture.seal_younger_than_charge_refused_on_reselection
#print axioms GeoLean.ChargeOrderAudit.shared_cell_has_strict_trap_and_seal_order
#print axioms GeoLean.ChargeOrderAudit.both_gap_envelopes_pair_exact_attaining_endpoints
