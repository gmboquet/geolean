import ReactionConstitutiveBalance
import ReactionConstitutiveBalanceNegative

open GeoLean.Coupling.ReactionConstitutiveBalance
open GeoLean.ReactionConstitutiveBalanceFixture

set_option pp.fullNames true

namespace GeoLean.ReactionConstitutiveBalanceAudit

def checkedOriginal : Checked original original :=
  (check original original).get exact_original_branch_admitted

theorem selected_mass_and_energy_enclosed :
    (original.mass.residualRange original.initial original.final).Contains
      (original.mass.residual (1 / 4) (3 / 4) 1 3) ∧
    (original.energy.residualRange original.initial original.final).Contains
      (original.energy.residual (1 / 4) (3 / 4) 8 3) := by
  have enclosures := checkedOriginal.encloses_balances
    (before := 1 / 4) (after := 3 / 4) (massIn := 1) (massOut := 3) (energyIn := 8) (energyOut := 3)
    (by unfold Band.Contains; decide +kernel) (by unfold Band.Contains; decide +kernel)
    (by unfold Band.Contains; decide +kernel) (by unfold Band.Contains; decide +kernel)
    (by unfold Band.Contains; decide +kernel) (by unfold Band.Contains; decide +kernel)
  exact enclosures.2.2

theorem fixture_shared_endpoint_offset_cancels (offset : ℚ) :
    original.mass.stock.atExtent (3 / 4 + offset) - original.mass.stock.atExtent (1 / 4 + offset) =
      original.mass.stock.atExtent (3 / 4) - original.mass.stock.atExtent (1 / 4) ∧
    original.energy.stock.atExtent (3 / 4 + offset) - original.energy.stock.atExtent (1 / 4 + offset) =
      original.energy.stock.atExtent (3 / 4) - original.energy.stock.atExtent (1 / 4) :=
  ⟨original.mass.stock.common_offset_cancels (1 / 4) (3 / 4) offset,
    original.energy.stock.common_offset_cancels (1 / 4) (3 / 4) offset⟩

end GeoLean.ReactionConstitutiveBalanceAudit

#check @GeoLean.Coupling.ReactionConstitutiveBalance.Affine.range_encloses
#check @GeoLean.Coupling.ReactionConstitutiveBalance.Affine.change_eq
#check @GeoLean.Coupling.ReactionConstitutiveBalance.Affine.change_enclosed
#check @GeoLean.Coupling.ReactionConstitutiveBalance.Affine.common_offset_cancels
#check @GeoLean.Coupling.ReactionConstitutiveBalance.Balance.residual_enclosed
#check @GeoLean.Coupling.ReactionConstitutiveBalance.check_accepts
#check @GeoLean.Coupling.ReactionConstitutiveBalance.Checked.encloses_balances
#check @GeoLean.ReactionConstitutiveBalanceFixture.exact_original_branch_admitted
#check @GeoLean.ReactionConstitutiveBalanceFixture.distinct_mass_and_energy_change_ranges
#check @GeoLean.ReactionConstitutiveBalanceFixture.exact_mass_energy_residual_bounds
#check @GeoLean.ReactionConstitutiveBalanceFixture.changed_tube_original_refused
#check @GeoLean.ReactionConstitutiveBalanceFixture.interior_crossing_refused_under_reselection
#check @GeoLean.ReactionConstitutiveBalanceFixture.endpoint_support_and_balance_inputs_fixed
#check @GeoLean.ReactionConstitutiveBalanceAudit.selected_mass_and_energy_enclosed
#check @GeoLean.ReactionConstitutiveBalanceAudit.fixture_shared_endpoint_offset_cancels

#print axioms GeoLean.Coupling.ReactionConstitutiveBalance.Affine.range_encloses
#print axioms GeoLean.Coupling.ReactionConstitutiveBalance.Affine.change_eq
#print axioms GeoLean.Coupling.ReactionConstitutiveBalance.Affine.change_enclosed
#print axioms GeoLean.Coupling.ReactionConstitutiveBalance.Affine.common_offset_cancels
#print axioms GeoLean.Coupling.ReactionConstitutiveBalance.Balance.residual_enclosed
#print axioms GeoLean.Coupling.ReactionConstitutiveBalance.check_accepts
#print axioms GeoLean.Coupling.ReactionConstitutiveBalance.Checked.encloses_balances
#print axioms GeoLean.ReactionConstitutiveBalanceFixture.exact_original_branch_admitted
#print axioms GeoLean.ReactionConstitutiveBalanceFixture.distinct_mass_and_energy_change_ranges
#print axioms GeoLean.ReactionConstitutiveBalanceFixture.exact_mass_energy_residual_bounds
#print axioms GeoLean.ReactionConstitutiveBalanceFixture.changed_tube_original_refused
#print axioms GeoLean.ReactionConstitutiveBalanceFixture.interior_crossing_refused_under_reselection
#print axioms GeoLean.ReactionConstitutiveBalanceFixture.endpoint_support_and_balance_inputs_fixed
#print axioms GeoLean.ReactionConstitutiveBalanceAudit.selected_mass_and_energy_enclosed
#print axioms GeoLean.ReactionConstitutiveBalanceAudit.fixture_shared_endpoint_offset_cancels
