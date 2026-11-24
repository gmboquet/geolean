import ReactionConstitutiveBalance

namespace GeoLean.ReactionConstitutiveBalanceFixture

open GeoLean.Coupling.ReactionConstitutiveBalance

-- Replace one upper bound of the original interior tube.
def altered : Selection :=
  {original with tube := original.tube.modify 1 (fun band => {band with upper := 5 / 4})}

theorem changed_tube_original_refused : (check original altered).isNone = true := by
  decide +kernel

theorem interior_crossing_refused_under_reselection :
    ¬altered.FullTubeInside ∧ (check altered altered).isNone = true := by
  decide +kernel

theorem endpoint_support_and_balance_inputs_fixed :
    altered.support = original.support ∧ altered.initial = original.initial ∧ altered.final = original.final ∧
    altered.mass = original.mass ∧ altered.energy = original.energy ∧
    altered.initial.Inside altered.domain ∧ altered.final.Inside altered.domain := by
  decide +kernel

#print axioms changed_tube_original_refused
#print axioms interior_crossing_refused_under_reselection
#print axioms endpoint_support_and_balance_inputs_fixed

end GeoLean.ReactionConstitutiveBalanceFixture
