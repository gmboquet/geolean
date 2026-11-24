import WildfireR03ErrorChannels

namespace GeoLean.WildfireR03ErrorControl

open GeoLean.Wildfire.R03.RetrospectiveErrorChannels
open GeoLean.WildfireR03ErrorFixture

def missingStructural : Selection :=
  { selection with radii := { selection.radii with structural := none } }

theorem incomplete_budget_retains_exact_open_reason :
    accepts missingStructural missingStructural (.unresolved [.structural]) = true ∧
    accepts missingStructural missingStructural (.bounded 2 (11 / 10)) = false := by
  decide +kernel

theorem complete_original_refuses_incomplete_substitution :
    accepts selection missingStructural (.unresolved [.structural]) = false := by
  decide +kernel

#print axioms incomplete_budget_retains_exact_open_reason
#print axioms complete_original_refuses_incomplete_substitution

end GeoLean.WildfireR03ErrorControl
