import GeoLean.OneStrata.R01.WindowEligibility

namespace GeoLean.OneStrata.R01.WindowEligibilityFixture

open GeoLean.OneStrata.R01.WindowEligibility

private def recordedNeighbor (index : Nat) : Position := ⟨index, true, some ⟨2057 / 10, 237⟩⟩

-- The archived Cerro Las Lajas response reports this exact ordered window
-- roster. Coverage is assumed for the single-context projection.
private def withWindow (mask : Option Bounds) : List Position :=
  ⟨0, true, mask⟩ :: [1, 2, 3, 4].map recordedNeighbor

private def reported := withWindow (some ⟨0, 700⟩)

theorem reported_covering_window_retains_all_five_rows :
    retained reported = [0, 1, 2, 3, 4] := by
  decide +kernel

-- Conditional control for the supplied source branch with no fallback at
-- the masked target. It represents no observed no-window response.
theorem unresolved_mask_changes_the_ordered_roster :
    retained (withWindow none) = [1, 2, 3, 4] ∧
    sameEligibility reported (withWindow none) = false := by
  decide +kernel

theorem resolved_fallback_keeps_eligibility_and_reversed_bounds_do_not :
    sameEligibility reported (withWindow (some ⟨0, 700⟩)) = true ∧
    sameEligibility reported (withWindow (some ⟨700, 0⟩)) = false := by
  decide +kernel

#print axioms reported_covering_window_retains_all_five_rows
#print axioms unresolved_mask_changes_the_ordered_roster
#print axioms resolved_fallback_keeps_eligibility_and_reversed_bounds_do_not

end GeoLean.OneStrata.R01.WindowEligibilityFixture
