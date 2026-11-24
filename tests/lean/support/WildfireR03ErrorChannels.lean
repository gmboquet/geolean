import GeoLean.Wildfire.R03.RetrospectiveErrorChannels

namespace GeoLean.WildfireR03ErrorFixture

open GeoLean.General GeoLean.Wildfire.R03.RetrospectiveErrorChannels

private def role (name : String) : SourceIndex :=
  ⟨"fixture:" ++ name, name.utf8ByteSize⟩

def selection : Selection where
  version := "geolean-wildfire-r03-error-channels/1"
  model := "shared-release-offset-and-reused-baseline-error/v1"
  areaUnit := "GIS acres"
  support :=
    { request := role "request", uncertainty := role "uncertainty", incident := "fixture incident"
      archive := role "archive", perimeterLayer := role "perimeter-layer", baseline := role "persistence"
      comparisonWindow := role "two-comparisons" }
  radii :=
    { sharedReleaseOffset := none, calibrationResidual := some 2, holdoutResidual := some (1 / 2)
      numerical := some (1 / 20), coupling := some (1 / 10), structural := some (3 / 20)
      surrogate := some (1 / 5), inference := some (1 / 4) }

theorem exact_budget_with_optional_offset_absent :
    accepts selection selection (.bounded 2 (5 / 4)) = true ∧
    selection.radii.original .sharedReleaseOffset = none := by
  decide +kernel

theorem budget_bounds_every_row_with_one_baseline (baseline : ℚ) (effects : Fin 2 → Channel → ℚ)
    (baselineBound : ∀ cap, selection.radii.original .calibrationResidual = some cap → |baseline| ≤ cap)
    (targetBounds : ∀ row channel, channel ∈ targetChannels → ∀ cap,
      selection.radii.original channel = some cap → |effects row channel| ≤ cap) :
    |baseline| ≤ 2 ∧ ∀ row, |(targetChannels.map (effects row)).sum| ≤ 5 / 4 := by
  exact (checked_bounded_budget exact_budget_with_optional_offset_absent.1 baseline effects
    baselineBound targetBounds).2.2

#print axioms exact_budget_with_optional_offset_absent
#print axioms budget_bounds_every_row_with_one_baseline

end GeoLean.WildfireR03ErrorFixture
