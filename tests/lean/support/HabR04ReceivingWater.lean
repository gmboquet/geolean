import GeoLean.HAB.R04.ReceivingWater

namespace GeoLean.HabR04WaterFixture

open GeoLean.General GeoLean.HAB.R04.ReceivingWater
open GeoLean.Coupling.ReactionConstitutiveBalance (Band)

private def source (name : String) : SourceIndex := ⟨"fixture:" ++ name, name.utf8ByteSize⟩

private def point (amount : ℚ) : Band := ⟨amount, amount⟩

private theorem point_contains (amount : ℚ) : (point amount).Contains amount := ⟨le_rfl, le_rfl⟩

def selection : Selection where
  version := "geolean-hab-r04-receiving-water/1"
  support :=
    { request := source "request", receiverInput := source "receiving-water"
      arrivalReceipt := source "arrival-receipt", configuration := source "configuration"
      observations := source "volume-observations", receiver := "fixture receiver", epoch := "fixture epoch"
      first := ⟨0, 10⟩, second := ⟨10, 20⟩ }
  openingVolume := point 10
  first := ⟨⟨0, 10⟩, ⟨12, 13⟩, point 0, point 1⟩
  second := ⟨⟨10, 20⟩, point 11, point 0, point 0⟩
  tolerance := 0

def independentlyExpected : Report :=
  ⟨⟨⟨1, 2⟩, .adverse⟩, ⟨⟨-2, -1⟩, .adverse⟩, ⟨point 0, .within⟩⟩

theorem signed_local_failures_are_retained : accepts selection selection independentlyExpected = true := by
  decide +kernel

theorem all_shared_middle_values_have_balanced_horizon {middle : ℚ}
    (common : selection.first.endVolume.Contains middle) :
    independentlyExpected.first.Evidence (residual 10 middle 0 1) 0 ∧
    independentlyExpected.second.Evidence (residual middle 11 0 0) 0 ∧
    independentlyExpected.horizon.Evidence (residual 10 middle 0 1 + residual middle 11 0 0) 0 :=
  (checked_partition_balance signed_local_failures_are_retained
    (point_contains 10) common (point_contains 11) (point_contains 0) (point_contains 0)
    (point_contains 1) (point_contains 0)).2.2

#print axioms signed_local_failures_are_retained
#print axioms all_shared_middle_values_have_balanced_horizon

end GeoLean.HabR04WaterFixture
