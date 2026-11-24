import GeoLean.Coupling.RiverElementalReceiver

namespace GeoLean.RiverElementalReceiverFixture

open GeoLean.Coupling.RiverElementalReceiver

-- Version geolean-river-elemental-receiver-fixture/1, projected from elemental-arrival-v1.json.
def original : Selection where
  support := {
    route := ⟨"sha256:1d93259e8bb88c558e50ef9570be679626fe69764b101b62c29b5b5f60e9eafc", 110⟩
    receiverInput := ⟨"sha256:d705b6d7e1bcf94bd4970796bf5b38711238efb7ff331c33c8ec032000be3d06", 198⟩
    transferRequest := ⟨"sha256:b64d60fbb3b055e47f5287f0caa3280ae5de74d364e9496f48a058f2da43b181", 174⟩
    transferReport := ⟨"sha256:c8831dcc0dbaab26e31f674ec88fb768cbea8e995451b7694021267c1df54c57", 151⟩
    configuration := ⟨"sha256:cbfdcb2e663eceead0856af5bfc15065858edaa9aa45cc3225abe4049b153755", 249⟩
    output := ⟨"sha256:e5abbc6ed0016bf2cf82e2dda2e6471160c8dbffdd7d0bf1a0d0f2a49d52f838", 542⟩
    budgetRequest := ⟨"sha256:85084a90d718a3bd6b136eebb3333a882c74348f59f525ab40f23a14eb263eaa", 447⟩
    lineage := "synthetic-river-receiver"
    epoch := "UNIX_UTC"
    element := .nitrogen
    sourceStart := 10
    sourceFinish := 20
    travelTime := 3
  }
  arrival := {
    start := 13
    finish := 23
    dissolved := 4
    particulate := 2
  }
  step := {
    start := 13
    finish := 23
    dissolved := {
      openingColumn := 10
      openingBed := 3
      closingColumn := 10
      closingBed := 2
      delivered := 4
      exported := 2
      deposited := 1
      recycled := 1
      buried := 1
    }
    particulate := {
      openingColumn := 5
      openingBed := 4
      closingColumn := 7
      closingBed := 4
      delivered := 2
      exported := 1
      deposited := 2
      recycled := 1
      buried := 1
    }
    toParticulate := 3
    toDissolved := 1
  }
  dissolvedTolerance := 0
  particulateTolerance := 0

theorem selected_original_arrival_admitted : (check original original).isSome = true := by
  decide +kernel

theorem exact_elemental_and_local_balances :
    original.arrival.start = 13 ∧ original.arrival.finish = 23 ∧
    original.step.opening = 22 ∧ original.step.closing = 23 ∧
    original.step.arrivals = 6 ∧ original.step.exports = 3 ∧ original.step.burial = 2 ∧
    original.step.elementResidual = 0 ∧ original.localPass = true := by
  decide +kernel

theorem external_enclosure_without_internal_offsets :
    (⟨-5, 5⟩ : Band).Contains original.step.elementResidual := by
  have band := original.step.element_residual_enclosed ⟨21, 23⟩ ⟨22, 24⟩
    ⟨5, 7⟩ ⟨2, 4⟩ ⟨1, 3⟩
    (by unfold Band.Contains; decide +kernel) (by unfold Band.Contains; decide +kernel)
    (by unfold Band.Contains; decide +kernel) (by unfold Band.Contains; decide +kernel)
    (by unfold Band.Contains; decide +kernel)
  norm_num [Band.Contains] at band ⊢
  exact band

#print axioms selected_original_arrival_admitted
#print axioms exact_elemental_and_local_balances
#print axioms external_enclosure_without_internal_offsets

end GeoLean.RiverElementalReceiverFixture
