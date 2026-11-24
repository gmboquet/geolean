import GeoLean.RiverFormation.R04.RemappedStock

namespace GeoLean.RemappedStockFixture

open GeoLean.RiverFormation.R04.RemappedStock

-- Synthetic old and new supports, declared routes, and separately projected receiver records.
def original : Selection where
  origins := {
    event := ⟨"sha256:9e7798a481c842522eb59f0dc4e532e3a9c3cc535029e66a8c13f6ad5e433cbe", 145⟩
    priorSupport := ⟨"sha256:92e8c3237f324d45a27814ce30e6ac4c4542488f6db005e584ce7a6d2401f04b", 115⟩
    receiverSupport := ⟨"sha256:0fe6e9baa9e80c8e3e98f00489a87f0074ee8082a5522dff64f08d79062a7d77", 115⟩
    routeRoster := ⟨"sha256:fbf885d4e449907f6b4a374d3698ed23c18aedc0d9bebb99d00ba388ff5205c4", 253⟩
    donorStocks := ⟨"sha256:2d5577ddfd60c3b05ca7d89e78c9869da64d3d0fd9b4143515a625f88f05f887", 176⟩
    allocationMasses := ⟨"sha256:4b2b7e8de9370db51eae5e53bb447dd1683e7e3771fe4cfe3d66ee2984f68503", 318⟩
    receiverObservation := ⟨"sha256:d8ad7c3d411aeee284832ef81b0b4588a28659f92976e24e6d8ee4d1ac96ea86", 255⟩
    report := ⟨"sha256:c879a51381258a30a279984d2ce46dc777711786847a9cb7fa9bccf557705d7e", 941⟩
    context := "synthetic-support-change"
    grain := "synthetic-grain"
    before := 0
    transition := 1
    after := 2
  }
  donors := [
    { id := "old-west", opening := 10, removed := 2, eligible := ["new-west"], allocations := [⟨"new-west", 8⟩] },
    { id := "old-east", opening := 8, removed := 1, eligible := ["new-west", "new-east"], allocations := [⟨"new-west", 3⟩, ⟨"new-east", 4⟩] }
  ]
  receivers := [
    { id := "new-west", added := 1, measuredClosing := 11 },
    { id := "new-east", added := 2, measuredClosing := 7 }
  ]
  tolerance := 1 / 2
  report := {
    receivers := [
      { id := "new-west", retained := 11, added := 1, measuredClosing := 11, residual := -1, withinTolerance := false },
      { id := "new-east", retained := 4, added := 2, measuredClosing := 7, residual := 1, withinTolerance := false }
    ]
    combinedResidual := 0
    combinedWithinTolerance := true
    allReceiversWithinTolerance := false
  }

theorem exact_changed_support_admitted : (check original original).isSome = true := by
  decide +kernel

theorem exact_receiver_credits_and_observed_discrepancies :
    original.report.receivers.map ReceiverReport.retained = [11, 4] ∧
      original.report.receivers.map ReceiverReport.residual = [-1, 1] ∧
      original.report.receivers.map ReceiverReport.withinTolerance = [false, false] := by
  decide +kernel

theorem exact_combined_observed_boundaries :
    (original.donors.map Donor.opening).sum = 18 ∧
      (original.donors.map Donor.removed).sum = 3 ∧
      (original.receivers.map Receiver.added).sum = 3 ∧
      (original.receivers.map Receiver.measuredClosing).sum = 18 ∧
      original.report.combinedResidual = 0 := by
  decide +kernel

#print axioms exact_changed_support_admitted
#print axioms exact_receiver_credits_and_observed_discrepancies
#print axioms exact_combined_observed_boundaries

end GeoLean.RemappedStockFixture
