import GeoLean.Statistics.FrontierQubitSource

namespace GeoLean.FrontierQubitFixture

open GeoLean.Qubit
open GeoLean.Language.V1.QubitClaims (Finding)
open GeoLean.Statistics
open GeoLean.Statistics.FrontierQubitShots (Counts Rates)
open GeoLean.Wire

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

private structure Inputs where
  review : String
  request : String
  claim : String
  result : String
  referenceRequest : String
  referenceClaim : String
  referenceResult : String

private def replayBoth (inputs : Inputs) (finding : Finding) (counts : Counts) (rates : Rates) :
    Option Unit := do
  let review ← (FrontierClaim.replay (raw inputs.review) limits).toOption
  let primary ← (FrontierQubitSource.replay (raw inputs.request) (raw inputs.claim) (raw inputs.result) limits).toOption
  let reference ← (FrontierQubitSource.replay (raw inputs.referenceRequest) (raw inputs.referenceClaim)
    (raw inputs.referenceResult) limits).toOption
  let chosen := review.review
  let _ ← (FrontierQubitSource.bind review primary reference chosen.primary chosen.reference).toOption
  guard (primary.packet.ideal = finding ∧ reference.packet.ideal = finding ∧ primary.packet.counts = counts ∧
    primary.packet.rates = rates)

private def qubit_repeated_z : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/qubit-repeated-z/review.json"),
    (include_str "../../fixtures/frontier_claims/qubit-repeated-z/primary-request.json"),
    (include_str "../../fixtures/frontier_claims/qubit-repeated-z/primary.scl"),
    (include_str "../../fixtures/frontier_claims/qubit-repeated-z/primary-report.json"),
    (include_str "../../fixtures/frontier_claims/qubit-repeated-z/reference-request.json"),
    (include_str "../../fixtures/frontier_claims/qubit-repeated-z/reference.scl"),
    (include_str "../../fixtures/frontier_claims/qubit-repeated-z/reference-report.json")⟩
#guard (replayBoth qubit_repeated_z ⟨(1 / 1), (1 / 1), (1 / 1)⟩ ⟨3, 0, 1, 3⟩ ⟨none, (some ⟨(3 / 4), (1 / 1)⟩)⟩).isSome

private def qubit_z_x_z : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/qubit-z-x-z/review.json"),
    (include_str "../../fixtures/frontier_claims/qubit-z-x-z/primary-request.json"),
    (include_str "../../fixtures/frontier_claims/qubit-z-x-z/primary.scl"),
    (include_str "../../fixtures/frontier_claims/qubit-z-x-z/primary-report.json"),
    (include_str "../../fixtures/frontier_claims/qubit-z-x-z/reference-request.json"),
    (include_str "../../fixtures/frontier_claims/qubit-z-x-z/reference.scl"),
    (include_str "../../fixtures/frontier_claims/qubit-z-x-z/reference-report.json")⟩
#guard (replayBoth qubit_z_x_z ⟨(1 / 1), (1 / 2), (1 / 2)⟩ ⟨4, 0, 0, 2⟩ ⟨none, (some ⟨(1 / 2), (1 / 2)⟩)⟩).isSome

private def qubit_rotation : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/qubit-rotation/review.json"),
    (include_str "../../fixtures/frontier_claims/qubit-rotation/primary-request.json"),
    (include_str "../../fixtures/frontier_claims/qubit-rotation/primary.scl"),
    (include_str "../../fixtures/frontier_claims/qubit-rotation/primary-report.json"),
    (include_str "../../fixtures/frontier_claims/qubit-rotation/reference-request.json"),
    (include_str "../../fixtures/frontier_claims/qubit-rotation/reference.scl"),
    (include_str "../../fixtures/frontier_claims/qubit-rotation/reference-report.json")⟩
#guard (replayBoth qubit_rotation ⟨(1 / 1), (1 / 1), (1 / 1)⟩ ⟨2, 0, 0, 2⟩ ⟨none, (some ⟨(1 / 1), (1 / 1)⟩)⟩).isSome

private def qubit_conditional : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/qubit-conditional/review.json"),
    (include_str "../../fixtures/frontier_claims/qubit-conditional/primary-request.json"),
    (include_str "../../fixtures/frontier_claims/qubit-conditional/primary.scl"),
    (include_str "../../fixtures/frontier_claims/qubit-conditional/primary-report.json"),
    (include_str "../../fixtures/frontier_claims/qubit-conditional/reference-request.json"),
    (include_str "../../fixtures/frontier_claims/qubit-conditional/reference.scl"),
    (include_str "../../fixtures/frontier_claims/qubit-conditional/reference-report.json")⟩
#guard (replayBoth qubit_conditional ⟨(1 / 2), (1 / 2), (1 / 2)⟩ ⟨2, 1, 1, 1⟩ ⟨(some ⟨(1 / 2), (3 / 4)⟩), (some ⟨(1 / 3), (2 / 3)⟩)⟩).isSome

private def qubit_joint : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/qubit-joint/review.json"),
    (include_str "../../fixtures/frontier_claims/qubit-joint/primary-request.json"),
    (include_str "../../fixtures/frontier_claims/qubit-joint/primary.scl"),
    (include_str "../../fixtures/frontier_claims/qubit-joint/primary-report.json"),
    (include_str "../../fixtures/frontier_claims/qubit-joint/reference-request.json"),
    (include_str "../../fixtures/frontier_claims/qubit-joint/reference.scl"),
    (include_str "../../fixtures/frontier_claims/qubit-joint/reference-report.json")⟩
#guard (replayBoth qubit_joint ⟨(1 / 2), (1 / 2), (1 / 4)⟩ ⟨2, 1, 1, 1⟩ ⟨(some ⟨(1 / 2), (3 / 4)⟩), (some ⟨(1 / 4), (1 / 2)⟩)⟩).isSome

private def qubit_no_selected_shots : Inputs :=
  ⟨(include_str "../../fixtures/frontier_claims/qubit-no-selected-shots/review.json"),
    (include_str "../../fixtures/frontier_claims/qubit-no-selected-shots/primary-request.json"),
    (include_str "../../fixtures/frontier_claims/qubit-no-selected-shots/primary.scl"),
    (include_str "../../fixtures/frontier_claims/qubit-no-selected-shots/primary-report.json"),
    (include_str "../../fixtures/frontier_claims/qubit-no-selected-shots/reference-request.json"),
    (include_str "../../fixtures/frontier_claims/qubit-no-selected-shots/reference.scl"),
    (include_str "../../fixtures/frontier_claims/qubit-no-selected-shots/reference-report.json")⟩
#guard (replayBoth qubit_no_selected_shots ⟨(1 / 2), (1 / 2), (1 / 2)⟩ ⟨0, 2, 1, 0⟩ ⟨(some ⟨(0 / 1), (1 / 3)⟩), none⟩).isSome

theorem noncommuting_measurement_changes_the_target :
    plusProbability (unconditionalState zAxis zAxis) zAxis ≠
      plusProbability (unconditionalState (unconditionalState zAxis zAxis) xAxis) zAxis := by
  rw [repeated_z, z_x_z]
  norm_num

#print axioms noncommuting_measurement_changes_the_target

end GeoLean.FrontierQubitFixture
