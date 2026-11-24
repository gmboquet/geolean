import GeoLean.Coupling.WaterCarbonFeedbackModel

namespace GeoLean.WaterCarbonFeedbackModelFixture

open GeoLean.Coupling.WaterCarbonFeedbackModel
open GeoLean.Coupling.WaterCarbonFeedbackOriginals (Approved Original)
open GeoLean.Wire

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

private def baselineRequest : Original :=
  ⟨"sha256:fb68288a4c48adef2b6a2babfc09aca1a40ad9e06ad47a4de8c12bac5d0bd8f6", (include_str "../../../fixtures/water_carbon_feedback_model/baseline-request.json").toUTF8.data.toList⟩

private def changedRequest : Original :=
  ⟨"sha256:5626cdeeb5ec40426fe2d3e741993543a9210f1b422fadb4479b618bfe90f6c2", (include_str "../../../fixtures/water_carbon_feedback_model/changed-request.json").toUTF8.data.toList⟩

private def protocol : Original :=
  ⟨"sha256:54ca83f39aededc53ae25f7a45884ad5de6d052200108d068afb8fa84301bb84", (include_str "../../../fixtures/water_carbon_feedback_model/protocol.json").toUTF8.data.toList⟩

private def selection : Original :=
  ⟨"sha256:63ecd3771c20293d2981946103546132fc528a9b25e9f3f71374a9b19ac70955", (include_str "../../../fixtures/water_carbon_feedback_model/selection.json").toUTF8.data.toList⟩

private def measurement : Original :=
  ⟨"sha256:caaa22c9fb111306a4aa06fd93f8fdbe6238e592345216706350f1f91ea0930e", (include_str "../../../fixtures/water_carbon_feedback_model/measurement.json").toUTF8.data.toList⟩

private def baselineTrajectory : Original :=
  ⟨"sha256:4ba16c97c0dd5dcd27bf5be01b92183960f67ff37eb5d5aca942481a862522e3", (include_str "../../../fixtures/water_carbon_feedback_model/baseline-trajectory.json").toUTF8.data.toList⟩

private def changedTrajectory : Original :=
  ⟨"sha256:a85407f33320b9a2a9cc2ee1a4dd838ab67fbf8612e78af2c5a2002cae3f87d8", (include_str "../../../fixtures/water_carbon_feedback_model/changed-trajectory.json").toUTF8.data.toList⟩

private def reusedRequest : Original :=
  ⟨"sha256:a6481a377256baf40b59a6e169c6222dd34d3c52f05d6374efc845cdf95dcefe", (include_str "../../../fixtures/water_carbon_feedback_model/reused-request.json").toUTF8.data.toList⟩

private def changedPeerOpening : Original :=
  ⟨"sha256:a909b216fe31c32f3496c3a26fc7265c91bb900510e69855ba9da2c81b324c19", (include_str "../../../fixtures/water_carbon_feedback_model/changed-peer-opening.json").toUTF8.data.toList⟩

private def approved : Approved :=
  { selection := selection.measuredDigest
    measurement := measurement.measuredDigest
    protocol := protocol.measuredDigest
    series := "sha256:907e96811d2d9a0619c728342e6910f2528a8426a1c34e091b8206c5d53a8616"
    procedure := "sha256:77be48c83e5da4af3e0119199eac8cbe2e5708daf499df909853fbc06bc3aa62"
    worksheet := "sha256:28c16c16931437efe9d7d7ee64707661abf1ef10a4fc72793f7c2c694929a14f"
    observer := "synthetic-reviewer"
    basis := [("sensor", "sha256:5d6efe23a6e0189e8f3649a0c3298d97d26edeb64e08e166c44a76668a453433"),
              ("drift", "sha256:726cc986b69f92d408c44e4583392236253bf29bf3a0e74a522fb93105f0ddf7")] }

private def selectedModel : Selection :=
  { transfer := "sha256:9a1e09fa4e3735f686f3c453a5b96608b2b5516c101417c3965bd9e1f98136ee"
    receiver := "sha256:ba49d520c687a06c4dba59b341315d7666d22af176a9a855c41a5214dfb11442"
    configuration := "sha256:7db957bed01df37667e89381e96e38c694f18af45d7b5e589a596bb009692d7b"
    model := "sha256:ca28786435ffe99d58e3b43ff3d6d2559ae57c1aea6ea46d622072e90c3bbafe"
    baselineRequest := baselineRequest.measuredDigest
    changedRequest := changedRequest.measuredDigest
    baselineTrajectory := baselineTrajectory.measuredDigest
    changedTrajectory := changedTrajectory.measuredDigest }

private def documents : Originals :=
  ⟨protocol, baselineRequest, changedRequest, baselineTrajectory, changedTrajectory⟩

private def limits : Limits := { bytes := 8192, depth := 12, nodes := 1024, stringChars := 256 }

private def fieldResult :=
  GeoLean.Coupling.WaterCarbonFeedbackOriginals.check approved selection measurement limits

private theorem fieldAccepted : fieldResult.toOption.isSome = true := by decide +kernel

private def field := fieldResult.toOption.get fieldAccepted

private def evaluated := check field selectedModel documents

theorem model_operands_admitted : evaluated.toOption.isSome = true := by decide +kernel

private def checked := evaluated.toOption.get model_operands_admitted

theorem original_model_operands_and_open_decision :
    checked.operands.controlOpening = 10 ∧ checked.operands.peerOpening = 7 ∧
    checked.operands.baselinePeerEndpoint = 13 ∧ checked.operands.changedPeerEndpoint = 17 ∧
    checked.operands.candidateResponse = 4 ∧ checked.decisionWithoutEnclosure = .unresolved := by
  decide +kernel

private def modelPairRejected : Except Failure α → Bool
  | .error .modelPairRejected => true
  | _ => false

theorem changed_trajectory_for_baseline_request_refused :
    modelPairRejected (check field {selectedModel with changedTrajectory := reusedRequest.measuredDigest}
      {documents with changedTrajectory := reusedRequest}) = true := by
  decide +kernel

theorem changed_trajectory_with_peer_opening_drift_refused :
    modelPairRejected (check field {selectedModel with changedTrajectory := changedPeerOpening.measuredDigest}
      {documents with changedTrajectory := changedPeerOpening}) = true := by
  decide +kernel

#print axioms GeoLean.Coupling.WaterCarbonFeedbackModel.Checked.withoutEnclosure_ne_within
#print axioms model_operands_admitted
#print axioms original_model_operands_and_open_decision
#print axioms changed_trajectory_for_baseline_request_refused
#print axioms changed_trajectory_with_peer_opening_drift_refused

end GeoLean.WaterCarbonFeedbackModelFixture
