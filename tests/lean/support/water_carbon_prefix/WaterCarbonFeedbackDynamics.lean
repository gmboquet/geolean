import GeoLean.Coupling.WaterCarbonFeedbackDynamics

namespace GeoLean.WaterCarbonFeedbackDynamicsFixture

open GeoLean.Coupling
open GeoLean.Coupling.WaterCarbonFeedbackOriginals (Approved Original)
open GeoLean.Coupling.WaterCarbonFeedbackStock (Trial checkBoth)
open GeoLean.Coupling.WaterCarbonFeedbackDynamics
open GeoLean.Wire

set_option maxRecDepth 50000
set_option maxHeartbeats 25000000

private def datum := "sha256:864bac43c99bda9738b74d97d008228c1e73e677a9eb0930196c2f9407355758"

private def baselineRequest : Original :=
  ⟨"sha256:a25e1c7a23a233e5f4d52e92bfe2cb4a148fa3d227d61aa8c22032df619dd5de",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/baseline-request.json").toUTF8.data.toList⟩

private def baselineTrajectory : Original :=
  ⟨"sha256:e967e30f93bc1b7853a60d03f0df7537171fa73daba8d37c98d49388ffb49c98",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/baseline-trajectory.json").toUTF8.data.toList⟩

private def carbonMeasurement : Original :=
  ⟨"sha256:506611f8d27c17fffd9efea2b669615c3332c760d6f57d26396e3645cdf8ec7e",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/carbon-measurement.json").toUTF8.data.toList⟩

private def carbonRequest : Original :=
  ⟨"sha256:3aeec6a8c15c497c4a19ad975c19d7025839ffa1e32c1764cd2262cce6275054",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/carbon-request.json").toUTF8.data.toList⟩

private def carbonSelection : Original :=
  ⟨"sha256:fe9c3a64dda90526cd725326a8bfdefd832b00efd7ee8187e8fc1fc67a29ca6b",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/carbon-selection.json").toUTF8.data.toList⟩

private def carbonTrajectory : Original :=
  ⟨"sha256:f506f45567144c7e8dedc1521ca065f4f4988957e823794aedf5faae0d1d294e",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/carbon-trajectory.json").toUTF8.data.toList⟩

private def configuration : Original :=
  ⟨"sha256:aef03cd22966867570c2048f9bc8e57bafc9d77d0403286102d71effb6631dd8",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/configuration.json").toUTF8.data.toList⟩

private def modelOriginal : Original :=
  ⟨"sha256:4114675c41ea12bd03a88e5a995f9d99b26a32edba4bf80475afd7646fe5ba21",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/model.json").toUTF8.data.toList⟩

private def oneWayModel : Original :=
  ⟨"sha256:4e97487de66861bed4bba8136818779c425ebcfe3f4c61759b36846c20825b90",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/one-way-model.json").toUTF8.data.toList⟩

private def protocol : Original :=
  ⟨"sha256:f53d4b5014d7ddb45a6f248fc8627f5bd8119ceaa16363f9ae16ef1b3b9edb3d",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/protocol.json").toUTF8.data.toList⟩

private def waterMeasurement : Original :=
  ⟨"sha256:3506af1bb906d9f83869ae4ec8d110e12a6c9018abad7f8b91e5d0cb4f96e6d1",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/water-measurement.json").toUTF8.data.toList⟩

private def waterRequest : Original :=
  ⟨"sha256:da2d32257951d0401ebd7e88e0ac308d70dfa6fc96ee4a0d81c51e6f2d08d612",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/water-request.json").toUTF8.data.toList⟩

private def waterSelection : Original :=
  ⟨"sha256:6927020a324120f6c93e0662c85480226b89dcf577342b591770fdf4ec1ca30e",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/water-selection.json").toUTF8.data.toList⟩

private def waterTrajectory : Original :=
  ⟨"sha256:fac937b58ed768727bfc007a6644500496150840bee3479a0ddfa130e4b97102",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/water-trajectory.json").toUTF8.data.toList⟩

private def wrongDatumModel : Original :=
  ⟨"sha256:1c6c3d7f13c47c02b776ed03389c60174ce3180ace4cc1b84c03f07b3d59eba0",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/wrong-datum-model.json").toUTF8.data.toList⟩

private def wrongUnitModel : Original :=
  ⟨"sha256:a10fecccb9e8753828124e6f846711a25e90eb11bffb7285921993c7f9e95a7c",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/wrong-unit-model.json").toUTF8.data.toList⟩

private def limits : Limits := {bytes := 8192, depth := 12, nodes := 1024, stringChars := 256}

private def makeApproved (selection measurement protocol : Original) : Approved :=
  { selection := selection.measuredDigest
    measurement := measurement.measuredDigest
    protocol := protocol.measuredDigest
    series := "sha256:907e96811d2d9a0619c728342e6910f2528a8426a1c34e091b8206c5d53a8616"
    procedure := "sha256:77be48c83e5da4af3e0119199eac8cbe2e5708daf499df909853fbc06bc3aa62"
    worksheet := "sha256:28c16c16931437efe9d7d7ee64707661abf1ef10a4fc72793f7c2c694929a14f"
    observer := "synthetic-reviewer"
    basis := [("sensor", "sha256:5d6efe23a6e0189e8f3649a0c3298d97d26edeb64e08e166c44a76668a453433"),
              ("drift", "sha256:726cc986b69f92d408c44e4583392236253bf29bf3a0e74a522fb93105f0ddf7")] }

private def makeSelected (config request trajectory : Original) : WaterCarbonFeedbackModel.Selection :=
  { transfer := "sha256:9a1e09fa4e3735f686f3c453a5b96608b2b5516c101417c3965bd9e1f98136ee"
    receiver := "sha256:ba49d520c687a06c4dba59b341315d7666d22af176a9a855c41a5214dfb11442"
    configuration := config.measuredDigest
    model := modelOriginal.measuredDigest
    baselineRequest := baselineRequest.measuredDigest
    changedRequest := request.measuredDigest
    baselineTrajectory := baselineTrajectory.measuredDigest
    changedTrajectory := trajectory.measuredDigest }

private def trial? (selection measurement design config request trajectory : Original) : Option Trial := do
  let approved := makeApproved selection measurement design
  let field ← (WaterCarbonFeedbackOriginals.check approved selection measurement limits).toOption
  let selected := makeSelected config request trajectory
  let sources : WaterCarbonFeedbackModel.Originals :=
    ⟨design, baselineRequest, request, baselineTrajectory, trajectory⟩
  let model ← (WaterCarbonFeedbackModel.check field selected sources).toOption
  let stock ← (WaterCarbonFeedbackStock.check model config).toOption
  return ⟨approved, selection, measurement, limits, field, selected, sources, model, config, stock⟩
private def waterResult := trial? waterSelection waterMeasurement protocol configuration waterRequest waterTrajectory
private def carbonResult := trial? carbonSelection carbonMeasurement protocol configuration carbonRequest carbonTrajectory

private theorem waterAdmitted : waterResult.isSome = true := by decide +kernel
private theorem carbonAdmitted : carbonResult.isSome = true := by decide +kernel

private def waterTrial := waterResult.get waterAdmitted
private def carbonTrial := carbonResult.get carbonAdmitted

private def exactModel : Option (ℚ × ℚ × (ℚ × ℚ) × (ℚ × ℚ)) := do
  let water ← (checkTrial waterTrial modelOriginal).toOption
  let carbon ← (checkTrial carbonTrial modelOriginal).toOption
  let _ ← checkBoth waterTrial carbonTrial
  guard (water.checked.model = carbon.checked.model)
  let model := water.checked.model
  return (model.water.scale, model.carbon.scale, model.rhs (10, 7), model.rhs (12, 7))

theorem selected_original_model_recovers_exact_rhs :
    exactModel = some (2, 3, (1 / 1200, 1 / 1200), (1 / 720, 1 / 720)) := by
  decide +kernel

private def rejected {α : Type} (result : Except Failure α) : Option Failure :=
  match result with
  | .error failure => some failure
  | .ok _ => none

theorem foreign_model_refused_in_selected_trial :
    rejected (checkTrial waterTrial wrongUnitModel) = some .modelIdentity := by
  decide +kernel

theorem repinned_wrong_unit_refused :
    rejected (check wrongUnitModel.measuredDigest datum wrongUnitModel limits) = some .modelRejected := by
  decide +kernel

theorem repinned_one_way_model_refused :
    rejected (check oneWayModel.measuredDigest datum oneWayModel limits) = some .modelRejected := by
  decide +kernel

theorem repinned_foreign_time_datum_refused :
    rejected (check wrongDatumModel.measuredDigest datum wrongDatumModel limits) = some .modelRejected := by
  decide +kernel

#print axioms GeoLean.Coupling.WaterCarbonFeedbackDynamics.Checked.original
#print axioms GeoLean.Coupling.WaterCarbonFeedbackDynamics.Model.rhs_cast
#print axioms selected_original_model_recovers_exact_rhs
#print axioms foreign_model_refused_in_selected_trial
#print axioms repinned_wrong_unit_refused
#print axioms repinned_one_way_model_refused
#print axioms repinned_foreign_time_datum_refused

end GeoLean.WaterCarbonFeedbackDynamicsFixture
