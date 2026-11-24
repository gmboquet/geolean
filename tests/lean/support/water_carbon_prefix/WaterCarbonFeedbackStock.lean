import GeoLean.Coupling.WaterCarbonFeedbackStock

namespace GeoLean.WaterCarbonFeedbackStockFixture

open GeoLean.Coupling
open GeoLean.Coupling.WaterCarbonFeedbackOriginals (Approved Original)
open GeoLean.Coupling.WaterCarbonFeedbackStock
open GeoLean.Wire

set_option maxRecDepth 50000
set_option maxHeartbeats 25000000

private def baselineRequest : Original :=
  ⟨"sha256:fb68288a4c48adef2b6a2babfc09aca1a40ad9e06ad47a4de8c12bac5d0bd8f6", (include_str "../../../fixtures/water_carbon_feedback_model/baseline-request.json").toUTF8.data.toList⟩

private def changedRequest : Original :=
  ⟨"sha256:5626cdeeb5ec40426fe2d3e741993543a9210f1b422fadb4479b618bfe90f6c2", (include_str "../../../fixtures/water_carbon_feedback_model/changed-request.json").toUTF8.data.toList⟩

private def baselineTrajectory : Original :=
  ⟨"sha256:4ba16c97c0dd5dcd27bf5be01b92183960f67ff37eb5d5aca942481a862522e3", (include_str "../../../fixtures/water_carbon_feedback_model/baseline-trajectory.json").toUTF8.data.toList⟩

private def changedTrajectory : Original :=
  ⟨"sha256:a85407f33320b9a2a9cc2ee1a4dd838ab67fbf8612e78af2c5a2002cae3f87d8", (include_str "../../../fixtures/water_carbon_feedback_model/changed-trajectory.json").toUTF8.data.toList⟩

private def carbonRequest : Original :=
  ⟨"sha256:c5bfacb5e913ecbc5fbd79a0dc2f6eb468c7ec1d9762a158bb87051c843880fc", (include_str "../../../fixtures/water_carbon_feedback_stock/carbon-request.json").toUTF8.data.toList⟩

private def carbonTrajectory : Original :=
  ⟨"sha256:593656307bafa73e266bb0fb5358ae903b5252e02bc823f827b992073e1658d4", (include_str "../../../fixtures/water_carbon_feedback_stock/carbon-trajectory.json").toUTF8.data.toList⟩

private def configuration : Original :=
  ⟨"sha256:b4b5fc6bb0359e41dcfc77fea042969d440dd63f0b6d03bd3750ab637712a567", (include_str "../../../fixtures/water_carbon_feedback_stock/configuration.json").toUTF8.data.toList⟩

private def wrongOpeningConfiguration : Original :=
  ⟨"sha256:2e74f543b131bf8ea8e7a5e70f2f78245f7565d3462f4c3c0548160b1d3dc0e0", (include_str "../../../fixtures/water_carbon_feedback_stock/wrong-opening-configuration.json").toUTF8.data.toList⟩

private def protocol : Original :=
  ⟨"sha256:9a57f7694ef76e5e49fb1850b43f57e528fa4f4701550c0497b18c3e283c8ab1", (include_str "../../../fixtures/water_carbon_feedback_stock/protocol.json").toUTF8.data.toList⟩

private def wrongOpeningProtocol : Original :=
  ⟨"sha256:0d45ecb26d00347bbb5650c884276cd179f45272fa41715f006410ddaf458446", (include_str "../../../fixtures/water_carbon_feedback_stock/wrong-opening-protocol.json").toUTF8.data.toList⟩

private def waterSelection : Original :=
  ⟨"sha256:82e57fda3298d7ea0809b5ae553aece3f268737a7f481486a5d03fff0136f1f9", (include_str "../../../fixtures/water_carbon_feedback_stock/water-selection.json").toUTF8.data.toList⟩

private def waterMeasurement : Original :=
  ⟨"sha256:1aa7c78ca52de8ec8a64fc1d9151fac1e3f7555237506eee00ab1d035897e163", (include_str "../../../fixtures/water_carbon_feedback_stock/water-measurement.json").toUTF8.data.toList⟩

private def wrongOpeningSelection : Original :=
  ⟨"sha256:d9bcb675cd2710afd171db101af7dbb8a026de8a7ddfaeb9cb7fbd3dd60427cd", (include_str "../../../fixtures/water_carbon_feedback_stock/wrong-opening-selection.json").toUTF8.data.toList⟩

private def wrongOpeningMeasurement : Original :=
  ⟨"sha256:8c4d6cda291da547b9637799bdf85a0281649ed3e579dafabd529058394de205", (include_str "../../../fixtures/water_carbon_feedback_stock/wrong-opening-measurement.json").toUTF8.data.toList⟩

private def carbonSelection : Original :=
  ⟨"sha256:170f7dbcb1796e2404f4d59880544cd9f4f19f838a7e7e9435c81901e5305876", (include_str "../../../fixtures/water_carbon_feedback_stock/carbon-selection.json").toUTF8.data.toList⟩

private def carbonMeasurement : Original :=
  ⟨"sha256:d583f97edeedbcfea489320fda5aa6d790bbb2843d59821f198c253c06cfd77f", (include_str "../../../fixtures/water_carbon_feedback_stock/carbon-measurement.json").toUTF8.data.toList⟩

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
    model := "sha256:ca28786435ffe99d58e3b43ff3d6d2559ae57c1aea6ea46d622072e90c3bbafe"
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

private def waterResult := trial? waterSelection waterMeasurement protocol configuration changedRequest changedTrajectory
private def carbonResult := trial? carbonSelection carbonMeasurement protocol configuration carbonRequest carbonTrajectory

private theorem waterAdmitted : waterResult.isSome = true := by decide +kernel
private theorem carbonAdmitted : carbonResult.isSome = true := by decide +kernel

private def waterTrial := waterResult.get waterAdmitted
private def carbonTrial := carbonResult.get carbonAdmitted

theorem exact_two_controls_share_original_baseline :
    (checkBoth waterTrial carbonTrial).isSome = true ∧
    waterTrial.baseline.water = 10 ∧ carbonTrial.baseline.water = 10 ∧
    waterTrial.baseline.carbon = 7 ∧ carbonTrial.baseline.carbon = 7 ∧
    waterTrial.model.operands.candidateResponse = 4 ∧ carbonTrial.model.operands.candidateResponse = 2 := by
  decide +kernel

theorem same_control_twice_refused : (checkBoth waterTrial waterTrial).isNone = true := by
  decide +kernel

private def wrongStockOutcome : Option Failure := do
  let approved := makeApproved wrongOpeningSelection wrongOpeningMeasurement wrongOpeningProtocol
  let field ← (WaterCarbonFeedbackOriginals.check approved wrongOpeningSelection wrongOpeningMeasurement limits).toOption
  let selected := makeSelected wrongOpeningConfiguration changedRequest changedTrajectory
  let sources : WaterCarbonFeedbackModel.Originals :=
    ⟨wrongOpeningProtocol, baselineRequest, changedRequest, baselineTrajectory, changedTrajectory⟩
  let model ← (WaterCarbonFeedbackModel.check field selected sources).toOption
  match WaterCarbonFeedbackStock.check model wrongOpeningConfiguration with
  | .error failure => some failure
  | .ok _ => none

theorem re_pinned_wrong_opening_refused : wrongStockOutcome = some .openingMismatch := by
  decide +kernel

#print axioms GeoLean.Coupling.WaterCarbonFeedbackStock.Checked.original
#print axioms GeoLean.Coupling.WaterCarbonFeedbackStock.checkBoth_accepts
#print axioms GeoLean.Coupling.WaterCarbonFeedbackStock.CommonBaseline.same_stock
#print axioms exact_two_controls_share_original_baseline
#print axioms same_control_twice_refused
#print axioms re_pinned_wrong_opening_refused

end GeoLean.WaterCarbonFeedbackStockFixture
