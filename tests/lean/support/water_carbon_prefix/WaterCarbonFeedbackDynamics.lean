import GeoLean.Coupling.WaterCarbonFeedbackReplay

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

private def receiverPin := "sha256:ba49d520c687a06c4dba59b341315d7666d22af176a9a855c41a5214dfb11442"

private def makeSelected (config request trajectory : Original) (receiver : String) :
    WaterCarbonFeedbackModel.Selection :=
  { transfer := "sha256:9a1e09fa4e3735f686f3c453a5b96608b2b5516c101417c3965bd9e1f98136ee"
    receiver
    configuration := config.measuredDigest
    model := modelOriginal.measuredDigest
    baselineRequest := baselineRequest.measuredDigest
    changedRequest := request.measuredDigest
    baselineTrajectory := baselineTrajectory.measuredDigest
    changedTrajectory := trajectory.measuredDigest }

private def trial? (selection measurement design config request trajectory : Original)
    (receiver : String := receiverPin) : Option Trial := do
  let approved := makeApproved selection measurement design
  let field ← (WaterCarbonFeedbackOriginals.check approved selection measurement limits).toOption
  let selected := makeSelected config request trajectory receiver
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

private def trajectoryChangedGrid : Original :=
  ⟨"sha256:48bc1963cb1db28b9dd48dbe6ea143b0e6bba49002b0dcac14a15e2c6b1d6a94",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/water-trajectory-changed-grid.json").toUTF8.data.toList⟩

open GeoLean.Coupling.WaterCarbonFeedbackRuns (Segment)

private def paths : Option (List Segment × List Segment × List Segment) := do
  let checked ← (WaterCarbonFeedbackRuns.check waterTrial carbonTrial modelOriginal).toOption
  return (checked.paths .baseline, checked.paths .changedWater, checked.paths .changedCarbon)

#guard paths = some
      ([⟨(0, 1800), (10, 7), (23 / 2, 17 / 2)⟩, ⟨(1800, 3600), (23 / 2, 17 / 2), (13, 10)⟩],
       [⟨(0, 1800), (12, 7), (29 / 2, 19 / 2)⟩, ⟨(1800, 3600), (29 / 2, 19 / 2), (17, 12)⟩],
       [⟨(0, 1800), (10, 8), (11, 9)⟩, ⟨(1800, 3600), (11, 9), (12, 10)⟩])

private def substitutedTrace (freshPin : Bool) : Option WaterCarbonFeedbackModel.Failure :=
  let selected := if freshPin then {waterTrial.selected with changedTrajectory := trajectoryChangedGrid.measuredDigest}
    else waterTrial.selected
  let sources := {waterTrial.sources with changedTrajectory := trajectoryChangedGrid}
  match WaterCarbonFeedbackModel.check waterTrial.field selected sources with
  | .error failure => some failure
  | .ok _ => none

#guard substitutedTrace false = some .originalMismatch
#guard substitutedTrace true = some .modelPairRejected

private def duplicateRole : Option WaterCarbonFeedbackRuns.Failure :=
  match WaterCarbonFeedbackRuns.check waterTrial waterTrial modelOriginal with
  | .error failure => some failure
  | .ok _ => none

#guard duplicateRole = some .baselineMismatch

private def excessiveGrid : WaterCarbonFeedbackModel.Run :=
  { horizon := (0, 260)
    opening := (0, 0)
    terminal := (0, 0)
    waterSamples := (List.range 131).map fun index => ((2 * (index : ℚ)), 0)
    carbonSamples := (0, 0) :: ((List.range 130).map fun index => (2 * (index : ℚ) + 1, (0 : ℚ))) ++ [(260, 0)] }

#guard WaterCarbonFeedbackRuns.segments? excessiveGrid = none

#eval "Water–Carbon exact original path and four rejection controls passed"

open GeoLean.Coupling.WaterCarbonFeedbackDefect (report residual radius)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (Role Point)

private def runRadii (water carbon : Trial) (roles : List Role) : Option (List (List Point)) := do
  let registered ← (WaterCarbonFeedbackRuns.check water carbon modelOriginal).toOption
  roles.mapM fun role => (report registered role).map (List.map Prod.snd)

#guard runRadii waterTrial carbonTrial [.baseline, .changedWater, .changedCarbon] =
  some [[(0, 0), (0, 0)], [(0, 0), (0, 0)], [(0, 0), (0, 0)]]

private def alteredTrace : Original :=
  ⟨"sha256:df26346bd281361f938655913315e18eb7fc9e7911a5c3685a83d570f6120367",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/water-trajectory-changed-value.json").toUTF8.data.toList⟩

private def alteredRadii : Option (List (List Point)) := do
  let altered ← trial? waterSelection waterMeasurement protocol configuration waterRequest alteredTrace
  runRadii altered carbonTrial [.changedWater]

#guard alteredRadii = some [[(1 / 3600, 1 / 7200), (1 / 2400, 1 / 7200)]]

private def unitSegment : Segment := ⟨(0, 1), (0, 0), (1, 1)⟩

private def curved := residual unitSegment 1 [⟨0, 0, 1⟩, ⟨1, 0, -1⟩, ⟨1, 1, 1⟩]

-- The residual t(1-t) vanishes at both ends and reaches 1/4 inside.
#guard curved = [0, 1, -1]
#guard radius curved = 1 / 2

#eval "Water–Carbon whole-segment defects verified for three original runs, the re-pinned trace, and the interior quadratic"

open GeoLean.Coupling.WaterCarbonFeedbackStability (Jacobian jacobian rowUpper upper forRuns)

private def stableRows (model : Model) : Jacobian × ℚ × ℚ × ℚ :=
  (jacobian model, rowUpper model .water, rowUpper model .carbon, upper model)

private def originalRows : Option (Jacobian × ℚ × ℚ × ℚ) := do
  let registered ← (WaterCarbonFeedbackRuns.check waterTrial carbonTrial modelOriginal).toOption
  let _ ← forRuns registered
  return stableRows registered.model

#guard originalRows = some
  (⟨(1 / 3600, 1 / 3600), (-1 / 3600, -1 / 3600), (1 / 3600, 1 / 3600), (-1 / 3600, -1 / 3600)⟩,
    1 / 1440, -1 / 10800, 1 / 1440)

private def dissipative : Original :=
  ⟨"sha256:df7153e98fd1fce3dd92345f00d6d4b517d1cad7f930a02a3fe21a8f5ee1fd74",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/dissipative-model.json").toUTF8.data.toList⟩

private def dissipativeModel : Option Model :=
  (check dissipative.measuredDigest datum dissipative limits).toOption.map (·.model)

private def dissipativeRows : Option (Jacobian × ℚ × ℚ × ℚ) := do
  let model ← dissipativeModel
  let _ ← WaterCarbonFeedbackStability.check model
  return stableRows model

#guard dissipativeRows = some
  (⟨(-1 / 720, -1 / 900), (-1 / 1800, -1 / 3600), (1 / 3600, 1 / 3600), (-1 / 1200, -1 / 1200)⟩,
    -1 / 3600, -7 / 10800, -1 / 3600)

#guard dissipativeModel.any fun model =>
  (WaterCarbonFeedbackStability.check {model with water := {model.water with scale := 0}}).isNone
#guard dissipativeModel.any fun model =>
  (WaterCarbonFeedbackStability.check {model with carbon := {model.carbon with domain := (-1, 100)}}).isNone

#eval "Water–Carbon signed stability bounds verified for the selected model and the nonlinear dissipative model"

open GeoLean.Coupling.WaterCarbonFeedbackComparison (comparison)

theorem positive_rate_amplifies_incoming_error : 1 < comparison 1 0 1 1 := by
  simpa [comparison] using (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1))

theorem zero_rate_integrates_the_defect : comparison 0 2 3 1 = 5 := by
  norm_num [comparison]

theorem negative_rate_contracts_incoming_error : comparison (-1) 0 1 1 < 1 := by
  simpa [comparison] using (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))

theorem negative_rate_retains_the_defect_equilibrium (time : ℝ) : comparison (-1) 1 1 time = 1 := by
  norm_num [comparison]

theorem zero_error_is_preserved (rate time : ℝ) : comparison rate 0 0 time = 0 := by
  by_cases h : rate = 0 <;> simp [comparison, h]

open GeoLean.Coupling.WaterCarbonFeedbackEnvelope (Envelope outward step?)
open GeoLean.Coupling.WaterCarbonFeedbackDefect (weightedRadius)

#guard outward (1 / 3) = 13204693752377389598923991723 / 39614081257132168796771975168
#guard step? 1 1 1 0 = some ⟨215364474464724850219945858343 / 79228162514264337593543950336,
  215364474464724850219945858343 / 79228162514264337593543950336⟩
#guard step? 0 1 3 2 = some ⟨5, 5⟩
#guard step? (-1) 1 1 0 = some ⟨1 / 2, 1⟩
#guard step? (-1) (1 / 4) 1 2 = some ⟨5 / 4, 5 / 4⟩
#guard step? (-1) 2 1 2 = some ⟨2, 2⟩
#guard step? (-1) 3 1 1 = some ⟨1, 1⟩
#guard step? 1 18 1 0 = none
#guard step? 1 18 0 0 = some ⟨0, 0⟩
#guard step? 0 (-1) 0 0 = none
#guard step? 0 1 (-1) 0 = none
#guard step? 0 1 0 (-1) = none

private def originalPairOfSteps : Option (Envelope × Envelope) := do
  let altered ← trial? waterSelection waterMeasurement protocol configuration waterRequest alteredTrace
  let registered ← (WaterCarbonFeedbackRuns.check altered carbonTrial modelOriginal).toOption
  let [(first, firstDefect), (second, secondDefect)] ← report registered .changedWater | none
  let rate := upper registered.model
  let firstBound ← step? rate (first.interval.2 - first.interval.1) 0 (weightedRadius registered.model firstDefect)
  let secondBound ← step? rate (second.interval.2 - second.interval.1) firstBound.endpoint
    (weightedRadius registered.model secondDefect)
  return (firstBound, secondBound)

#guard originalPairOfSteps = some
  (⟨39461059310008090366834657175 / 79228162514264337593543950336,
    39461059310008090366834657175 / 79228162514264337593543950336⟩,
   ⟨196924219421682904838499865703 / 79228162514264337593543950336,
    196924219421682904838499865703 / 79228162514264337593543950336⟩)

#eval "Water–Carbon verified outward rounding, growth, zero, damping, growth refusal, and two original-path steps"

open GeoLean.Coupling.WaterCarbonFeedbackTransport (Stop Stage transport transportPath)

private def threePathStops : Option (List (Stop × Option ℚ)) := do
  let registered ← (WaterCarbonFeedbackRuns.check waterTrial carbonTrial modelOriginal).toOption
  return [Role.baseline, .changedWater, .changedCarbon].map fun role =>
    let result := transport registered role
    (result.stop, result.finalRadius)

#guard threePathStops = some [(.complete, some 0), (.complete, some 0), (.complete, some 0)]

private def transportTrace (trace : Original) : Option (Stop × List ℚ × List Bool × Option ℚ) := do
  let altered ← trial? waterSelection waterMeasurement protocol configuration waterRequest trace
  let registered ← (WaterCarbonFeedbackRuns.check altered carbonTrial modelOriginal).toOption
  let result := transport registered .changedWater
  return (result.stop, result.stages.map Stage.incoming, result.stages.map (Stage.interior registered.model), result.finalRadius)

#guard transportTrace alteredTrace = some (.complete,
  [0, 39461059310008090366834657175 / 79228162514264337593543950336], [true, true],
  some (196924219421682904838499865703 / 79228162514264337593543950336))

private def stoppedTrace : Original :=
  ⟨"sha256:86ca2999ef9e7a0c2b0d7765fc7d7b11b2a2d23ec071edc5a9e5801967c77a5d",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/water-trajectory-domain-stop.json").toUTF8.data.toList⟩

#guard transportTrace stoppedTrace = some (.domain (1800, 3600), [0, 0], [true, false], none)

open GeoLean.Coupling.WaterCarbonFeedbackResponse (review roleBands)
open GeoLean.Validation.RegisteredAllowanceCriteria (Decision)
open GeoLean.Validation.SharedSystematicConsistency (Band)

private def terminalBands : Option (List (Option (Band × Band))) := do
  let registered ← (WaterCarbonFeedbackRuns.check waterTrial carbonTrial modelOriginal).toOption
  return [Role.baseline, .changedWater, .changedCarbon].map (roleBands registered)

#guard terminalBands = some [some ((13, 13), (10, 10)), some ((17, 17), (12, 12)), some ((12, 12), (10, 10))]

private def oneBudgetFails : Option Bool := do
  let registered ← (WaterCarbonFeedbackRuns.check waterTrial carbonTrial modelOriginal).toOption
  return (registered.admittedEndpointBands .changedWater (1 / 5)).isNone

#guard oneBudgetFails = some true

private def responseReviews (water carbon : Option Trial) :
    Option (List (ℚ × Band × Option Band × Decision)) := do
  let registered ← (WaterCarbonFeedbackRuns.check (← water) (← carbon) modelOriginal).toOption
  return [WaterCarbonFeedbackStock.State.water, .carbon].map fun control =>
    let result := review registered control
    (result.candidate, result.required, result.enclosure, result.decision)

private def reviewTrace (trace : Original) :=
  responseReviews (trial? waterSelection waterMeasurement protocol configuration waterRequest trace) carbonResult

#guard reviewTrace waterTrajectory = some
  [(2, (1, 3), some (2, 2), .within), (-1, (-2, -1 / 2), some (-1, -1), .within)]

#guard reviewTrace alteredTrace = some
  [(2, (1, 3), none, .unresolved), (-1, (-2, -1 / 2), some (-1, -1), .within)]

#guard reviewTrace stoppedTrace = some
  [(2, (1, 3), none, .unresolved), (-1, (-2, -1 / 2), some (-1, -1), .within)]

private def smallDefectTrace : Original :=
  ⟨"sha256:388dd10fc9d71f209e97ee7325eef0fff927bfac6c0afa057469780410d49459",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/water-trajectory-small-defect.json").toUTF8.data.toList⟩

private def scaledResponse : Option (ℚ × Band × Band × Decision) := do
  let water ← trial? waterSelection waterMeasurement protocol configuration waterRequest smallDefectTrace
  let registered ← (WaterCarbonFeedbackRuns.check water carbonTrial modelOriginal).toOption
  let radius ← (transport registered .changedWater).finalRadius
  let (waterBand, _) ← roleBands registered .changedWater
  let result := review registered .water
  let interval ← result.enclosure
  return (radius, waterBand, interval, result.decision)

#guard scaledResponse.any fun (radius, waterBand, response, decision) =>
  decide (0 < radius ∧ 3 * radius ≤ 1 / 2 ∧
    waterBand = (17 - 2 * radius, 17 + 2 * radius) ∧
    response = (2 - 3 * radius, 2 + 3 * radius) ∧ decision = .within)

#eval scaledResponse

private def excludingProtocol : Original :=
  ⟨"sha256:660bb644fdd987325965821b10df9ee55b156c3a9ba26c2f73cb2bc96d8ffcf7",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/protocol-excludes-water-response.json").toUTF8.data.toList⟩

private def excludingWaterSelection : Original :=
  ⟨"sha256:ce84126ecc85d98c5fad2f0071534f4cd2198684c6ab341a92b3a080266e5a88",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/water-selection-excluding-protocol.json").toUTF8.data.toList⟩

private def excludingWaterMeasurement : Original :=
  ⟨"sha256:e3c7c97e9810c8b76c1c6cb176698ff265139a5d6b50516510a27c2a4ff4da8a",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/water-measurement-excluding-protocol.json").toUTF8.data.toList⟩

private def excludingCarbonSelection : Original :=
  ⟨"sha256:1738eada32049ce1192064fa39d218a50d3ae8041be7fe5e1c3af787c8d53de2",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/carbon-selection-excluding-protocol.json").toUTF8.data.toList⟩

private def excludingCarbonMeasurement : Original :=
  ⟨"sha256:9347c1573d00078f5f7e8a7e8872d725e050f34b41743565d783838bbe1f79f3",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/carbon-measurement-excluding-protocol.json").toUTF8.data.toList⟩

private def excludingWaterTrial :=
  trial? excludingWaterSelection excludingWaterMeasurement excludingProtocol configuration waterRequest waterTrajectory

private def excludingCarbonTrial :=
  trial? excludingCarbonSelection excludingCarbonMeasurement excludingProtocol configuration carbonRequest carbonTrajectory

#guard (trial? waterSelection waterMeasurement excludingProtocol configuration waterRequest waterTrajectory).isNone

#guard responseReviews excludingWaterTrial excludingCarbonTrial = some
  [(2, (3, 4), some (2, 2), .rejected), (-1, (-2, -1 / 2), some (-1, -1), .within)]

#eval "Water–Carbon verified both directed model responses, nonzero physical radii, and unresolved and adverse controls"

private def calibratedWaterMeasurement : Original :=
  ⟨"sha256:d8d3d205283f5ba59cde442f8ed3ac3668f7cf630a1070d9b5d95c838e4f8f0a",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/water-measurement-response-within.json").toUTF8.data.toList⟩

private def calibratedCarbonMeasurement : Original :=
  ⟨"sha256:a231ee07c3d0c5e855adba4ddd8f892e74f0394a04351a8539b3e43362ed7aa7",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/carbon-measurement-response-within.json").toUTF8.data.toList⟩

private def adverseCarbonMeasurement : Original :=
  ⟨"sha256:fe3de539fccf9b3c04627e4a8c56786ec6b5f0afce2cc8ea83bd5421726c956e",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/carbon-measurement-response-rejected.json").toUTF8.data.toList⟩

private def calibratedWaterTrial (trace : Original) :=
  trial? waterSelection calibratedWaterMeasurement protocol configuration waterRequest trace

private def calibratedCarbonTrial :=
  trial? carbonSelection calibratedCarbonMeasurement protocol configuration carbonRequest carbonTrajectory

private def adverseCarbonTrial :=
  trial? carbonSelection adverseCarbonMeasurement protocol configuration carbonRequest carbonTrajectory

private def pairedFieldReviews (water carbon : Option Trial) :
    Option ((Band × Decision × Decision × Decision) × (Band × Decision × Decision × Decision) × Decision) := do
  let registered ← (WaterCarbonFeedbackRuns.check (← water) (← carbon) modelOriginal).toOption
  let project (review : WaterCarbonFeedbackField.Review) :=
    (review.observation, review.model.decision, review.measurementDecision, review.decision)
  return (project (WaterCarbonFeedbackField.review registered .water),
    project (WaterCarbonFeedbackField.review registered .carbon), WaterCarbonFeedbackField.pairDecision registered)

#guard pairedFieldReviews (calibratedWaterTrial waterTrajectory) calibratedCarbonTrial = some
  (((-1, 5), .within, .within, .within), ((-4, 2), .within, .within, .within), .within)

#guard pairedFieldReviews waterResult carbonResult = some
  (((1, 8), .within, .unresolved, .unresolved), ((1, 8), .within, .unresolved, .unresolved), .unresolved)

#guard pairedFieldReviews (calibratedWaterTrial alteredTrace) calibratedCarbonTrial = some
  (((-1, 5), .unresolved, .unresolved, .unresolved), ((-4, 2), .within, .within, .within), .unresolved)

#guard pairedFieldReviews (calibratedWaterTrial stoppedTrace) calibratedCarbonTrial = some
  (((-1, 5), .unresolved, .unresolved, .unresolved), ((-4, 2), .within, .within, .within), .unresolved)

#guard pairedFieldReviews (calibratedWaterTrial stoppedTrace) adverseCarbonTrial = some
  (((-1, 5), .unresolved, .unresolved, .unresolved), ((8, 14), .within, .rejected, .rejected), .rejected)

#guard pairedFieldReviews excludingWaterTrial excludingCarbonTrial = some
  (((1, 8), .rejected, .unresolved, .rejected), ((1, 8), .within, .unresolved, .unresolved), .rejected)

#guard (trial? waterSelection calibratedCarbonMeasurement protocol configuration waterRequest waterTrajectory).isNone

#eval "Water–Carbon verified original calibrated field pairs, scoped model and field decisions, and cross-control refusal"

private def ledgerCandidate : Original :=
  ⟨"sha256:c36b6fcebaeda9c615b058a8e88f1d69cb7c32e647d4bb39403383421d952bb6",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/ledger-candidate.json").toUTF8.data.toList⟩

private def ledgerReceiver : Original :=
  ⟨"sha256:da721ced7004cf58829144d5c936f25388b47c04e92aac31115e7222690cc032",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/ledger-receiver.json").toUTF8.data.toList⟩

private def ledgerConfiguration : Original :=
  ⟨"sha256:510622f6d1c73714f864f072c49669ba0d7db2759d76a0c81bae383a7feb11c2",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/ledger-configuration.json").toUTF8.data.toList⟩

private def ledgerProtocol : Original :=
  ⟨"sha256:a833ce6facc3aa463b146458e04eb30ec86791347905ecfddf6467e849dc6fd4",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/ledger-protocol.json").toUTF8.data.toList⟩

private def ledgerOutput : Original :=
  ⟨"sha256:1949d991ff4da1f1734414909cfc84b2a20a30aa9ddb0f5f2e36d1145655600f",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/ledger-output.json").toUTF8.data.toList⟩

private def forgedCheckpoint : Original :=
  ⟨"sha256:afbd27fcfae2be9f2ecd6dfcb42d3a69a1bf7cc8128393b0c410b442fc58cb4a",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/ledger-output-forged-checkpoint.json").toUTF8.data.toList⟩

private def ledgerWaterSelection : Original :=
  ⟨"sha256:6a2e716ebe58d80e4320956b1c80ba62766249eb7a8d15b8482fe9c9599c8752",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/ledger-water-selection.json").toUTF8.data.toList⟩

private def ledgerWaterMeasurement : Original :=
  ⟨"sha256:0728e49abcbc814f7b70f644f31b23eb4167190a4967a87bae7b84f33c655924",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/ledger-water-measurement.json").toUTF8.data.toList⟩

private def ledgerCarbonSelection : Original :=
  ⟨"sha256:72101c6b32cbd9ca5815f8747008b841dc0ffd99761d6ada6f19d72666e27844",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/ledger-carbon-selection.json").toUTF8.data.toList⟩

private def ledgerCarbonMeasurement : Original :=
  ⟨"sha256:39b32c4364ea5e9964996b56ec361866d28d969c8a961bec4e3042ec0c45067b",
    (include_str "../../../fixtures/water_carbon_feedback_dynamics/ledger-carbon-measurement.json").toUTF8.data.toList⟩

open GeoLean.Coupling.WaterCarbonFeedbackLedger (Targets)

private inductive LedgerReplay where
  | ok (targets : Targets) (horizon : ℚ × ℚ) (tolerances : Option Band) (field : Decision)
  | error (failure : WaterCarbonFeedbackLedger.Failure)
  deriving DecidableEq

private def ledgerRuns? :
    Option (Σ water : Trial, Σ carbon : Trial, WaterCarbonFeedbackRuns.Registered water carbon modelOriginal) := do
  let water ← trial? ledgerWaterSelection ledgerWaterMeasurement ledgerProtocol ledgerConfiguration
    waterRequest waterTrajectory ledgerReceiver.measuredDigest
  let carbon ← trial? ledgerCarbonSelection ledgerCarbonMeasurement ledgerProtocol ledgerConfiguration
    carbonRequest carbonTrajectory ledgerReceiver.measuredDigest
  let registered ← (WaterCarbonFeedbackRuns.check water carbon modelOriginal).toOption
  return ⟨water, carbon, registered⟩

private def ledgerReplay (receiver candidate output : Original) (outputPin : String) :
    Option LedgerReplay := do
  let ⟨water, _, registered⟩ ← ledgerRuns?
  match WaterCarbonFeedbackLedger.check registered ⟨receiver, candidate, output⟩
      ⟨ledgerCandidate.measuredDigest, outputPin⟩ with
  | .error failure => return .error failure
  | .ok checked =>
      return .ok checked.targets (checked.targets.horizon.state (registered.run .baseline).opening.1)
        water.model.operands.balanceTolerance (WaterCarbonFeedbackField.pairDecision registered)

#guard ledgerReplay ledgerReceiver ledgerCandidate ledgerOutput ledgerOutput.measuredDigest = some (.ok
  ⟨⟨3, 10⟩, [⟨900, ⟨2, 43 / 4⟩⟩, ⟨1800, ⟨1, 8⟩⟩, ⟨3600, ⟨3, 10⟩⟩]⟩ (13, 10) (some (1 / 2, 1 / 2)) .within)

#guard ledgerReplay ledgerReceiver ledgerCandidate forgedCheckpoint forgedCheckpoint.measuredDigest =
  some (.error .ledgerRejected)

#guard ledgerReplay ledgerReceiver ledgerCandidate forgedCheckpoint ledgerOutput.measuredDigest =
  some (.error .identityMismatch)

#guard ledgerReplay ledgerCandidate ledgerCandidate ledgerOutput ledgerOutput.measuredDigest =
  some (.error .identityMismatch)

#eval "Water–Carbon verified original signed lateral and gross amounts, three dated stock targets, and a re-pinned forged checkpoint refusal"

open GeoLean.Coupling.WaterCarbonFeedbackBalance (DatedBound datedBound StockComparison)

private def stockReview : Option WaterCarbonFeedbackBalance.Review := do
  let ⟨_, _, registered⟩ ← ledgerRuns?
  let ledger ← (WaterCarbonFeedbackLedger.check registered ⟨ledgerReceiver, ledgerCandidate, ledgerOutput⟩
    ⟨ledgerCandidate.measuredDigest, ledgerOutput.measuredDigest⟩).toOption
  WaterCarbonFeedbackBalance.review ledger

private def stockRow (target residual : ℚ) : StockComparison :=
  ⟨target, 1 / 2, some (residual, residual)⟩

#guard stockReview.map (·.horizon) =
  some (.enclosed (stockRow 13 0, stockRow 10 0))

#guard stockReview.map (·.dated) = some
  [(900, (stockRow 12 (-5 / 4), stockRow (43 / 4) (-3))),
   (1800, (stockRow 11 (1 / 2), stockRow 8 (1 / 2))),
   (3600, (stockRow 13 0, stockRow 10 0))]

#guard stockReview.map (·.decisions) = some
  [.within, .within, .within, .rejected, .rejected, .within, .within, .within, .within]

#guard stockReview.map (·.decision) = some .rejected

private def boundaries : List Stage :=
  [⟨⟨(0, 1800), (10, 7), (23 / 2, 17 / 2)⟩, 0, (0, 0), 0, ⟨1 / 10, 1 / 5⟩, ((0, 100), (0, 100))⟩,
   ⟨⟨(1800, 3600), (23 / 2, 17 / 2), (13, 10)⟩, 1 / 10, (0, 0), 0, ⟨1 / 20, 1 / 4⟩, ((0, 100), (0, 100))⟩]

#guard [900, 1800, 2700, 3600, 3601].map (datedBound ⟨boundaries, .complete⟩) =
  [some ⟨(43 / 4, 31 / 4), 1 / 5⟩, some ⟨(23 / 2, 17 / 2), 1 / 10⟩,
   some ⟨(49 / 4, 37 / 4), 1 / 4⟩, some ⟨(13, 10), 1 / 20⟩, none]

#guard datedBound ⟨boundaries, .domain (1800, 3600)⟩ 900 = none

private def datedBudget : Option (Option Band × Option Band) := do
  let ⟨_, _, registered⟩ ← ledgerRuns?
  let checked ← datedBound ⟨boundaries, .complete⟩ 900
  let budget := checked.admittedBand registered.model (1 / 2, 1 / 2)
  return (budget .water, budget .carbon)

#guard datedBudget = some (some (207 / 20, 223 / 20), none)

#eval "Water–Carbon verified terminal stock, all dated residuals, first-stage knot radii, and independent coordinate budgets"

private def feedbackOriginals : WaterCarbonFeedbackReplay.Originals :=
  ⟨ledgerProtocol, ledgerConfiguration, modelOriginal, ⟨baselineRequest, baselineTrajectory⟩,
    ⟨⟨waterRequest, waterTrajectory⟩, ledgerWaterSelection, ledgerWaterMeasurement⟩,
    ⟨⟨carbonRequest, carbonTrajectory⟩, ledgerCarbonSelection, ledgerCarbonMeasurement⟩,
    ⟨ledgerReceiver, ledgerCandidate, ledgerOutput⟩⟩

private def feedbackApproval : WaterCarbonFeedbackReplay.Approval where
  transfer := "sha256:9a1e09fa4e3735f686f3c453a5b96608b2b5516c101417c3965bd9e1f98136ee"
  receiver := ledgerReceiver.measuredDigest
  protocol := ledgerProtocol.measuredDigest
  configuration := ledgerConfiguration.measuredDigest
  model := modelOriginal.measuredDigest
  baseline := ⟨baselineRequest.measuredDigest, baselineTrajectory.measuredDigest⟩
  water := ⟨⟨waterRequest.measuredDigest, waterTrajectory.measuredDigest⟩,
    makeApproved ledgerWaterSelection ledgerWaterMeasurement ledgerProtocol⟩
  carbon := ⟨⟨carbonRequest.measuredDigest, carbonTrajectory.measuredDigest⟩,
    makeApproved ledgerCarbonSelection ledgerCarbonMeasurement ledgerProtocol⟩
  stock := ⟨ledgerCandidate.measuredDigest, ledgerOutput.measuredDigest⟩

private def feedbackClaim : WaterCarbonFeedbackReplay.Claim :=
  ⟨⟨.enclosed (stockRow 13 0, stockRow 10 0),
    [(900, (stockRow 12 (-5 / 4), stockRow (43 / 4) (-3))),
     (1800, (stockRow 11 (1 / 2), stockRow 8 (1 / 2))),
     (3600, (stockRow 13 0, stockRow 10 0))],
    .within, .within⟩, .rejected⟩

private def replayFailure (approved : WaterCarbonFeedbackReplay.Approval)
    (originals : WaterCarbonFeedbackReplay.Originals) (claim : WaterCarbonFeedbackReplay.Claim) :
    Option WaterCarbonFeedbackReplay.Failure :=
  match WaterCarbonFeedbackReplay.verify limits approved originals claim with
  | .ok _ => none
  | .error reason => some reason

#guard replayFailure feedbackApproval feedbackOriginals feedbackClaim = none

#guard replayFailure feedbackApproval feedbackOriginals { feedbackClaim with decision := .within } =
  some .claimMismatch

private def omittedCheckpoint : WaterCarbonFeedbackReplay.Claim :=
  { feedbackClaim with report := { feedbackClaim.report with dated := feedbackClaim.report.dated.drop 1 } }

#guard replayFailure feedbackApproval feedbackOriginals omittedCheckpoint = some .claimMismatch

private def exchangedControls : WaterCarbonFeedbackReplay.Originals :=
  { feedbackOriginals with water := feedbackOriginals.carbon, carbon := feedbackOriginals.water }

#guard replayFailure feedbackApproval exchangedControls feedbackClaim = some .identityMismatch

#guard replayFailure
  { feedbackApproval with water := feedbackApproval.carbon, carbon := feedbackApproval.water }
  exchangedControls feedbackClaim = some (.controlMismatch .water)

#guard replayFailure feedbackApproval
  { feedbackOriginals with stock := { feedbackOriginals.stock with output := forgedCheckpoint } }
  feedbackClaim = some .identityMismatch

#guard replayFailure { feedbackApproval with stock := { feedbackApproval.stock with output := forgedCheckpoint.measuredDigest } }
  { feedbackOriginals with stock := { feedbackOriginals.stock with output := forgedCheckpoint } }
  feedbackClaim = some (.ledgerRejected .ledgerRejected)

#eval "Water–Carbon replay verified all original roles and the adverse claim and refused both claim and role substitutions"

private def pathStop (segment : Segment) : Option (Stop × Nat × Option ℚ) := do
  let registered ← (WaterCarbonFeedbackRuns.check waterTrial carbonTrial modelOriginal).toOption
  let result := transportPath registered.model [segment]
  return (result.stop, result.stages.length, result.finalRadius)

#guard pathStop ⟨(0, 30000), (10, 7), (10, 7)⟩ = some (.growth (0, 30000), 0, none)
#guard pathStop ⟨(0, 0), (10, 7), (10, 7)⟩ = some (.defects (0, 0), 0, none)
#guard pathStop ⟨(0, 1), (0, 0), (0, 0)⟩ = some (.domain (0, 1), 1, none)

#eval "Water–Carbon verified complete original paths, chained radii, the retained domain failure, and typed first stops"

open GeoLean.Coupling.WaterCarbonFeedbackComparison (component scale segmentReference)
open GeoLean.Coupling.WaterCarbonFeedbackContinuation
  (EquationInBox SegmentEnclosure interiorTube_encloses onSegment segmentReference_zero shared_knot_error)
open GeoLean.Coupling.WaterCarbonFeedbackDefect (Defects slope)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (RealPoint)
open GeoLean.Coupling.WaterCarbonFeedbackTransport (duration stageReport)

private def reconstructedModel : Model :=
  ⟨⟨(0,100),2⟩, ⟨(0,100),3⟩, [⟨1,0,1 / 3600⟩,⟨0,1,-1 / 3600⟩], [⟨1,0,1 / 3600⟩,⟨0,1,-1 / 3600⟩]⟩

private def first : Segment := ⟨(0, 1800), (10, 7), (23 / 2, 17 / 2)⟩
private def second : Segment := ⟨(1800, 3600), (23 / 2, 17 / 2), (13, 10)⟩

private def sameOriginalReference : Option Bool := do
  let registered ← (WaterCarbonFeedbackRuns.check waterTrial carbonTrial modelOriginal).toOption
  return decide (registered.model = reconstructedModel ∧ registered.paths .baseline = [first, second])

#guard sameOriginalReference = some true

private def firstStability : WaterCarbonFeedbackStability.Checked reconstructedModel :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide⟩

private def firstDefects : Defects reconstructedModel first := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private noncomputable def baselinePath (t : ℝ) : RealPoint := (10 + t / 1200, 7 + t / 1200)

private theorem baseline_field (t : ℝ) : reconstructedModel.rhsReal (baselinePath t) = (1 / 1200, 1 / 1200) := by
  apply Prod.ext <;>
    norm_num [reconstructedModel, Model.rhsReal, Term.evalReal, baselinePath] <;> ring

private theorem baseline_continuous : Continuous baselinePath := by
  unfold baselinePath
  fun_prop

private theorem baseline_derivative (t : ℝ) :
    HasDerivAt baselinePath (reconstructedModel.rhsReal (baselinePath t)) t := by
  rw [baseline_field]
  have rate := (hasDerivAt_id t).div_const (1200 : ℝ)
  exact (rate.const_add 10).prodMk (rate.const_add 7)

private theorem baseline_equation : EquationInBox reconstructedModel baselinePath (duration first : ℝ) :=
  ⟨baseline_continuous.continuousOn, fun t _ _ => (baseline_derivative t).hasDerivWithinAt⟩

theorem original_baseline_cannot_exit_the_first_tube :
    SegmentEnclosure reconstructedModel first ⟨0, 0⟩ (onSegment baselinePath first) := by
  have same : onSegment baselinePath first = baselinePath := by
    funext t
    simp [onSegment, first]
  rw [same]
  have rounded : step? (upper reconstructedModel) (duration first) 0
      (weightedRadius reconstructedModel firstDefects.radii) = some ⟨0, 0⟩ := by decide +kernel
  have inside : (stageReport firstDefects 0 ⟨0, 0⟩).interior reconstructedModel = true := by decide +kernel
  apply interiorTube_encloses firstStability firstDefects rounded inside baselinePath baseline_equation
  intro axis
  cases axis <;>
    norm_num [component, scale, segmentReference_zero, Point.real, reconstructedModel, baselinePath, first]

theorem original_baseline_carries_the_endpoint_error_to_the_next_knot
    (axis : WaterCarbonFeedbackStock.State) :
    |component axis (onSegment baselinePath second 0 - segmentReference second 0)| ≤
      scale reconstructedModel axis * (0 : ℝ) := by
  have inherited := shared_knot_error (after := second) (by decide +kernel) rfl rfl
    original_baseline_cannot_exit_the_first_tube axis
  simpa only [Rat.cast_zero] using inherited

open GeoLean.Coupling.WaterCarbonFeedbackRunContinuation
  (PathSpec EquationOnHorizon HorizonEnclosure enclose_horizon)
open GeoLean.Coupling.WaterCarbonFeedbackTransport (transportPath_sound)

private theorem baseline_spec : PathSpec [first, second] (0, 3600) (10, 7) (13, 10) := by
  refine ⟨⟨rfl, rfl, trivial⟩, ?_, rfl, rfl⟩
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide +kernel

private theorem all_baseline_equations : EquationOnHorizon reconstructedModel baselinePath (0, 3600) :=
  ⟨baseline_continuous.continuousOn, fun t _ _ => (baseline_derivative t).hasDerivWithinAt⟩

theorem original_baseline_enclosed_through_final_knot :
    HorizonEnclosure reconstructedModel baselinePath [first, second]
      (transportPath reconstructedModel [first, second]) (0, 3600) (13, 10) := by
  apply enclose_horizon firstStability baselinePath baseline_spec (transportPath_sound firstStability [first, second])
    (by decide +kernel) all_baseline_equations
  simp [baselinePath, Point.real]

theorem original_baseline_uses_the_retained_terminal_radius (axis : WaterCarbonFeedbackStock.State) :
    |component axis (baselinePath 3600 - Point.real (13, 10))| ≤ scale reconstructedModel axis * (0 : ℝ) := by
  obtain ⟨radius, chosen, enclosed⟩ := original_baseline_enclosed_through_final_knot.terminalError
  have zero : (transportPath reconstructedModel [first, second]).finalRadius = some 0 := by decide +kernel
  rw [zero] at chosen
  rw [← Option.some.inj chosen] at enclosed
  simpa only [Rat.cast_zero, Rat.cast_ofNat] using enclosed axis

open GeoLean.Coupling.WaterCarbonFeedbackExistence (clampedField clampedField_eq solve_horizon)

theorem bounded_extension_agrees_on_the_original_boundary :
    clampedField reconstructedModel (0, 100) = reconstructedModel.rhsReal (0, 100) := by
  apply clampedField_eq
  norm_num [Model.inDomain, GeoLean.Validation.SharedSystematicConsistency.realBand, reconstructedModel]

theorem original_baseline_has_solution_through_horizon :
    ∃ path : ℝ → RealPoint, path 0 = (10, 7) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 3600, HasDerivAt path (reconstructedModel.rhsReal (path t)) t) ∧
      path 3600 = (13, 10) := by
  obtain ⟨path, initial, derivative, enclosure⟩ := solve_horizon firstStability baseline_spec
    (transportPath_sound firstStability [first, second]) (by decide +kernel)
  obtain ⟨radius, chosen, error⟩ := enclosure.terminalError
  have zero : (transportPath reconstructedModel [first, second]).finalRadius = some 0 := by decide +kernel
  rw [zero] at chosen
  rw [← Option.some.inj chosen] at error
  have water : |(path 3600).1 - 13| ≤ 0 := by
    simpa only [component, Prod.fst_sub, Point.real, Rat.cast_ofNat, Rat.cast_zero, mul_zero] using error .water
  have carbon : |(path 3600).2 - 10| ≤ 0 := by
    simpa only [component, Prod.snd_sub, Point.real, Rat.cast_ofNat, Rat.cast_zero, mul_zero] using error .carbon
  refine ⟨path, ?_, ?_, Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp water)) (sub_eq_zero.mp (abs_nonpos_iff.mp carbon))⟩
  · simpa only [Point.real, Rat.cast_ofNat, Rat.cast_zero] using initial
  · simpa only [Rat.cast_ofNat, Rat.cast_zero] using derivative

#print axioms GeoLean.Coupling.WaterCarbonFeedbackDynamics.Checked.original
#print axioms GeoLean.Coupling.WaterCarbonFeedbackDynamics.Model.rhs_cast
#print axioms selected_original_model_recovers_exact_rhs
#print axioms foreign_model_refused_in_selected_trial
#print axioms repinned_wrong_unit_refused
#print axioms repinned_one_way_model_refused
#print axioms repinned_foreign_time_datum_refused
#print axioms GeoLean.Coupling.WaterCarbonFeedbackRuns.segments_cover
#print axioms GeoLean.Coupling.WaterCarbonFeedbackRuns.Registered.path_covers
#print axioms GeoLean.Coupling.WaterCarbonFeedbackRuns.EndpointError.admittedBands_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackDefect.candidate_deriv
#print axioms GeoLean.Coupling.WaterCarbonFeedbackDefect.Defects.sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackDefect.report_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackDefect.Defects.weighted_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackStability.chord_inDomain
#print axioms GeoLean.Coupling.WaterCarbonFeedbackStability.fieldAlong_hasDerivAt
#print axioms GeoLean.Coupling.WaterCarbonFeedbackStability.partialBand_contains
#print axioms GeoLean.Coupling.WaterCarbonFeedbackStability.Checked.row_bounds
#print axioms GeoLean.Coupling.WaterCarbonFeedbackComparison.fieldDifference_le
#print axioms GeoLean.Coupling.WaterCarbonFeedbackComparison.comparison_hasDerivAt
#print axioms GeoLean.Coupling.WaterCarbonFeedbackComparison.weighted_error_comparison
#print axioms GeoLean.Coupling.WaterCarbonFeedbackComparison.segment_error_comparison
#print axioms positive_rate_amplifies_incoming_error
#print axioms zero_rate_integrates_the_defect
#print axioms negative_rate_contracts_incoming_error
#print axioms negative_rate_retains_the_defect_equilibrium
#print axioms zero_error_is_preserved
#print axioms GeoLean.Coupling.WaterCarbonFeedbackEnvelope.outward_ge
#print axioms GeoLean.Coupling.WaterCarbonFeedbackEnvelope.outward_lt
#print axioms GeoLean.Coupling.WaterCarbonFeedbackEnvelope.step_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackEnvelope.step_nonnegative
#print axioms GeoLean.Coupling.WaterCarbonFeedbackEnvelope.growth_on_refusal
#print axioms GeoLean.Coupling.WaterCarbonFeedbackTransport.transport_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackTransport.Sound.complete_covers
#print axioms GeoLean.Coupling.WaterCarbonFeedbackTransport.physicalTube_contains
#print axioms GeoLean.Coupling.WaterCarbonFeedbackTransport.Stage.tube_strict
#print axioms GeoLean.Coupling.WaterCarbonFeedbackContinuation.no_first_exit
#print axioms GeoLean.Coupling.WaterCarbonFeedbackContinuation.interiorTube_encloses
#print axioms GeoLean.Coupling.WaterCarbonFeedbackContinuation.shared_knot_error
#print axioms original_baseline_cannot_exit_the_first_tube
#print axioms original_baseline_carries_the_endpoint_error_to_the_next_knot
#print axioms GeoLean.Coupling.WaterCarbonFeedbackRunContinuation.PathSpec.covers
#print axioms GeoLean.Coupling.WaterCarbonFeedbackRunContinuation.enclose_horizon
#print axioms GeoLean.Coupling.WaterCarbonFeedbackRunContinuation.registered_enclosed
#print axioms original_baseline_enclosed_through_final_knot
#print axioms original_baseline_uses_the_retained_terminal_radius
#print axioms GeoLean.Coupling.WaterCarbonFeedbackExistence.clampedField_eq
#print axioms GeoLean.Coupling.WaterCarbonFeedbackExistence.clampedField_bounded_lipschitz
#print axioms GeoLean.Coupling.WaterCarbonFeedbackExistence.solve_horizon
#print axioms GeoLean.Coupling.WaterCarbonFeedbackExistence.solve_registered
#print axioms GeoLean.Coupling.WaterCarbonFeedbackExistence.endpoint_of_complete
#print axioms bounded_extension_agrees_on_the_original_boundary
#print axioms original_baseline_has_solution_through_horizon
#print axioms GeoLean.Coupling.WaterCarbonFeedbackResponse.roleBands_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackResponse.review_enclosure_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackResponse.review_decision_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedback.responseDecision_rejected_gates
#print axioms GeoLean.Coupling.WaterCarbonFeedbackField.Readings.response_enclosed
#print axioms GeoLean.Coupling.WaterCarbonFeedbackField.review_within_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackField.pair_within_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackField.measurement_rejected_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackLedger.stockEnding_identity
#print axioms GeoLean.Coupling.WaterCarbonFeedbackLedger.Checked.original_targets
#print axioms GeoLean.Coupling.WaterCarbonFeedbackLedger.Checked.horizon_target
#print axioms GeoLean.Coupling.WaterCarbonFeedbackBalance.datedBound_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackBalance.datedCoordinate_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackBalance.compare_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackBalance.horizonComparison_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackBalance.datedComparison_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackBalance.Review.within_each
#print axioms GeoLean.Coupling.WaterCarbonFeedbackBalance.Review.rejects_any
#print axioms GeoLean.Coupling.WaterCarbonFeedbackBalance.review_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackReplay.Verified.original_roles
#print axioms GeoLean.Coupling.WaterCarbonFeedbackReplay.Verified.stock_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedbackReplay.Verified.rejects_adverse

end GeoLean.WaterCarbonFeedbackDynamicsFixture
