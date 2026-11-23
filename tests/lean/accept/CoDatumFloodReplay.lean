import GeoLean.Validation.CoDatumFloodReplay

namespace GeoLean.CoDatumFloodFixture

open GeoLean.Validation.CoDatumFloodObservation
open GeoLean.Validation.RegisteredAllowanceCriteria (Decision)
open GeoLean.Validation.SharedBiasOriginals (Document)
open GeoLean.Wire (Limits)

private def limits : Limits := {bytes := 65536}
private def raw (text : String) := text.toUTF8.data.toList

private def candidate : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/candidate.json"),
    ⟨"sha256:2c8e1e41e4b0500f61e7940edbe7c58e69a4c532474869a8b13cc3326c7b750d", 112⟩⟩

private def model : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/model.json"),
    ⟨"sha256:83dd59d654e0896e1da16a8cd2fec606da9790ed8d3ab651428bf3f7b47a2e0c", 107⟩⟩

private def mesh : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/mesh.json"),
    ⟨"sha256:2b9f60f685385b1e41f1c487a238767ffe7e19581fbd8ef1ea0889aa3cc41e3b", 130⟩⟩

private def targetMap : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/target-map.json"),
    ⟨"sha256:d64803bebaede364310ad6a26cccadb7bffe86a436c925c2fb106863c5af9b0c", 121⟩⟩

private def frame : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/frame.json"),
    ⟨"sha256:4541ed921c32fe1f53442b359203549209fa68f537e43d1a5b41dc8b8c84bac2", 127⟩⟩

private def datum : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/datum.json"),
    ⟨"sha256:0366cac6d62c7b944f99834835028eaac5753d7d76827388df107872d92b405e", 116⟩⟩

private def clock : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/clock.json"),
    ⟨"sha256:532e0b442eaaf75b3cae4e8823778d6fe2b39eb8d87015e22f8cf390544b3bba", 96⟩⟩

private def waterInstrument : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/water-instrument.json"),
    ⟨"sha256:436f3e42378c1ffbfa7e6eaceb25336c7522f312a98337b60bb7f56984d5d838", 107⟩⟩

private def bedInstrument : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/bed-instrument.json"),
    ⟨"sha256:ae8ad41337ac5ed1a100dc9cdf27bacd3e54981ea1bcfe3a3703ae05c72aeb05", 107⟩⟩

private def datumStudy : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/datum-study.json"),
    ⟨"sha256:bc72653f1c5d95c86bc2c9f19738b98e30374cbd548001ef9d3b9ae1f1d31b3b", 140⟩⟩

private def jointLaw : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/joint-law.json"),
    ⟨"sha256:06ee674b431b9850c594e3edd8058065a8d3990f014d95f3679ba8fd3ffca112", 108⟩⟩

private def jointEvent : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/joint-event.json"),
    ⟨"sha256:b0db05685cd800a7179c259409776c525324d6c7b8aa9ca2066141890feb1a7d", 113⟩⟩

private def marginal : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/marginal.json"),
    ⟨"sha256:779ecc5f1b71194f59c67373248a76e21c72695b750a4011008f579adf6c4432", 112⟩⟩

private def deterministic : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/deterministic.json"),
    ⟨"sha256:58a0ce0f6f2ce8c22d97a0b53f3c7de7b2197dd6782a5488704f08598acc849d", 127⟩⟩

private def alphaWet : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/alpha-wet.json"),
    ⟨"sha256:2a865ecc6b4c70dc2ceaec06dd2d9d61542c8f315b03caf663eaf22ebe738d3b", 126⟩⟩

private def alphaWetCalibration : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/calibration/wet.json"),
    ⟨"sha256:793f249307f3856841b6143372c899681d55da05e440b0b7d8e599bf1bcfcb91", 1999⟩⟩

private def alphaWetWaterKey : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/alpha-wet-water-key.json"),
    ⟨"sha256:9d63e72577d52b669398545a271abae5d1e05c8493ccb1239219eecf96524d17", 120⟩⟩

private def sharedBedKey : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/shared-bed-key.json"),
    ⟨"sha256:a4d448c4d010246f1b2a009f7e6e559b2b83eeb6b86b801ec13a71aad18c4bf1", 128⟩⟩

private def alphaDry : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/alpha-dry.json"),
    ⟨"sha256:336bb6ce0904877f7d95f5d0b8bf3b08a169b579b80daae0f8c3e42074131448", 126⟩⟩

private def alphaDryCalibration : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/calibration/dry.json"),
    ⟨"sha256:78f2741aeffa8b6122673740de716192fa147d478e5a4a3a11adda719bc81d78", 1999⟩⟩

private def alphaDryWaterKey : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/alpha-dry-water-key.json"),
    ⟨"sha256:3dd7b651ff6dde45b0cda6c47313cf95109a28ecfe85f613309b67e1cb000e60", 120⟩⟩

private def betaMissing : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/beta-missing.json"),
    ⟨"sha256:0cd334ad989ffdc9ec8dc3b6e640ebde42c4d39ed9b0e306fb28b7d086ce1854", 130⟩⟩

private def betaMissingCalibration : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/calibration/missing.json"),
    ⟨"sha256:7b32d44f3759fd6ceb2bcbfa3a99d10ab645ee103ca91b48dd51110641202a99", 1785⟩⟩

private def betaMissingWaterKey : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/beta-missing-water-key.json"),
    ⟨"sha256:e7bf5a45069c5be7b624376dae53440419825d43f46291f69c70c204e32b3c55", 124⟩⟩

private def betaBedKey : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/beta-bed-key.json"),
    ⟨"sha256:bd5551833ba8257a3961394c02f9b2ba4c66a6cce78c11736750c513e5f5ed80", 102⟩⟩

private def method : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/public/method.json"),
    ⟨"sha256:c4fe094a7f3982a2f931006b67ad8c1cb13ad76709b744645031fa660fdcc96f", 1593⟩⟩

private def fittingKey : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/fitting-key.json"),
    ⟨"sha256:b94fad2265c6b446c2b4c7e6269846ba3339b370d089a222903f0b71d5fb9b5f", 111⟩⟩

private def fittingReading : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/fitting-reading.json"),
    ⟨"sha256:0d630d11cfb873f0317731bb50022e543a6f30685747e47d72910efdc6969c70", 119⟩⟩

private def partition : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/public/partition.json"),
    ⟨"sha256:4fdd0e0f6680f094b37a28bf3812fd87e072a53d4e7c032eefac45fc509f0d01", 2564⟩⟩

private def plan : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/public/plan.json"),
    ⟨"sha256:47c936ef0647813e9b3e5f4763f8ac4ee3ee5ea26bc341e60f1dd4af3bfe9e7a", 2036⟩⟩

private def runInputs : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/run-inputs.json"),
    ⟨"sha256:30c00d3b07ddb937d62dc6ae18dc4970de21e21bb225418a38e79e27cc1ff771", 131⟩⟩

private def prediction : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/public/prediction.json"),
    ⟨"sha256:0cfa26866409ebb5c03777bbaccac9de538fccf5000ab74fd2ba9889ce64bcf6", 1282⟩⟩

private def implementation : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/implementation.json"),
    ⟨"sha256:e2ea285063946b3a59e93add1d07af7dd12e35e1fa0caf7cd6e1c14a9c79ad91", 123⟩⟩

private def environment : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/environment.json"),
    ⟨"sha256:c2f7bee1f85cf61910ebcd755ca5ec5bea47ae63ac1e9bea3dc51e3d3a95c32e", 121⟩⟩

private def workload : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/workload.json"),
    ⟨"sha256:00d71f1717bc964c87ebc9b1c02c6cf31e93533bc34c0b4c18d3bb3a088a27b7", 115⟩⟩

private def observerReceipt : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/context/observer-receipt.json"),
    ⟨"sha256:206aee8cccae0645e5e3305e71e04da47210554602c8b572860c076385032f05", 116⟩⟩

private def run : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/public/run.json"),
    ⟨"sha256:74f23eed1faa30304c8c3c3cb7511562eaf9e4ac576abe2f605df4a4883363c0", 1701⟩⟩

private def wetWater : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/released/wet-water.json"),
    ⟨"sha256:84577b0fdd25a3558b8a6ba7c6447a03851953ab4ed5c9717b217c1cc0d6a648", 1300⟩⟩

private def dryWater : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/released/dry-water.json"),
    ⟨"sha256:d03f095bd3c60c8002b4da297b9d48ed75f96f344eec385b38a25832e20a23fa", 1274⟩⟩

private def sharedBed : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/released/shared-bed.json"),
    ⟨"sha256:2b7adf6bd3f9d4d4500ad2ba0915541b0f0b7f190b517f9c2bffa20e11722111", 1395⟩⟩

private def betaBed : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/released/beta-bed.json"),
    ⟨"sha256:754c7df01356a067aab9edded1f454b85ded2113ba79c7b334d4e425303be067", 1298⟩⟩

private def publication : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/public/release.json"),
    ⟨"sha256:80881c4b38411ca89ca42d0c59353ee2bbdf9741e1b3c73e6eab2103079387da", 2229⟩⟩

private def scope : SurveyScope :=
  ⟨candidate.measured, model.measured, mesh.measured, targetMap.measured,
    frame.measured, datum.measured, clock.measured, 40, 2⟩

private def basicCalibrationEvidence := [waterInstrument, bedInstrument, datumStudy, jointLaw]
private def pairedEvidence := basicCalibrationEvidence ++ [jointEvent, marginal]

private def calibrations : List CalibrationInput :=
  [⟨alphaWetCalibration, pairedEvidence⟩, ⟨alphaDryCalibration, pairedEvidence⟩,
    ⟨betaMissingCalibration, basicCalibrationEvidence ++ [deterministic]⟩]

private def originalPlan : PlanSelection :=
  ⟨plan.measured, scope, 6, method.measured, partition.measured⟩

private def originalRun : RunSelection :=
  ⟨run.measured, ⟨implementation.measured, environment.measured, runInputs.measured, workload.measured,
    observerReceipt.measured, prediction.measured⟩, 7, 8⟩

private def originalRelease : ReleaseSelection := ⟨publication.measured, 10, 11, 12, []⟩

private def inputs : PublicInputs :=
  ⟨originalPlan, plan, partition, method, calibrations, originalRun, run, prediction, originalRelease, publication⟩

private def readings := [betaBed, dryWater, wetWater, sharedBed]

private def exactOriginalOutcome : Bool :=
  match prepareSurvey inputs limits with
  | .error _ => false
  | .ok prepared =>
    match replaySurvey prepared readings with
    | .error _ => false
    | .ok replayed =>
      let report := replayed.report
      match report.depth, replayed.patches.rows, report.familyRisk with
      | [(alpha, cross), (beta, absent)], [wet, dry, missing], some risk =>
        decide (alpha = "alpha" ∧ beta = "beta" ∧
          cross.observed = ⟨1, some (31/10)⟩ ∧ cross.error = ⟨0, some (8/5)⟩ ∧ cross.decision = .within ∧
          absent.observed = ⟨0, none⟩ ∧ absent.decision = .unresolved ∧
          report.extent.observed = ⟨2, some 6⟩ ∧ report.extent.error = ⟨1, some 6⟩ ∧
          report.extent.decision = .rejected ∧
          wet.depth = ⟨5/2, some (11/2)⟩ ∧ dry.depth = ⟨0, some (3/2)⟩ ∧ missing.depth = ⟨0, none⟩ ∧
          wet.readingPins.bed = some sharedBed.measured ∧ dry.readingPins.bed = wet.readingPins.bed ∧
          missing.readingPins.water = none ∧
          wet.contrastVariance = 4 ∧ dry.contrastVariance = 1 ∧ missing.contrastVariance = 0 ∧
          risk.failureUpper = 1/10 ∧ risk.successLower = 9/10 ∧
          report.run = run.measured ∧ report.produced = prediction.measured ∧ report.release = publication.measured)
      | _, _, _ => false

#guard exactOriginalOutcome


private def badUnitPlan : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/wrong-unit-plan.json"),
    ⟨"sha256:8a0ec6bc02cbabc792124201b7f7810d1fe355415c6f5d952a11c8f6bc874edc", 2037⟩⟩

private def wrongAreaPlan : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/nonclosing-area-plan.json"),
    ⟨"sha256:9ddf2dd4cf407e92a3d3fb144cbb3f0367b940579fd7c1e58f074c9bc1284747", 2036⟩⟩

private def zeroResolutionPlan : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/zero-resolution-plan.json"),
    ⟨"sha256:0aadc5cb2fe03f4e37c758ea5cdff714f976fd1030155b45bc344b41bb6b0139", 2036⟩⟩

private def duplicatePatchPlan : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/repeated-support-plan.json"),
    ⟨"sha256:bc1306fbc394c9518812a5271735e8cad9ad5031ae758e2058db94de18bc7195", 2036⟩⟩

private def fitPartition : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/fitting-key-partition.json"),
    ⟨"sha256:2661ff80125173ceb5a98ca63b1c42637ce99c27a6c620ba2d6789c2784a022c", 2564⟩⟩

private def fitPlan : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/fitting-key-plan.json"),
    ⟨"sha256:a2ace2a479d1152cb91565be53fa70ef5a9d5105b6e0c8a6d4533e6a842d2023", 2036⟩⟩

private def missingEventMethod : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/missing-event-method.json"),
    ⟨"sha256:c60b925395ca19aa5055569a16a4c8ec68afa3130b0623fa873bbdcd52a22342", 1496⟩⟩

private def missingEventPlan : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/missing-event-plan.json"),
    ⟨"sha256:4e8e66a5821151e5e514937c9844319c07613a5be56a27d856a7bb27d83d179e", 2036⟩⟩

private def negativeToleranceMethod : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/negative-tolerance-method.json"),
    ⟨"sha256:6f35c26b33e52ec47e2f3af4186bebe618c29cba96d000e1d39a3d94643a4c13", 1594⟩⟩

private def negativeTolerancePlan : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/negative-tolerance-plan.json"),
    ⟨"sha256:61ea846479608780fb3732d46f8692ebee8b3e71051f92444c0f8a0866efcd81", 2036⟩⟩

private def nonPsdCalibration : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/indefinite-calibration.json"),
    ⟨"sha256:c281ea7876d555d05d5b4e37762c1695d50293676a2a79c8053d4aba9965585c", 1999⟩⟩

private def unequalCalibration : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/unequal-loading-calibration.json"),
    ⟨"sha256:becaa74317d7012ab667f9046722381008efaaecc0510f1c7489eac0e39255b3", 1999⟩⟩

private def foreignLawCalibration : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/foreign-law-calibration.json"),
    ⟨"sha256:13f73ec05492becf652ce3f110f0b33efedd8a7785a43238f6a2e1b7f69101a0", 1998⟩⟩

private def reversedCalibration : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/reversed-signed-calibration.json"),
    ⟨"sha256:3b6c55e35d2ad8b4adda8a45a8a57e67c0ce769e0a0df0097bd26d5e3c5117e6", 1999⟩⟩

private def lateCalibration : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/late-calibration.json"),
    ⟨"sha256:f455aca24b52ed233b62675ba156dd1493303698fbc26f6f6f2451786a85a09e", 1999⟩⟩

private def earlyRun : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/early-run.json"),
    ⟨"sha256:e56ddc4e002c66628fd1ed6f85276ce0399e2792deaf7b1e085112c4ab077cd4", 1701⟩⟩

private def shortRelease : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/missing-slot-release.json"),
    ⟨"sha256:050d8c7e2537c789abc0b542db02cc8d3f9121ba4f44b92b5683e03149c5ac51", 2108⟩⟩

private def aliasedRelease : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/aliased-reading-release.json"),
    ⟨"sha256:ac0ea4e8b99ab1b72a1e189bb4aaa5d130b5585ef6c5404481f379452fe88d86", 2229⟩⟩

private def priorRelease : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/previous-reading-release.json"),
    ⟨"sha256:6c5c0fe599d23ee7d156f259aaa88474e1b519054cdc1711f4d21638b7837c85", 2228⟩⟩

private def calibrationAliasRelease : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/calibration-alias-release.json"),
    ⟨"sha256:c860883317f30fc6642c3d6e80abb5062c79be3f264eebef151199ca06393e1e", 2228⟩⟩

private def earlyRelease : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/early-reading-release.json"),
    ⟨"sha256:ee03bed19c24d48dac28a697c30f3bf9ee0f96e4f47c1e7cb0a102a5c416b8fb", 2228⟩⟩

private def wrongInstrumentReading : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/foreign-instrument-reading.json"),
    ⟨"sha256:2e06e22eedc780c89f185686e0887135fa6376be172603e292c67e47ec21fe0e", 1300⟩⟩

private def wrongSupportReading : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/foreign-support-reading.json"),
    ⟨"sha256:d9e9da9b2b05aa291958145a96e235c27bf6b74ad15420d8d309c1eef0b73100", 1300⟩⟩

private def lateReading : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/late-reading.json"),
    ⟨"sha256:8a9cb7f64d32a52989835f9865b10d63b64043c42a091f809e57248a7af5aab4", 1301⟩⟩

private def reversedReading : Document :=
  ⟨raw (include_str "../../fixtures/codatum_flood/controls/reversed-reading.json"),
    ⟨"sha256:d938912f1fc5d8a9627df9a571be48089cc22186151f6864e2e71d9ff7505acc", 1300⟩⟩

private def refusal {α ε : Type} : Except ε α → Option ε
  | .error reason => some reason
  | .ok _ => none

private def planRefusal (body : Document) : Option PlanFailure :=
  refusal (preflightPlan { originalPlan with original := body.measured } body limits)

#guard refusal (preflightPlan originalPlan wrongAreaPlan limits) == some .originalMismatch
#guard planRefusal badUnitPlan == some .planRejected
#guard planRefusal wrongAreaPlan == some .geometryRejected
#guard planRefusal zeroResolutionPlan == some .geometryRejected
#guard planRefusal duplicatePatchPlan == some .geometryRejected

private def priorPartitionRefusal : Option PartitionFailure := do
  let selected := { originalPlan with original := fitPlan.measured, partition := fitPartition.measured }
  let original ← (preflightPlan selected fitPlan limits).toOption
  refusal (checkPartition original fitPartition)

#guard priorPartitionRefusal == some .previousExposure

private def methodRefusal (plan method : Document) : Option MethodFailure := do
  let selected := { originalPlan with original := plan.measured, method := method.measured }
  let original ← (preflightPlan selected plan limits).toOption
  refusal (checkMethod original method calibrations)

#guard methodRefusal missingEventPlan missingEventMethod == some .riskMismatch
#guard methodRefusal negativeTolerancePlan negativeToleranceMethod == some .criteriaMismatch

private def calibrationRefusal (body : Document) (evidence : List Document := pairedEvidence) :
    Option CalibrationFailure :=
  let patch : Patch := ⟨alphaWet.measured, 2, 1/2, body.measured⟩
  refusal (checkCalibration scope 6 patch body evidence limits)

#guard calibrationRefusal nonPsdCalibration == some .calibrationRejected
#guard calibrationRefusal unequalCalibration == some .unequalDatumLoading
#guard calibrationRefusal foreignLawCalibration == some .lawMismatch
#guard calibrationRefusal reversedCalibration == some .intervalRejected
#guard calibrationRefusal lateCalibration == some .lateCalibration
#guard calibrationRefusal alphaWetCalibration (pairedEvidence.reverse) == some .originalEvidenceMismatch

private def earlierRunInput : PublicInputs :=
  let selected := { originalRun with original := earlyRun.measured, startedAt := 6 }
  { inputs with run := earlyRun, runSelection := selected }

#guard refusal (prepareSurvey earlierRunInput limits) == some (.run .custodyRejected)

private def releaseRefusal (body : Document) (acquired : Nat := 10) : Option PreparationFailure :=
  let selected := { originalRelease with original := body.measured, acquiredAt := acquired }
  refusal (prepareSurvey { inputs with publication := body, releaseSelection := selected } limits)

#guard releaseRefusal shortRelease == some (.release .wrongRoster)
#guard releaseRefusal aliasedRelease == some (.release .readingAlias)
#guard releaseRefusal priorRelease == some (.release .previousExposure)
#guard releaseRefusal calibrationAliasRelease == some (.release .previousExposure)
#guard releaseRefusal earlyRelease 8 == some (.release .custodyRejected)
#guard refusal (prepareSurvey { inputs with produced := wetWater } limits) == some (.prediction .originalMismatch)

private def replayRefusal (bodies : List Document) : Option ReplayFailure := do
  let prepared ← (prepareSurvey inputs limits).toOption
  refusal (replaySurvey prepared bodies)

#guard replayRefusal [dryWater, sharedBed, betaBed] == some (.projection .originalRoster)
#guard replayRefusal (readings ++ [fittingReading]) == some (.projection .originalRoster)

private def readingRefusal (body : Document) : Option ReadingFailure :=
  let expected : ReadingContext := ⟨scope, alphaWetWaterKey.measured, waterInstrument.measured,
    alphaWet.measured, 8, 10⟩
  refusal (checkReading expected limits (some body.measured) (some body))

#guard readingRefusal wrongInstrumentReading == some .roleMismatch
#guard readingRefusal wrongSupportReading == some .roleMismatch
#guard readingRefusal lateReading == some .chronologyRejected
#guard readingRefusal reversedReading == some .readingRejected

#print axioms CoDatum.contrast_eq
#print axioms PartialEnclosure.depth_sound
#print axioms CheckedResidualCovariance.variance_nonnegative
#print axioms ResidualMeaning.contrast_variance
#print axioms joint_residual_coverage
#print axioms CheckedRelease.disjoint_public_originals
#print axioms PreparedSurvey.measured_lineage
#print axioms projected_extent_sound
#print axioms projected_mean_sound
#print axioms Comparison.rejection_sound

end GeoLean.CoDatumFloodFixture
