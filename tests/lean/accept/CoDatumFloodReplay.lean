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
