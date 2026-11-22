import GeoLean.Statistics.ContinuousSplitConformal

namespace GeoLean.SplitConformalFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics
open SplitConformalSource
open GeoLean.Wire MeasureTheory

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private def tiedRequest := include_str "../../fixtures/split_conformal/tied-request.json"
private def tiedRisk := include_str "../../fixtures/split_conformal/tied-risk.json"
private def tiedObserved := include_str "../../fixtures/split_conformal/tied-observed.json"
private def fullRequest := include_str "../../fixtures/split_conformal/full-request.json"
private def fullRisk := include_str "../../fixtures/split_conformal/full-risk.json"
private def fullObserved := include_str "../../fixtures/split_conformal/full-observed.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}

deriving instance DecidableEq for RiskReport
deriving instance DecidableEq for ObservedReport

private def originalLaw : SourceIndex :=
  ⟨"sha256:e7e9dee73a62d9d8fa1612ac31e99e2d4acd09700ebd597113885c8bff1dbd99", 113⟩
private def originalPredictor : SourceIndex :=
  ⟨"sha256:99f93d214c7dbe4d51d63eeb185fce8d4971b94a3787afe308635749264cad1b", 117⟩
private def originalTraining : SourceIndex :=
  ⟨"sha256:1f06e5ed031f9c1adfd742017585627cb26bd374aff36e322c2a1cc788abb327", 64⟩
private def calibration1 : SourceIndex :=
  ⟨"sha256:8e315074cd3b829f691ea774981e10725a24acc512f17e2f9ae781b4611224bd", 97⟩
private def calibration2 : SourceIndex :=
  ⟨"sha256:457941fc6c64cd18908af1028ec5b017fa49c663c2d88379df062a45dfbc85c1", 97⟩
private def calibration3 : SourceIndex :=
  ⟨"sha256:8fb056e8318b07e1047ecf7924fc593a1c094dfae8f4d57a676e2fcdf4f29bac", 97⟩
private def originalTest : SourceIndex :=
  ⟨"sha256:653b963f1f1c1e3160c3c7efe18b25e76463081268ce9eccb29ac283868934a6", 53⟩

private def split : Split :=
  ⟨originalLaw, originalPredictor, [originalTraining], [calibration1, calibration2, calibration3], originalTest⟩

private def selected (rank : ℕ) (risk : ℚ) : Declaration :=
  ⟨split, ⟨.difference {}, 3, rank, 1 / 100, 1 / 50, risk⟩⟩

private def calibrated : List CalibrationScore :=
  [⟨calibration1, 1 / 4⟩, ⟨calibration2, 1 / 4⟩, ⟨calibration3, 1 / 4⟩]

private def tiedSelection := selected 2 (1 / 2)
private def fullSelection := selected 4 (1 / 20)
private def tiedReportedRisk : RiskReport := ⟨tiedSelection, 1 / 2⟩
private def fullReportedRisk : RiskReport := ⟨fullSelection, 1 / 20⟩
private def tiedReportedRegion : ObservedReport :=
  ⟨tiedSelection, calibrated, some (1 / 4), 1 / 2, .interval (11 / 50) (39 / 50)⟩
private def fullReportedRegion : ObservedReport :=
  ⟨fullSelection, calibrated, none, 1 / 2, .full⟩

private def tiedRiskCertificate : OriginalRiskCertificate (raw tiedRequest) (raw tiedRisk) limits :=
  ⟨tiedSelection, tiedReportedRisk, by decide +kernel, by decide +kernel, ⟨rfl, by decide +kernel, by decide +kernel, rfl⟩⟩

private def fullRiskCertificate : OriginalRiskCertificate (raw fullRequest) (raw fullRisk) limits :=
  ⟨fullSelection, fullReportedRisk, by decide +kernel, by decide +kernel, ⟨rfl, by decide +kernel, by decide +kernel, rfl⟩⟩

private def tiedObservedCertificate : OriginalObservedCertificate (raw tiedRequest) (raw tiedObserved) limits :=
  ⟨tiedSelection, tiedReportedRegion, tiedRiskCertificate.original_request, by decide +kernel,
    ⟨rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩⟩

private def fullObservedCertificate : OriginalObservedCertificate (raw fullRequest) (raw fullObserved) limits :=
  ⟨fullSelection, fullReportedRegion, fullRiskCertificate.original_request, by decide +kernel,
    ⟨rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩⟩

private def acceptsRisk (request packet : String) (expected : RiskReport) : Bool :=
  match replayRisk (raw request) (raw packet) limits with
  | .ok checked => decide (checked.selected = expected.declaration ∧ checked.report = expected)
  | .error _ => false

private def acceptsObserved (request packet : String) (expected : ObservedReport) : Bool :=
  match replayObserved (raw request) (raw packet) limits with
  | .ok checked => decide (checked.selected = expected.declaration ∧ checked.report = expected)
  | .error _ => false

#guard acceptsRisk tiedRequest tiedRisk tiedReportedRisk
#guard acceptsRisk fullRequest fullRisk fullReportedRisk
#guard acceptsObserved tiedRequest tiedObserved tiedReportedRegion
#guard acceptsObserved fullRequest fullObserved fullReportedRegion

theorem tied_original_conditional_risk :
    UniformUnit.law.real
      (ContinuousSplitConformal.interpretation tiedSelection tiedRiskCertificate.checked.admissible).failure ≤
        (1 / 2 : ℝ) := by
  have covered := ContinuousSplitConformal.conditional_coverage tiedRiskCertificate.checked
  simpa only [tiedRiskCertificate, tiedReportedRisk, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using covered

theorem full_original_conditional_risk :
    UniformUnit.law.real
      (ContinuousSplitConformal.interpretation fullSelection fullRiskCertificate.checked.admissible).failure ≤
        (1 / 20 : ℝ) := by
  have covered := ContinuousSplitConformal.conditional_coverage fullRiskCertificate.checked
  simpa only [fullRiskCertificate, fullReportedRisk, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using covered

theorem tied_original_region (response : ℝ) :
    response ∈ Set.Icc (11 / 50 : ℝ) (39 / 50) ↔
      ¬ (tiedSelection.procedure.rank ≤ Conformal.numericalCount
        ((tiedReportedRegion.cutoffClaim tiedSelection.procedure).vector |response - (tiedReportedRegion.center : ℝ)|)
        tiedSelection.procedure.test tiedSelection.procedure.calibrationError tiedSelection.procedure.testError) := by
  simpa only [tiedObservedCertificate, tiedReportedRegion, Region.Contains, Rat.cast_div, Rat.cast_ofNat] using
    tiedObservedCertificate.checked.observed_region response

theorem full_original_region (response : ℝ) :
    ¬ (fullSelection.procedure.rank ≤ Conformal.numericalCount
      ((fullReportedRegion.cutoffClaim fullSelection.procedure).vector |response - (fullReportedRegion.center : ℝ)|)
      fullSelection.procedure.test fullSelection.procedure.calibrationError fullSelection.procedure.testError) :=
  (fullObservedCertificate.checked.observed_region response).mp trivial

private def riskRefusal (request report : String) : Option Failure :=
  match replayRisk (raw request) (raw report) limits with
  | .ok _ => none
  | .error error => some error

private def observedRefusal (request report : String) : Option ObservedFailure :=
  match replayObserved (raw request) (raw report) limits with
  | .ok _ => none
  | .error error => some error

private def originalJson (source : SourceIndex) : String :=
  "{\"bytes\":" ++ toString source.bytes ++ ",\"sha256\":\"" ++ source.digest ++ "\"}"

private def rowJson (source : SourceIndex) : String :=
  "{\"original\":" ++ originalJson source ++ ",\"residual\":\"1/4\"}"

private def changeRiskSelection (original replacement : String) : Option Failure :=
  riskRefusal (tiedRequest.replace original replacement) (tiedRisk.replace original replacement)

#guard changeRiskSelection (originalJson originalTraining) (originalJson calibration1) == some .roleMismatch
#guard changeRiskSelection (originalJson originalTest) (originalJson originalTraining) == some .roleMismatch
#guard changeRiskSelection (originalJson calibration2) (originalJson calibration1) == some .roleMismatch
#guard changeRiskSelection r#""calibration_count":3"# r#""calibration_count":2"# == some .roleMismatch
#guard changeRiskSelection r#""rank":2"# r#""rank":5"# == some .invalidProcedure
#guard changeRiskSelection r#""risk":"1/2""# r#""risk":"1/4""# == some .invalidProcedure
#guard changeRiskSelection r#""test_error":"1/50""# r#""test_error":"-1/50""# == some .invalidProcedure
#guard riskRefusal tiedRequest (tiedRisk.replace (originalJson originalLaw) (originalJson originalPredictor)) ==
  some .scopeMismatch
#guard riskRefusal tiedRequest (tiedRisk.replace r#""failure_upper":"1/2""# r#""failure_upper":"1/20""#) ==
  some .riskMismatch
#guard riskRefusal tiedRequest tiedObserved == some .reportRejected
#guard riskRefusal tiedRisk tiedRisk == some .requestRejected

#guard observedRefusal tiedRequest
  (tiedObserved.replace (originalJson originalPredictor) (originalJson originalLaw)) == some .scopeMismatch
#guard observedRefusal tiedRequest (tiedObserved.replace r#""dimension":[0,0,0,0,0,0,0]"#
  r#""dimension":[1,0,0,0,0,0,0]"#) == some .scopeMismatch
#guard observedRefusal tiedRequest (tiedObserved.replace
  (rowJson calibration1 ++ "," ++ rowJson calibration2)
  (rowJson calibration2 ++ "," ++ rowJson calibration1)) == some .calibrationMismatch
#guard observedRefusal tiedRequest (tiedObserved.replace (rowJson calibration1) (rowJson originalTraining)) ==
  some .calibrationMismatch
#guard observedRefusal tiedRequest (tiedObserved.replace (rowJson calibration1 ++ ",") "") ==
  some .calibrationMismatch
#guard observedRefusal tiedRequest (tiedObserved.replace r#""cutoff":"1/4""# r#""cutoff":"1/5""#) ==
  some .cutoffMismatch
#guard observedRefusal tiedRequest (tiedObserved.replace r#""cutoff":"1/4""# r#""cutoff":null"#) ==
  some .cutoffMismatch
#guard observedRefusal fullRequest (fullObserved.replace r#""cutoff":null"# r#""cutoff":"1/4""#) ==
  some .cutoffMismatch
#guard observedRefusal tiedRequest (tiedObserved.replace r#""lower":"11/50""# r#""lower":"23/100""#) ==
  some .regionMismatch
#guard observedRefusal tiedRequest (tiedObserved.replace r#""region":{"lower":"11/50","upper":"39/50"}"# r#""region":"full""#) ==
  some .regionMismatch
#guard observedRefusal fullRequest (fullObserved.replace r#""region":"full""# r#""region":{"lower":"0/1","upper":"1/1"}"#) ==
  some .regionMismatch
#guard observedRefusal tiedRequest
  (tiedObserved.replace r#""region":"# r#""fixed_target_covered":true,"region":"#) == some .reportRejected
#guard observedRefusal tiedRequest tiedRisk == some .reportRejected
#guard observedRefusal tiedObserved tiedObserved == some .requestRejected

#print axioms tied_original_conditional_risk
#print axioms full_original_conditional_risk
#print axioms tied_original_region
#print axioms full_original_region

end GeoLean.SplitConformalFixture
