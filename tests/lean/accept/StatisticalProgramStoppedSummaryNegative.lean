import GeoLeanExamples.StatisticalProgramTraces

namespace GeoLean.StatisticalProgramStoppedSummaryNegativeFixture

open GeoLean.Statistics.JointProxyInference (Band)
open GeoLean.Statistics.StatisticalProgram
open GeoLean.Statistics.StatisticalProgramReplay
open GeoLean.Wire
open GeoLeanExamples.StatisticalProgramTraces

private def requestText := include_str "../../fixtures/statistical_program/stopped-request.json"
private def traceText := include_str "../../fixtures/statistical_program/stopped-trace.json"
private def originalReportText := include_str "../../fixtures/statistical_program/stopped-report.json"
private def changedReportText :=
  include_str "../../fixtures/statistical_program/stopped-report-fixed-upper.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 12288}

private def refusal (report : String) : Option Failure :=
  match replay (raw requestText) (raw traceText) (raw report) limits with
  | .error reason => some reason
  | .ok _ => none

#guard refusal originalReportText == none
#guard refusal changedReportText == some .summaryMismatch

theorem stopped_trace_retains_pending_upper : stoppedTrace.weightedBand.upper = 79 / 80 := by
  decide +kernel

theorem fixed_upper_excludes_stopped_certificate {request trace report : List UInt8} {caps : Limits}
    (certificate : OriginalCertificate request trace report caps)
    (stopped : certificate.trace = stoppedTrace)
    (changed : certificate.report.band.upper = 77 / 80) : False := by
  have exactUpper := congrArg Band.upper certificate.band_exact
  rw [stopped, changed, stopped_trace_retains_pending_upper] at exactUpper
  norm_num at exactUpper

#print axioms stopped_trace_retains_pending_upper
#print axioms fixed_upper_excludes_stopped_certificate

end GeoLean.StatisticalProgramStoppedSummaryNegativeFixture
