import GeoLean.Dynamics.ScientificScheduleSource

namespace GeoLean.ScientificScheduleFixture

open GeoLean.Dynamics.ScientificSchedule
open GeoLean.Dynamics.ScientificSchedule.Source
open GeoLean.Dynamics.CoupledExchangeHistory (State)
open GeoLean.Dynamics.ModelRelationLimits (StaticAnswer)
open GeoLean.Wire

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def temporalSelection := include_str "../../fixtures/scientific_schedule/temporal-selection.json"
private def fallbackReport := include_str "../../fixtures/scientific_schedule/temporal-fallback-report.json"
private def incompleteReport := include_str "../../fixtures/scientific_schedule/temporal-incomplete-report.json"
private def feasibleSelection := include_str "../../fixtures/scientific_schedule/static-feasible-selection.json"
private def feasibleReport := include_str "../../fixtures/scientific_schedule/static-feasible-report.json"
private def infeasibleSelection := include_str "../../fixtures/scientific_schedule/static-infeasible-selection.json"
private def infeasibleReport := include_str "../../fixtures/scientific_schedule/static-infeasible-report.json"

private def limits : Limits := {bytes := 16384}
private def raw (document : String) := document.toUTF8.data.toList

private def temporalMatches (submitted : String) (summary : Summary) (work : Work) (last : AttemptOutcome) : Bool :=
  match replay (raw temporalSelection) (raw submitted) limits 256 with
  | .error _ => false
  | .ok replayed =>
    match replayed.report with
    | .temporal original =>
      match original.coupled.reported.getLast? with
      | none => false
      | some terminal =>
        decide (original.summary = summary ∧ original.attempts.work = work ∧
          original.attempts.attempts.length = 2 ∧ original.attempts.attempts.getLast?.map Attempt.outcome = some last ∧
          terminal.reference 0 = 5 / 16 ∧ terminal.candidate 0 = 1 / 4 ∧ terminal.channels.initial 0 = 0 ∧
          terminal.channels.solver 0 = 0 ∧ terminal.channels.interface 0 = 1 / 16)
    | .static .. => false

private def staticMatches (selected submitted : String) (report : StaticAnswer) : Bool :=
  match replay (raw selected) (raw submitted) limits 256 with
  | .ok original =>
    match original.report with
    | .static _ _ result => decide (result = report)
    | .temporal _ => false
  | .error _ => false

#guard temporalMatches fallbackReport (.bounded (-21 / 32) (45 / 32)) ⟨2, 3⟩ (.solverFailed false .timedOut)
#guard temporalMatches incompleteReport .incomplete ⟨1, 2⟩ (.drawFailed .cancelledBeforeDraw)
#guard staticMatches feasibleSelection feasibleReport (.solution (1 / 2) (1 / 2))
#guard staticMatches infeasibleSelection infeasibleReport .infeasible

private def expectedOperator : Operator :=
  ⟨![![1 / 2, 1 / 4], ![1 / 4, 1 / 2]], ![0, 0]⟩

theorem independent_matrix_recurrence :
    expectedOperator.model.exact (![1, 0] : State) = ![1 / 2, 1 / 4] ∧
      expectedOperator.model.exact (![1 / 2, 1 / 4] : State) = ![5 / 16, 1 / 4] ∧
      expectedOperator.model.update (![1 / 2, 1 / 4] : State) ![0, 1 / 2] = ![1 / 4, 1 / 4] := by
  decide +kernel

theorem independent_retained_fallback_changes_interval :
    ((3 / 16 + 0) / 2 - 3 / 4 : ℚ) = -21 / 32 ∧
      ((5 / 16 + 1) / 2 + 3 / 4 : ℚ) = 45 / 32 ∧
      (5 / 16 + 3 / 4 : ℚ) < 45 / 32 := by norm_num

theorem independent_positive_risk_witness :
    (2 / (2 / 3) : ℝ) ≤ Real.exp (2 * 2 * (3 / 4) ^ 2 / (1 - 0) ^ 2) := by
  have lower := Real.add_one_le_exp (9 / 4 : ℝ)
  calc
    _ ≤ (9 / 4 : ℝ) + 1 := by norm_num
    _ ≤ Real.exp (9 / 4 : ℝ) := lower
    _ = _ := by norm_num

private def refusal (selected submitted : String) : Option Source.Failure :=
  match replay (raw selected) (raw submitted) limits 256 with
  | .error failure => some failure
  | .ok _ => none

private def timedRefusal (submitted : String) : Option Source.Failure :=
  refusal temporalSelection submitted

#guard timedRefusal (fallbackReport.replace r#""horizon":"# r#""iteration_count":"#) == some .reportRejected
#guard refusal feasibleSelection (feasibleReport.replace r#""kind":"static","# r#""kind":"static","time":"0/1","#) ==
  some .reportRejected
#guard timedRefusal feasibleReport == some .kindMismatch
#guard refusal (temporalSelection.replace r#""start":"1/1""# r#""start":"3/2""#)
    (fallbackReport.replace r#""start":"1/1""# r#""start":"3/2""#) ==
  some (.temporal (.run (.call .invalidHorizon)))
#guard timedRefusal (fallbackReport.replace r#""closing":"2/1""# r#""closing":"3/1""#) ==
  some (.temporal (.run (.call .callMismatch)))
#guard timedRefusal (fallbackReport.replace
    "5a708f6fbda359d35a6d8a84b9fe692c8aa885194da624b037110f50512b8177"
    "0a708f6fbda359d35a6d8a84b9fe692c8aa885194da624b037110f50512b8177") ==
  some (.temporal (.run (.call .callMismatch)))
#guard refusal (temporalSelection.replace r#""matrix":[["1/2","1/4"],["1/4","1/2"]]"#
    r#""matrix":["1/2","1/4","1/4","1/2"]"#) fallbackReport == some .selectionRejected
#guard refusal (temporalSelection.replace
    r#""sender":{"original":{"bytes":48,"sha256":"sha256:4df50c96001c842a37a2b48b8626edea986b6ad54c81be6b153c8c704e38a2b4"}"#
    r#""sender":{"original":{"bytes":47,"sha256":"sha256:bcb1c7feb10c98d40a1007246b285331d1d302d02dd7f973779e457a889dd1b6"}"#)
    fallbackReport == some (.temporal (.run .modelPortsOrStages))
#guard timedRefusal (fallbackReport.replace
    "aa2d2d33620942f82ce205b2621e4fa1dc4d404ab3328dad8b0ce697dfb5b947"
    "0a2d2d33620942f82ce205b2621e4fa1dc4d404ab3328dad8b0ce697dfb5b947") ==
  some (.temporal (.run .observedLinks))
#guard timedRefusal (fallbackReport.replace r#""received":["0/1","1/2"]"# r#""received":["1/4","1/2"]"#) ==
  some (.temporal (.run (.coupled .reportMismatch)))
#guard timedRefusal (fallbackReport.replace r#""interface":["1/16","0/1"]"# r#""interface":["0/1","0/1"]"#) ==
  some (.temporal (.run (.coupled .reportMismatch)))

private def secondAttempt : String :=
  r#",{"original":{"bytes":67,"sha256":"sha256:4fdf9755388072dece1c68b511f26cadde2623d67edcfda7bc57fe472d1cea2e"},"# ++
  r#""outcome":{"bit":false,"kind":"solver_failed","reason":"timed_out"},"# ++
  r#""slot":{"bytes":69,"sha256":"sha256:4c1bef12beee543deb34302acd6350b7b2bf2012902dae197a27fcdd757bd729"},"# ++
  r#""work":{"draw_calls":1,"solver_steps":1}}"#

#guard timedRefusal (fallbackReport.replace secondAttempt "") == some (.temporal (.attempts .traceMismatch))
#guard timedRefusal (fallbackReport.replace r#""solver_steps":1"# r#""solver_steps":2"#) ==
  some (.temporal (.attempts .workLimit))
#guard timedRefusal (fallbackReport.replace r#""draw_calls":1"# r#""draw_calls":0"#) ==
  some (.temporal (.attempts .workInconsistency))
#guard timedRefusal (fallbackReport.replace
    "c3089714c4ca6bfa0f3a3e7266ba5f4682219ff6201d41604bf1d802f78b5fdd"
    "03089714c4ca6bfa0f3a3e7266ba5f4682219ff6201d41604bf1d802f78b5fdd") ==
  some (.temporal (.attempts .traceMismatch))
#guard timedRefusal (fallbackReport.replace r#""candidate":"1/4""# r#""candidate":"5/16""#) ==
  some (.temporal .procedureMismatch)
#guard refusal (temporalSelection.replace r#""count":2"# r#""count":1"#) fallbackReport ==
  some (.temporal .procedureMismatch)
#guard timedRefusal (incompleteReport.replace r#""summary":{"kind":"incomplete"}"#
    r#""summary":{"kind":"bounded","lower":"-21/32","upper":"45/32"}"#) ==
  some (.temporal .incompleteSummaryMismatch)
#guard timedRefusal (fallbackReport.replace r#""bit":false,"kind":"solver_failed","reason":"timed_out""#
    r#""bit":false,"kind":"completed","candidate":"0/1","error":"0/1""#) == some (.temporal .intervalMismatch)
#guard timedRefusal (fallbackReport.replace r#""kind":"completed""# r#""kind":"completed","unregistered_effect":true"#) ==
  some .reportRejected
#guard refusal feasibleSelection (feasibleReport.replace r#""kind":"solution","left":"1/2","right":"1/2""#
    r#""kind":"infeasible""#) == some .staticResult

#print axioms independent_matrix_recurrence
#print axioms independent_retained_fallback_changes_interval
#print axioms independent_positive_risk_witness

end GeoLean.ScientificScheduleFixture
