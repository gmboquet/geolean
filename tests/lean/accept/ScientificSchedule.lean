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

#print axioms independent_matrix_recurrence
#print axioms independent_retained_fallback_changes_interval
#print axioms independent_positive_risk_witness

end GeoLean.ScientificScheduleFixture
