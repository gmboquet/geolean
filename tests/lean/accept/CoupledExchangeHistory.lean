import GeoLean.Dynamics.CoupledExchangeHistory

namespace GeoLean.CoupledExchangeHistoryFixture

open GeoLean.Dynamics.CoupledExchangeHistory
open GeoLean.General (SourceIndex)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def clock : SourceIndex := ⟨"selected-clock-0-1-2", 20⟩
private def initialSource : SourceIndex := ⟨"original-initial-candidate-field", 32⟩
private def key1 : StageKey := ⟨⟨"model-1", 7⟩, ⟨"first-consumption", 17⟩, 0, 1⟩
private def key2 : StageKey := ⟨⟨"model-2", 7⟩, ⟨"second-consumption", 18⟩, 1, 2⟩

private def model1 : Model := ⟨![1, 1 / 2], ![1 / 2, 1 / 2], ![0, 0]⟩
private def model2 : Model := ⟨![1 / 2, 1], ![2, -1 / 2], ![1, 0]⟩
private def firstExchange : Observation := ⟨![2, 3], ![4, 2]⟩
private def secondExchange : Observation := ⟨![2, 4], ![29 / 4, 0]⟩

private def selected : Selection := ⟨clock, initialSource, ![2, 1], 0, 2, 2,
  [⟨key1, model1⟩, ⟨key2, model2⟩]⟩
private def actual : Originals := ⟨clock, initialSource, ![3, 1],
  [⟨key1, firstExchange⟩, ⟨key2, secondExchange⟩]⟩

private def initial : Checkpoint := ⟨![2, 1], ![3, 1], ⟨![1, 0], ![0, 0], ![0, 0]⟩⟩
private def first : Checkpoint := ⟨![5 / 2, 3 / 2], ![4, 2],
  ⟨![1, 1 / 2], ![0, 0], ![1 / 2, 0]⟩⟩
private def terminal : Checkpoint := ⟨![21 / 4, 1 / 4], ![29 / 4, 0],
  ⟨![3 / 2, 1], ![1 / 4, 0], ![1 / 4, 1 / 4]⟩⟩
private def report : List Checkpoint := [initial, first, terminal]
private def maximum : State := ![2, 5 / 4]

private theorem exact_initial :
    Checkpoint.start selected.initialReference actual.initialField = initial := by
  simp only [Checkpoint.start, selected, actual, initial, Channels.start, Checkpoint.mk.injEq,
    Channels.mk.injEq, eq_self, true_and]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext i
    fin_cases i <;> decide +kernel

private theorem exact_first : initial.advance ⟨model1, firstExchange⟩ = first := by
  simp only [Checkpoint.advance, initial, first, firstExchange, Channels.advance, Checkpoint.mk.injEq,
    Channels.mk.injEq, eq_self, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    funext i
    fin_cases i <;> decide +kernel

private theorem exact_terminal : first.advance ⟨model2, secondExchange⟩ = terminal := by
  simp only [Checkpoint.advance, first, terminal, secondExchange, Channels.advance, Checkpoint.mk.injEq,
    Channels.mk.injEq, eq_self, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    funext i
    fin_cases i <;> decide +kernel

private theorem exact_trace : selected.trace actual = report := by
  change (_ :: _ :: _ :: []) = _
  simp only [exact_initial, exact_first, exact_terminal]
  rfl

theorem original_two_stage_report_accepted :
    (check selected actual maximum report).toOption.isSome = true := by
  have same : selected.Aligned actual := by decide +kernel
  have horizon : selected.AdmittedHorizon := by decide +kernel
  have clockPath : ClockPath selected.start selected.finish (selected.declarations.map Declaration.key) := by
    decide +kernel
  have cap : WithinBudget report maximum := by decide +kernel
  unfold check checkAlignment
  simp only [dif_pos same, dif_pos horizon, dif_pos clockPath, dif_pos exact_trace.symm, dif_pos cap]
  rfl

private def verified : CheckedHistory selected actual maximum report :=
  (check selected actual maximum report).toOption.get original_two_stage_report_accepted

theorem checked_trace_has_independent_reference :
    (selected.trace actual).map Checkpoint.reference = [![2, 1], ![5 / 2, 3 / 2], ![21 / 4, 1 / 4]] := by
  rw [← verified.original_trace]
  rfl

theorem stale_delivery_and_solver_defect_are_distinct :
    model1.residual actual.initialField firstExchange.received firstExchange.after 0 = 0 ∧
    model1.mismatch actual.initialField firstExchange.received 0 = 1 / 2 ∧
    model2.residual firstExchange.after secondExchange.received secondExchange.after 0 = 1 / 4 ∧
    model2.mismatch firstExchange.after secondExchange.received 0 = 0 := by
  decide +kernel

theorem amplified_interface_is_needed_for_actual_final_error :
    |terminal.candidate 0 - terminal.reference 0| = 2 ∧
    terminal.channels.initial 0 + terminal.channels.solver 0 = 7 / 4 ∧
    terminal.channels.interface 0 = 1 / 4 ∧ terminal.channels.interface 1 = 1 / 4 := by
  decide +kernel

theorem checked_terminal_error_respects_selected_cap (i : Fin 2) :
    |terminal.candidate i - terminal.reference i| ≤ maximum i := by
  have member : terminal ∈ report := by simp [report]
  have sound := (verified.claim_sound.2 terminal member).2 i
  exact sound.1.trans sound.2

#print axioms original_two_stage_report_accepted
#print axioms checked_trace_has_independent_reference
#print axioms stale_delivery_and_solver_defect_are_distinct
#print axioms amplified_interface_is_needed_for_actual_final_error
#print axioms checked_terminal_error_respects_selected_cap

end GeoLean.CoupledExchangeHistoryFixture
