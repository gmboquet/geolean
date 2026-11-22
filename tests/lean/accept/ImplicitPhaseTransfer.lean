import GeoLean.General.ImplicitPhaseTransfer

namespace GeoLean.ImplicitPhaseTransferFixture
open GeoLean.General GeoLean.General.ImplicitPhaseTransfer

private def clock : SourceIndex := ⟨"registered-relative-clock", 13⟩
private def previous : SourceIndex := ⟨"pre-transfer-regime", 17⟩
private def fast : SourceIndex := ⟨"fast-transfer-regime", 19⟩
private def slow : SourceIndex := ⟨"slow-transfer-regime", 23⟩
private def startEvent : Switch := ⟨⟨"initial-event", 29⟩, clock, 0, previous, fast⟩
private def rateChange : Switch := ⟨⟨"rate-switch", 31⟩, clock, 1, fast, slow⟩
private def switches : List Switch := [startEvent, rateChange]

private def firstCandidate : Mass := ⟨101 / 100, 9999 / 100⟩
private def finalCandidate : Mass := ⟨51 / 100, 10049 / 100⟩

private def first : ScheduledStep :=
  ⟨⟨"first-original-step", 37⟩, clock, fast, ⟨⟨101, 0⟩, 0, 1, 100⟩, 101 / 100, switches⟩

private def second : ScheduledStep :=
  ⟨⟨"second-original-step", 41⟩, clock, slow, ⟨firstCandidate, 1, 2, 1⟩, 1 / 100, switches⟩

theorem consecutive_switch_steps_are_checked :
    (CheckedScheduledStep.check first first firstCandidate).isSome = true ∧
    (CheckedScheduledStep.check second second finalCandidate).isSome = true ∧
    first.step.finish = second.step.start ∧ second.step.before = firstCandidate := by
  decide +kernel

private def firstChecked : CheckedScheduledStep first first firstCandidate :=
  (CheckedScheduledStep.check first first firstCandidate).get consecutive_switch_steps_are_checked.1

private def secondChecked : CheckedScheduledStep second second finalCandidate :=
  (CheckedScheduledStep.check second second finalCandidate).get consecutive_switch_steps_are_checked.2.1

theorem stiff_step_has_exact_nonnegative_conservative_update :
    first.step.exact = ⟨1, 100⟩ ∧ first.step.exact.Nonnegative ∧ first.step.exact.total = 101 := by
  have eligible := firstChecked.candidate_checked.valid.1
  exact ⟨by decide +kernel, first.step.exact_nonnegative eligible,
    (first.step.exact_equation eligible).2.trans (by decide +kernel)⟩

theorem conservative_candidates_after_switch :
    firstCandidate.Nonnegative ∧ finalCandidate.Nonnegative ∧ finalCandidate.total = 101 := by
  have firstValid := firstChecked.candidate_checked.valid
  have secondValid := secondChecked.candidate_checked.valid
  exact ⟨firstValid.2.1, secondValid.2.1,
    secondValid.2.2.1.trans (firstValid.2.2.1.trans (by decide +kernel))⟩

theorem switched_second_step_propagates_first_error :
    |finalCandidate.donor - 1 / 2| ≤ 1 / 100 ∧
    |finalCandidate.recipient - 201 / 2| ≤ 1 / 100 := by
  have previousAdmitted := stiff_step_has_exact_nonnegative_conservative_update.2.1
  have sameTotal : first.step.exact.total = second.step.before.total := by decide +kernel
  have propagated := secondChecked.candidate_checked.propagated_phase_error first.step.exact
    previousAdmitted sameTotal
  have exactSecond : ({second.step with before := first.step.exact} : Step).exact = ⟨1 / 2, 201 / 2⟩ := by
    decide +kernel
  have radius : (second.tolerance + |second.step.before.donor - first.step.exact.donor|) /
      second.step.denominator = (1 / 100 : ℚ) := by decide +kernel
  simpa only [exactSecond, radius] using propagated

theorem understated_residual_refused :
    let tightened := {first with tolerance := 1}
    (CheckedScheduledStep.check tightened tightened firstCandidate).isNone = true := by
  decide +kernel

theorem nonconservative_candidate_refused :
    let wrong := {firstCandidate with recipient := firstCandidate.recipient + 1}
    (CheckedScheduledStep.check first first wrong).isNone = true := by
  decide +kernel

theorem negative_phase_refused_despite_conservation_and_residual :
    let zeroDonor := {first with step := {first.step with before := ⟨0, 1⟩}}
    let negative : Mass := ⟨-(1 / 100), 101 / 100⟩
    negative.total = zeroDonor.step.before.total ∧
      |zeroDonor.step.residual negative| ≤ zeroDonor.tolerance ∧
      (CheckedScheduledStep.check zeroDonor zeroDonor negative).isNone = true := by
  decide +kernel

theorem foreign_event_clock_refused :
    let altered := {first with switches := [startEvent, {rateChange with clock := ⟨"foreign-clock", 13⟩}]}
    (CheckedScheduledStep.check altered altered firstCandidate).isNone = true := by
  decide +kernel

theorem submitted_rate_cannot_replace_original :
    let altered := {first with step := {first.step with rate := 99}}
    (CheckedScheduledStep.check first altered firstCandidate).isNone = true := by
  decide +kernel

theorem reordered_switches_refused :
    let reversed := {first with switches := [rateChange, startEvent]}
    (CheckedScheduledStep.check reversed reversed firstCandidate).isNone = true := by
  decide +kernel

theorem wrong_final_regime_refused :
    let altered := {first with switches := [startEvent, {rateChange with priorRegime := previous}]}
    (CheckedScheduledStep.check altered altered firstCandidate).isNone = true := by
  decide +kernel

theorem interior_switch_refused :
    let altered := {first with switches := [startEvent, {rateChange with time := 1 / 2}]}
    (CheckedScheduledStep.check altered altered firstCandidate).isNone = true := by
  decide +kernel

#print axioms consecutive_switch_steps_are_checked
#print axioms stiff_step_has_exact_nonnegative_conservative_update
#print axioms conservative_candidates_after_switch
#print axioms switched_second_step_propagates_first_error
#print axioms understated_residual_refused
#print axioms nonconservative_candidate_refused
#print axioms negative_phase_refused_despite_conservation_and_residual
#print axioms foreign_event_clock_refused
#print axioms submitted_rate_cannot_replace_original
#print axioms reordered_switches_refused
#print axioms wrong_final_regime_refused
#print axioms interior_switch_refused

end GeoLean.ImplicitPhaseTransferFixture
