import GeoLean.Statistics.FrontierClaim
import GeoLean.Dynamics.ScientificScheduleSource

/-! Exact static and temporal schedule references with separate error evidence. -/
namespace GeoLean.Statistics.FrontierSchedule

open GeoLean.General (SourceIndex)
open GeoLean.Dynamics.ScientificSchedule
open GeoLean.Dynamics.ScientificSchedule.Source
open GeoLean.Dynamics.ModelRelationLimits (StaticAnswer StaticSystem)
open GeoLean.Wire (Limits)
open FrontierClaim (NativeScope MethodOriginals Scope)

deriving instance DecidableEq for ScheduledModel, Procedure, Selection

def selectionScope : Selection → SourceIndex → Scope
  | .temporal scheduled procedure, candidate =>
    ⟨.temporalSchedule, candidate, scheduled.horizon.clock, procedure.plan.procedure⟩
  | .static method _, candidate => ⟨.staticSchedule, candidate, method, method⟩

def nativeScope {requestBytes reportBytes : List UInt8} {limits : Limits} {bits : ℕ}
    (checked : CheckedOriginal requestBytes reportBytes limits bits)
    (candidate : SourceIndex) (originals : MethodOriginals) : NativeScope :=
  ⟨selectionScope checked.selected candidate, originals, requestBytes, reportBytes⟩

variable {primaryRequest primaryReport referenceRequest referenceReport : List UInt8} {limits : Limits}
  {primaryBits referenceBits : ℕ}

structure Pair (review : FrontierClaim.Review)
    (primary : CheckedOriginal primaryRequest primaryReport limits primaryBits)
    (reference : CheckedOriginal referenceRequest referenceReport limits referenceBits)
    (primaryCandidate referenceCandidate : SourceIndex) (primaryOriginals referenceOriginals : MethodOriginals) :
    Prop where
  source : FrontierClaim.Bound review
    (nativeScope primary primaryCandidate primaryOriginals) (nativeScope reference referenceCandidate referenceOriginals)
  same_schedule : primary.selected = reference.selected

inductive Failure where
  | source (failure : FrontierClaim.Failure)
  | changedScheduleOrProcedure
  deriving DecidableEq, Repr

def bind (certificate : FrontierClaim.Certificate original limits)
    (primary : CheckedOriginal primaryRequest primaryReport limits primaryBits)
    (reference : CheckedOriginal referenceRequest referenceReport limits referenceBits)
    (primaryCandidate referenceCandidate : SourceIndex) (primaryOriginals referenceOriginals : MethodOriginals) :
    Except Failure {checked : FrontierClaim.Certificate original limits //
      Pair checked.review primary reference primaryCandidate referenceCandidate primaryOriginals referenceOriginals} := do
  let bound ← (certificate.bind (nativeScope primary primaryCandidate primaryOriginals)
    (nativeScope reference referenceCandidate referenceOriginals)).mapError .source
  if same : primary.selected = reference.selected then
    return ⟨bound.val, bound.property, same⟩
  else .error .changedScheduleOrProcedure

variable {review : FrontierClaim.Review}
  {primary : CheckedOriginal primaryRequest primaryReport limits primaryBits}
  {reference : CheckedOriginal referenceRequest referenceReport limits referenceBits}
  {primaryCandidate referenceCandidate : SourceIndex} {primaryOriginals referenceOriginals : MethodOriginals}

theorem Pair.reference_keeps_attempts_and_terminal_error
    (bound : Pair review primary reference primaryCandidate referenceCandidate primaryOriginals referenceOriginals)
    {schedule : ScheduledModel} {procedure : Procedure} {run : Submission}
    (selected : primary.selected = .temporal schedule procedure) (reported : reference.report = .temporal run) :
    run.attempts.law = procedure.plan.law ∧ run.attempts.attempts.length = procedure.plan.slots.length ∧
      run.attempts.work.Fits procedure.plan.maximumWork ∧
      ∃ terminal, run.coupled.reported.getLast? = some terminal ∧
        |terminal.candidate procedure.component - procedure.coefficient terminal| ≤
          terminal.channels.total procedure.component := by
  have originalSelection := bound.same_schedule.symm.trans selected
  have evidence : Evidence (.temporal schedule procedure) (.temporal run) := by
    rw [← originalSelection, ← reported]
    exact reference.evidence
  cases evidence with
  | temporal verified =>
    exact ⟨verified.attempts.trace_exact.2.1, verified.attempts.all_attempts_retained.1,
      verified.attempts.within_budget, verified.terminal, verified.terminal_exact, verified.selected_terminal_error⟩

theorem Pair.static_reference_respects_equations
    (bound : Pair review primary reference primaryCandidate referenceCandidate primaryOriginals referenceOriginals)
    {method referenceMethod : SourceIndex} {system submittedSystem : StaticSystem} {answer : StaticAnswer}
    (selected : primary.selected = .static method system)
    (reported : reference.report = .static referenceMethod submittedSystem answer) :
    answer.Sound system := by
  have originalSelection := bound.same_schedule.symm.trans selected
  have evidence : Evidence (.static method system) (.static referenceMethod submittedSystem answer) := by
    rw [← originalSelection, ← reported]
    exact reference.evidence
  exact evidence.static_result

#print axioms Pair.reference_keeps_attempts_and_terminal_error
#print axioms Pair.static_reference_respects_equations

end GeoLean.Statistics.FrontierSchedule
