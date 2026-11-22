import GeoLean.Dynamics.CoupledExchangeHistory
import GeoLean.Dynamics.ModelRelationLimits
import GeoLean.Statistics.BernoulliReport
import GeoLean.Wire.Fields
import Mathlib.Data.Matrix.Mul

/-! Exact admission boundaries for a scheduled coupled method and a static call. -/
namespace GeoLean.Dynamics.ScientificSchedule

open GeoLean.General (SourceIndex)
open CoupledExchangeHistory (Checkpoint ClockPath Observation StageKey State peer)
open ModelRelationLimits (StaticSystem StaticAnswer)
open GeoLean.Statistics

structure Horizon where
  clock : SourceIndex
  initial : SourceIndex
  opening : ℚ
  closing : ℚ
  stages : List StageKey
  maximumStages : ℕ
  deriving DecidableEq

def Horizon.Valid (horizon : Horizon) : Prop :=
  0 < horizon.stages.length ∧ horizon.stages.length ≤ horizon.maximumStages ∧
    ClockPath horizon.opening horizon.closing horizon.stages

instance (horizon : Horizon) : Decidable horizon.Valid := by
  unfold Horizon.Valid
  infer_instance

theorem Horizon.positive_duration {horizon : Horizon} (valid : horizon.Valid) :
    horizon.opening < horizon.closing := by
  obtain ⟨nonempty, _, ordered⟩ := valid
  cases stages : horizon.stages with
  | nil => simp [stages] at nonempty
  | cons stage tail =>
    rw [stages] at ordered
    obtain ⟨starts, advances, remaining⟩ := ordered
    have closes := ClockPath.ordered remaining
    exact starts ▸ advances.trans_le closes

inductive Mode where
  | temporal (horizon : Horizon)
  | static (system : StaticSystem)
  deriving DecidableEq

structure Call where
  method : SourceIndex
  mode : Mode
  deriving DecidableEq

def Call.Admitted (call : Call) : Prop :=
  match call.mode with
  | .temporal horizon => horizon.Valid
  | .static _ => True

instance (call : Call) : Decidable call.Admitted := by
  cases mode : call.mode <;> simp only [Call.Admitted, mode] <;> infer_instance

inductive Failure where
  | callMismatch
  | invalidHorizon
  deriving DecidableEq, Repr

structure CheckedCall (selected submitted : Call) : Type where
  exact_call : submitted = selected
  admitted : selected.Admitted

def checkCall (selected submitted : Call) : Except Failure (CheckedCall selected submitted) :=
  if equal : submitted = selected then
    if admitted : selected.Admitted then
      .ok ⟨equal, admitted⟩
    else .error .invalidHorizon
  else .error .callMismatch

theorem CheckedCall.temporal_scope {selected submitted : Call} {horizon : Horizon}
    (checked : CheckedCall selected submitted) (kind : selected.mode = .temporal horizon) :
    submitted.mode = .temporal horizon ∧
      ClockPath horizon.opening horizon.closing horizon.stages ∧ horizon.opening < horizon.closing := by
  have valid : horizon.Valid := by simpa only [Call.Admitted, kind] using checked.admitted
  exact ⟨checked.exact_call ▸ kind, valid.2.2, Horizon.positive_duration valid⟩

theorem CheckedCall.static_scope {selected submitted : Call} {system : StaticSystem}
    (checked : CheckedCall selected submitted) (kind : selected.mode = .static system) :
    submitted.mode = .static system ∧ system.answer.Sound system :=
  ⟨checked.exact_call ▸ kind, system.answer_sound⟩

structure Signal where
  observable : SourceIndex
  unit : SourceIndex
  chart : SourceIndex
  deriving DecidableEq

structure Port where
  original : SourceIndex
  signal : Signal
  deriving DecidableEq

structure Component where
  model : SourceIndex
  input : Port
  output : Port
  deriving DecidableEq

structure Link where
  original : SourceIndex
  sender : Port
  receiver : Port
  deriving DecidableEq

structure Links where
  components : Fin 2 → Component
  incoming : Fin 2 → Link
  deriving DecidableEq

def Links.Valid (links : Links) : Prop :=
  (links.components 0).model ≠ (links.components 1).model ∧
    (links.incoming 0).original ≠ (links.incoming 1).original ∧
    ∀ component : Fin 2,
      (links.components component).input.original ≠ (links.components component).output.original ∧
      (links.incoming component).sender = (links.components (peer component)).output ∧
      (links.incoming component).receiver = (links.components component).input ∧
      (links.incoming component).sender.signal = (links.incoming component).receiver.signal

instance (links : Links) : Decidable links.Valid := by
  unfold Links.Valid
  infer_instance

theorem Links.incoming_signal {links : Links} (valid : links.Valid) (component : Fin 2) :
    (links.components (peer component)).output.signal = (links.components component).input.signal := by
  obtain ⟨_, sender, receiver, signals⟩ := valid.2.2 component
  rwa [sender, receiver] at signals

structure Operator where
  coefficients : Matrix (Fin 2) (Fin 2) ℚ
  offset : State
  deriving DecidableEq

/-- The diagonal is persistence. Each other entry weights the selected input port. -/
def Operator.model (operator : Operator) : CoupledExchangeHistory.Model :=
  ⟨fun i => operator.coefficients i i, fun i => operator.coefficients i (peer i), operator.offset⟩

theorem Operator.affine_matrix_exact (operator : Operator) (state : State) :
    operator.model.exact state = operator.coefficients.mulVec state + operator.offset := by
  have firstPeer : peer (0 : Fin 2) = 1 := by decide
  have secondPeer : peer (1 : Fin 2) = 0 := by decide
  have casesTwo : ∀ component : Fin 2, component = 0 ∨ component = 1 := by decide
  funext component
  simp only [Operator.model, CoupledExchangeHistory.Model.exact, CoupledExchangeHistory.Model.update,
    Matrix.mulVec, dotProduct, Pi.add_apply, Fin.sum_univ_two]
  rcases casesTwo component with rfl | rfl
  · rw [firstPeer]
  · rw [secondPeer]
    ring

/-- Decode the two rows and the two-component offset in their original order. -/
def decodeOperator (bits : ℕ) (value : GeoLean.Wire.Value) : Option Operator := do
  let fields ← GeoLean.Wire.Fields.object? ["matrix", "offset"] value
  let .array [.array [firstLeft, firstRight], .array [secondLeft, secondRight]] ←
    GeoLean.Wire.Fields.field? fields "matrix" | none
  let .array [firstOffset, secondOffset] ← GeoLean.Wire.Fields.field? fields "offset" | none
  let read := GeoLean.Wire.Fields.rational? bits
  let row0 : State := ![← read firstLeft, ← read firstRight]
  let row1 : State := ![← read secondLeft, ← read secondRight]
  return ⟨![row0, row1], ![← read firstOffset, ← read secondOffset]⟩

structure PlannedStage where
  key : StageKey
  links : Links
  operator : Operator
  deriving DecidableEq

def PlannedStage.declaration (stage : PlannedStage) : CoupledExchangeHistory.Declaration :=
  ⟨stage.key, stage.operator.model⟩

def PlannedStage.originalLinks (stage : PlannedStage) : Fin 2 → SourceIndex :=
  fun i => (stage.links.incoming i).original

structure ObservedStage where
  key : StageKey
  originalLinks : Fin 2 → SourceIndex
  observation : Observation
  deriving DecidableEq

def ObservedStage.recorded (stage : ObservedStage) : CoupledExchangeHistory.RecordedStage :=
  ⟨stage.key, stage.observation⟩

structure ScheduledModel where
  method : SourceIndex
  horizon : Horizon
  initialReference : State
  planned : List PlannedStage
  maximumError : State

def ScheduledModel.call (schedule : ScheduledModel) : Call :=
  ⟨schedule.method, .temporal schedule.horizon⟩

def ScheduledModel.selection (schedule : ScheduledModel) : CoupledExchangeHistory.Selection :=
  ⟨schedule.horizon.clock, schedule.horizon.initial, schedule.initialReference,
    schedule.horizon.opening, schedule.horizon.closing, schedule.horizon.maximumStages,
    schedule.planned.map PlannedStage.declaration⟩

def ScheduledModel.PortsAndClock (schedule : ScheduledModel) : Prop :=
  schedule.planned.map PlannedStage.key = schedule.horizon.stages ∧
    ∀ stage ∈ schedule.planned, stage.links.Valid

instance (schedule : ScheduledModel) : Decidable schedule.PortsAndClock := by
  unfold ScheduledModel.PortsAndClock
  infer_instance

structure RecordedRun where
  method : SourceIndex
  horizon : Horizon
  initialField : State
  observed : List ObservedStage
  reported : List Checkpoint

def RecordedRun.call (run : RecordedRun) : Call := ⟨run.method, .temporal run.horizon⟩

def RecordedRun.originals (run : RecordedRun) : CoupledExchangeHistory.Originals :=
  ⟨run.horizon.clock, run.horizon.initial, run.initialField, run.observed.map ObservedStage.recorded⟩

def ScheduledModel.UsesLinks (schedule : ScheduledModel) (run : RecordedRun) : Prop :=
  run.observed.map ObservedStage.originalLinks = schedule.planned.map PlannedStage.originalLinks

instance (schedule : ScheduledModel) (run : RecordedRun) : Decidable (schedule.UsesLinks run) := by
  unfold ScheduledModel.UsesLinks
  infer_instance

inductive RunFailure where
  | call (reason : Failure)
  | modelPortsOrStages
  | observedLinks
  | coupled (reason : CoupledExchangeHistory.Failure)
  deriving DecidableEq, Repr

structure CheckedRun (schedule : ScheduledModel) (run : RecordedRun) where
  call : CheckedCall schedule.call run.call
  scope : schedule.PortsAndClock
  links : schedule.UsesLinks run
  trace : CoupledExchangeHistory.CheckedHistory schedule.selection run.originals schedule.maximumError run.reported

def checkRun (schedule : ScheduledModel) (run : RecordedRun) : Except RunFailure (CheckedRun schedule run) :=
  match checkCall schedule.call run.call with
  | .error failure => .error (.call failure)
  | .ok admitted =>
    if scope : schedule.PortsAndClock then
      if links : schedule.UsesLinks run then
        match CoupledExchangeHistory.check schedule.selection run.originals schedule.maximumError run.reported with
        | .error failure => .error (.coupled failure)
        | .ok trace => .ok ⟨admitted, scope, links, trace⟩
      else .error .observedLinks
    else .error .modelPortsOrStages

def ScheduledModel.reference (schedule : ScheduledModel) : List State :=
  schedule.planned.scanl (fun state stage => stage.operator.coefficients.mulVec state + stage.operator.offset)
    schedule.initialReference

private theorem reference_recursion (initial : State) (stages : List PlannedStage) :
    (stages.map (fun stage => stage.operator.model)).scanl (fun state model => model.exact state) initial =
    stages.scanl (fun state stage => stage.operator.coefficients.mulVec state + stage.operator.offset) initial := by
  induction stages generalizing initial with
  | nil => rfl
  | cons stage rest next =>
    rw [List.map_cons, List.scanl_cons, List.scanl_cons, Operator.affine_matrix_exact]
    simp only [next]

theorem CheckedRun.reference_exact {schedule : ScheduledModel} {run : RecordedRun}
    (checked : CheckedRun schedule run) : run.reported.map Checkpoint.reference = schedule.reference := by
  rw [checked.trace.claim_sound.1]
  simp only [ScheduledModel.selection, ScheduledModel.reference, List.map_map]
  exact reference_recursion schedule.initialReference schedule.planned

theorem CheckedRun.errors_enclosed {schedule : ScheduledModel} {run : RecordedRun}
    (checked : CheckedRun schedule run) :
    ∀ point ∈ run.reported, point.channels.Nonnegative ∧
      ∀ i, |point.candidate i - point.reference i| ≤ point.channels.total i ∧
        point.channels.total i ≤ schedule.maximumError i :=
  checked.trace.claim_sound.2

structure Work where
  drawCalls : ℕ
  solverSteps : ℕ
  deriving DecidableEq

def Work.Fits (observed limit : Work) : Prop :=
  observed.drawCalls ≤ limit.drawCalls ∧ observed.solverSteps ≤ limit.solverSteps

instance (observed limit : Work) : Decidable (observed.Fits limit) := by
  unfold Work.Fits
  infer_instance

inductive SolverFailure where
  | rejected
  | timedOut
  | interrupted
  deriving DecidableEq

inductive DrawFailure where
  | cancelledBeforeDraw
  | sourceRejected
  deriving DecidableEq

inductive AttemptOutcome where
  | completed (bit : Bool) (candidate error : ℚ)
  | solverFailed (bit : Bool) (reason : SolverFailure)
  | drawFailed (reason : DrawFailure)
  deriving DecidableEq

def AttemptOutcome.drawBit : AttemptOutcome → Option Bool
  | .completed bit .. | .solverFailed bit _ => some bit
  | .drawFailed _ => none

def AttemptOutcome.WorkConsistent (outcome : AttemptOutcome) (work : Work) : Prop :=
  match outcome with
  | .completed .. => work.drawCalls = 1 ∧ 0 < work.solverSteps
  | .solverFailed .. => work.drawCalls = 1
  | .drawFailed .cancelledBeforeDraw => work.drawCalls = 0 ∧ work.solverSteps = 0
  | .drawFailed .sourceRejected => work.drawCalls = 1 ∧ work.solverSteps = 0

instance (outcome : AttemptOutcome) (work : Work) : Decidable (outcome.WorkConsistent work) := by
  cases outcome with
  | drawFailed reason => cases reason <;> unfold AttemptOutcome.WorkConsistent <;> infer_instance
  | completed | solverFailed => unfold AttemptOutcome.WorkConsistent; infer_instance

structure Attempt where
  slot : SourceIndex
  original : SourceIndex
  outcome : AttemptOutcome
  work : Work
  deriving DecidableEq

structure AttemptPlan where
  procedure : SourceIndex
  law : SourceIndex
  slots : List SourceIndex
  maximumAttempts : ℕ
  maximumWork : Work
  deriving DecidableEq

def AttemptPlan.Valid (plan : AttemptPlan) : Prop :=
  0 < plan.slots.length ∧ plan.slots.length ≤ plan.maximumAttempts ∧ plan.slots.Nodup

instance (plan : AttemptPlan) : Decidable plan.Valid := by
  unfold AttemptPlan.Valid
  infer_instance

structure AttemptTrace where
  procedure : SourceIndex
  law : SourceIndex
  attempts : List Attempt

def AttemptTrace.work (trace : AttemptTrace) : Work :=
  ⟨(trace.attempts.map (·.work.drawCalls)).sum, (trace.attempts.map (·.work.solverSteps)).sum⟩

def AttemptTrace.Aligned (trace : AttemptTrace) (plan : AttemptPlan) : Prop :=
  trace.procedure = plan.procedure ∧ trace.law = plan.law ∧ trace.attempts.map Attempt.slot = plan.slots ∧
    (trace.attempts.map Attempt.original).Nodup

instance (trace : AttemptTrace) (plan : AttemptPlan) : Decidable (trace.Aligned plan) := by
  unfold AttemptTrace.Aligned
  infer_instance

def AttemptTrace.Consistent (trace : AttemptTrace) : Prop :=
  ∀ attempt ∈ trace.attempts, attempt.outcome.WorkConsistent attempt.work

instance (trace : AttemptTrace) : Decidable trace.Consistent := by
  unfold AttemptTrace.Consistent
  infer_instance

inductive AttemptRefusal where
  | invalidPlan
  | traceMismatch
  | workInconsistency
  | workLimit
  deriving DecidableEq, Repr

structure CheckedAttempts (plan : AttemptPlan) (trace : AttemptTrace) : Type where
  plan_valid : plan.Valid
  trace_exact : trace.Aligned plan
  consistent : trace.Consistent
  within_budget : trace.work.Fits plan.maximumWork

def checkAttempts (plan : AttemptPlan) (trace : AttemptTrace) :
    Except AttemptRefusal (CheckedAttempts plan trace) :=
  if valid : plan.Valid then
    if aligned : trace.Aligned plan then
      if consistent : trace.Consistent then
        if within : trace.work.Fits plan.maximumWork then
          .ok ⟨valid, aligned, consistent, within⟩
        else .error .workLimit
      else .error .workInconsistency
    else .error .traceMismatch
  else .error .invalidPlan

theorem CheckedAttempts.all_attempts_retained {plan : AttemptPlan} {trace : AttemptTrace}
    (checked : CheckedAttempts plan trace) :
    trace.attempts.length = plan.slots.length ∧ 0 < trace.attempts.length ∧
      trace.attempts.length ≤ plan.maximumAttempts := by
  have same : trace.attempts.length = plan.slots.length := by
    simpa only [List.length_map] using congrArg List.length checked.trace_exact.2.2.1
  exact ⟨same, same ▸ checked.plan_valid.1, same ▸ checked.plan_valid.2.1⟩

theorem CheckedAttempts.recorded_draw_charged {plan : AttemptPlan} {trace : AttemptTrace}
    (checked : CheckedAttempts plan trace) {attempt : Attempt} (included : attempt ∈ trace.attempts)
    (recorded : attempt.outcome.drawBit.isSome = true) : attempt.work.drawCalls = 1 := by
  have accounting := checked.consistent attempt included
  cases outcome : attempt.outcome <;>
    simp_all only [AttemptOutcome.WorkConsistent, AttemptOutcome.drawBit, Option.isSome_some,
      Option.isSome_none, Bool.false_eq_true]

structure Procedure where
  plan : AttemptPlan
  component : Fin 2
  parameters : BernoulliReport.Parameters

def Procedure.coefficient (procedure : Procedure) (point : Checkpoint) : ℚ :=
  point.reference procedure.component

def Procedure.MatchesOutcome (procedure : Procedure) (point : Checkpoint) : AttemptOutcome → Prop
  | .completed bit value radius =>
    value = cond bit (point.candidate procedure.component) 0 ∧
      radius = cond bit (point.channels.total procedure.component) 0
  | .solverFailed .. | .drawFailed _ => True

instance (procedure : Procedure) (point : Checkpoint) (outcome : AttemptOutcome) :
    Decidable (procedure.MatchesOutcome point outcome) := by
  cases outcome <;> unfold Procedure.MatchesOutcome <;> infer_instance

def Procedure.WellFormed (procedure : Procedure) (point : Checkpoint) (trace : AttemptTrace) : Prop :=
  procedure.parameters.count = procedure.plan.slots.length ∧
    procedure.parameters.lower < procedure.parameters.upper ∧
    procedure.parameters.lower ≤ 0 ∧ 0 ≤ procedure.parameters.upper ∧
    procedure.parameters.lower ≤ procedure.coefficient point ∧
    procedure.coefficient point ≤ procedure.parameters.upper ∧
    0 ≤ procedure.parameters.numerical ∧ 0 ≤ procedure.parameters.radius ∧
    ∀ attempt ∈ trace.attempts, procedure.MatchesOutcome point attempt.outcome

instance (procedure : Procedure) (point : Checkpoint) (trace : AttemptTrace) :
    Decidable (procedure.WellFormed point trace) := by
  unfold Procedure.WellFormed
  infer_instance

/-- Failed solves retain their actual draw and receive the whole proved support.
An unavailable original bit cannot enter the fixed-count report. -/
def AttemptOutcome.entry (parameters : BernoulliReport.Parameters) :
    AttemptOutcome → Option GeoLean.RecordedRun.Entry
  | .completed bit value radius =>
    some ⟨cond bit 1 0, bit, value, radius, false, max parameters.lower (value - radius),
      min parameters.upper (value + radius)⟩
  | .solverFailed bit _ =>
    some ⟨cond bit 1 0, bit, 0, 0, true, parameters.lower, parameters.upper⟩
  | .drawFailed _ => none

def AttemptTrace.drawReport (trace : AttemptTrace) (parameters : BernoulliReport.Parameters) :
    Option (List BernoulliReport.Draw) :=
  trace.attempts.zipIdx.mapM (fun (attempt, index) => do
    return ⟨index, ← attempt.outcome.entry parameters⟩)

inductive Summary where
  | incomplete
  | bounded (lower upper : ℚ)
  deriving DecidableEq

inductive StatisticalEvidence (procedure : Procedure) (point : Checkpoint) (observed : AttemptTrace) :
    Summary → Type
  | incomplete (missing : observed.drawReport procedure.parameters = none) :
    StatisticalEvidence procedure point observed .incomplete
  | bounded (draws : List BernoulliReport.Draw)
      (draws_exact : observed.drawReport procedure.parameters = some draws) {lower upper : ℚ}
      (conditions : BernoulliReport.Conditions (procedure.coefficient point) procedure.parameters
        ⟨true, draws, lower, upper⟩) : StatisticalEvidence procedure point observed (.bounded lower upper)

structure Submission where
  coupled : RecordedRun
  attempts : AttemptTrace
  summary : Summary

inductive ProcedureFailure where
  | run (reason : RunFailure)
  | attempts (reason : AttemptRefusal)
  | missingTerminalCheckpoint
  | procedureMismatch
  | incompleteSummaryMismatch
  | intervalMismatch
  deriving DecidableEq, Repr

structure CheckedProcedure (schedule : ScheduledModel) (procedure : Procedure) (original : Submission) where
  coupled : CheckedRun schedule original.coupled
  attempts : CheckedAttempts procedure.plan original.attempts
  terminal : Checkpoint
  terminal_exact : original.coupled.reported.getLast? = some terminal
  well_formed : procedure.WellFormed terminal original.attempts
  statistics : StatisticalEvidence procedure terminal original.attempts original.summary

def checkStatistics (procedure : Procedure) (point : Checkpoint) (trace : AttemptTrace) (reported : Summary) :
    Except ProcedureFailure (StatisticalEvidence procedure point trace reported) :=
  match exactDraws : trace.drawReport procedure.parameters with
  | none =>
    match reported with
    | .incomplete => .ok (.incomplete exactDraws)
    | .bounded .. => .error .incompleteSummaryMismatch
  | some draws =>
    match reported with
    | .incomplete => .error .incompleteSummaryMismatch
    | .bounded lower upper =>
      if valid : BernoulliReport.Conditions (procedure.coefficient point) procedure.parameters
          ⟨true, draws, lower, upper⟩ then
        .ok (.bounded draws exactDraws valid)
      else .error .intervalMismatch

def checkProcedure (schedule : ScheduledModel) (procedure : Procedure) (original : Submission) :
    Except ProcedureFailure (CheckedProcedure schedule procedure original) := do
  let coupled ← (checkRun schedule original.coupled).mapError .run
  let attempts ← (checkAttempts procedure.plan original.attempts).mapError .attempts
  match terminalExact : original.coupled.reported.getLast? with
  | none => .error .missingTerminalCheckpoint
  | some terminal =>
    if wellFormed : procedure.WellFormed terminal original.attempts then
      (checkStatistics procedure terminal original.attempts original.summary).map
        (fun statistics => ⟨coupled, attempts, terminal, terminalExact, wellFormed, statistics⟩)
    else .error .procedureMismatch

theorem StatisticalEvidence.bounded_report {procedure : Procedure} {point : Checkpoint}
    {observed : AttemptTrace} {lower upper : ℚ}
    (evidence : StatisticalEvidence procedure point observed (.bounded lower upper)) :
    ∃ draws : List BernoulliReport.Draw, observed.drawReport procedure.parameters = some draws ∧
      BernoulliReport.Conditions (procedure.coefficient point) procedure.parameters ⟨true, draws, lower, upper⟩ := by
  cases evidence with
  | bounded draws same conditions => exact ⟨draws, same, conditions⟩

theorem StatisticalEvidence.incomplete_draw_report {procedure : Procedure} {point : Checkpoint}
    {observed : AttemptTrace} (evidence : StatisticalEvidence procedure point observed .incomplete) :
    observed.drawReport procedure.parameters = none := by
  cases evidence with
  | incomplete missing => exact missing

theorem CheckedProcedure.selected_terminal_error {schedule : ScheduledModel} {procedure : Procedure}
    {original : Submission} (checked : CheckedProcedure schedule procedure original) :
    |checked.terminal.candidate procedure.component - procedure.coefficient checked.terminal| ≤
      checked.terminal.channels.total procedure.component := by
  have included := List.mem_of_getLast? checked.terminal_exact
  exact ((checked.coupled.errors_enclosed _ included).2 procedure.component).1

theorem CheckedProcedure.realized_interval {schedule : ScheduledModel} {procedure : Procedure}
    {original : Submission} (checked : CheckedProcedure schedule procedure original) {lower upper : ℚ}
    (reported : original.summary = .bounded lower upper) :
    ∃ draws : List BernoulliReport.Draw,
      original.attempts.drawReport procedure.parameters = some draws ∧
      draws.length = original.attempts.attempts.length ∧
      ∃ conditions : BernoulliReport.Conditions (procedure.coefficient checked.terminal) procedure.parameters
          ⟨true, draws, lower, upper⟩,
        let count := BernoulliReport.checked_count conditions
        let recorded := GeoLean.RecordedRun.trace (BernoulliReport.blocks draws) count
          (procedure.coefficient checked.terminal : ℝ) procedure.parameters.lower procedure.parameters.upper
          procedure.parameters.numerical (BernoulliReport.checked_entries conditions)
        let input := GeoLean.RecordedRun.observed (BernoulliReport.blocks draws) count
        GeoLean.Procedure.intervalLower recorded procedure.parameters.lower procedure.parameters.radius input =
          (lower : ℝ) ∧
        GeoLean.Procedure.intervalUpper recorded procedure.parameters.upper procedure.parameters.radius input =
          (upper : ℝ) := by
  have statistic : StatisticalEvidence procedure checked.terminal original.attempts (.bounded lower upper) :=
    reported ▸ checked.statistics
  obtain ⟨draws, projected, conditions⟩ := statistic.bounded_report
  have count : draws.length = procedure.parameters.count := by
    simpa only [List.length_map, List.length_range] using congrArg List.length conditions.2.2.1
  have retained := checked.attempts.all_attempts_retained.1
  exact ⟨draws, projected, count.trans (checked.well_formed.1.trans retained.symm),
    conditions, BernoulliReport.checked_interval conditions⟩

open MeasureTheory

/-- For complete recorded statistics, the repetition claim quantifies over
conforming executions under the specified Bernoulli law and radius premise. -/
theorem CheckedProcedure.conditional_coverage {schedule : ScheduledModel} {procedure : Procedure}
    {original : Submission} (checked : CheckedProcedure schedule procedure original) {lower upper : ℚ}
    (reported : original.summary = .bounded lower upper)
    (θ : GeoLean.Bernoulli.Parameter) {risk : ℝ} (positiveRisk : 0 < risk)
    (witness : 2 / risk ≤ Real.exp (2 * procedure.parameters.count * (procedure.parameters.radius : ℝ) ^ 2 /
      ((procedure.parameters.upper : ℝ) - (procedure.parameters.lower : ℝ)) ^ 2)) :
    let p := procedure.parameters
    let q := (procedure.coefficient checked.terminal : ℝ)
    ∀ trace : GeoLean.Procedure.Trace p.count q p.numerical,
      (GeoLean.Bernoulli.law p.count θ).real {ω | ¬
        (GeoLean.Procedure.intervalLower trace p.lower p.radius ω ≤ θ.val * q ∧
         θ.val * q ≤ GeoLean.Procedure.intervalUpper trace p.upper p.radius ω)} ≤ risk := by
  have statistic : StatisticalEvidence procedure checked.terminal original.attempts (.bounded lower upper) :=
    reported ▸ checked.statistics
  obtain ⟨_, _, conditions⟩ := statistic.bounded_report
  obtain ⟨_, count, _, lowerZero, upperZero, lowerQ, upperQ, _, radius, _⟩ := conditions
  have strictlyOrdered := checked.well_formed.2.1
  exact GeoLean.Procedure.mean_coverage _ count _ _ _ _ _ _
    (by exact_mod_cast strictlyOrdered) (by exact_mod_cast lowerZero) (by exact_mod_cast upperZero)
    (by exact_mod_cast lowerQ) (by exact_mod_cast upperQ) (by exact_mod_cast radius) positiveRisk witness θ

#print axioms Horizon.positive_duration
#print axioms CheckedCall.temporal_scope
#print axioms CheckedCall.static_scope
#print axioms Links.incoming_signal
#print axioms Operator.affine_matrix_exact
#print axioms CheckedRun.reference_exact
#print axioms CheckedRun.errors_enclosed
#print axioms CheckedAttempts.all_attempts_retained
#print axioms CheckedAttempts.recorded_draw_charged
#print axioms StatisticalEvidence.bounded_report
#print axioms StatisticalEvidence.incomplete_draw_report
#print axioms CheckedProcedure.selected_terminal_error
#print axioms CheckedProcedure.realized_interval
#print axioms CheckedProcedure.conditional_coverage

end GeoLean.Dynamics.ScientificSchedule
