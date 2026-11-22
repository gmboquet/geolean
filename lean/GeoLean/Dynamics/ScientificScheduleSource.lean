import GeoLean.Dynamics.ScientificSchedule
import GeoLean.Scientific.Measures

/-! Original document ingress for the scoped scientific schedule. -/
namespace GeoLean.Dynamics.ScientificSchedule.Source

open GeoLean.Wire
open GeoLean.General (SourceIndex)
open GeoLean.Statistics
open CoupledExchangeHistory (Channels Checkpoint StageKey)
open ModelRelationLimits (StaticAnswer StaticSystem)

inductive Selection where
  | temporal (schedule : ScheduledModel) (procedure : Procedure)
  | static (method : SourceIndex) (system : StaticSystem)

private def source? (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let bytes ← Fields.natural? 9223372036854775807 (← Fields.field? fields "bytes")
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes⟩

private def tagged? : Value → Option Value
  | .object fields => Fields.field? fields "kind"
  | _ => none

private def natural := Fields.natural? 65535

private def pair? {α : Type} (decode : Value → Option α) : Value → Option (Fin 2 → α)
  | .array [first, second] => do return ![← decode first, ← decode second]
  | _ => none

private def stageKey? (read : Value → Option ℚ) (value : Value) : Option StageKey := do
  let fields ← Fields.object? ["model", "exchange", "start", "finish"] value
  return ⟨← source? (← Fields.field? fields "model"), ← source? (← Fields.field? fields "exchange"),
    ← read (← Fields.field? fields "start"), ← read (← Fields.field? fields "finish")⟩

private def horizon? (read : Value → Option ℚ) (value : Value) : Option Horizon := do
  let fields ← Fields.object? ["clock", "initial", "opening", "closing", "stages", "maximum_stages"] value
  return ⟨← source? (← Fields.field? fields "clock"), ← source? (← Fields.field? fields "initial"),
    ← read (← Fields.field? fields "opening"), ← read (← Fields.field? fields "closing"),
    ← Fields.array? (stageKey? read) (← Fields.field? fields "stages"),
    ← natural (← Fields.field? fields "maximum_stages")⟩

private def staticSystem? (read : Value → Option ℚ) (value : Value) : Option StaticSystem := do
  let fields ← Fields.object? ["total", "difference", "fixed_left"] value
  let pinned ← match ← Fields.field? fields "fixed_left" with
    | .null => some none
    | fixed => some <$> read fixed
  return ⟨← read (← Fields.field? fields "total"), ← read (← Fields.field? fields "difference"), pinned⟩

private def signal? (value : Value) : Option Signal := do
  let fields ← Fields.object? ["observable", "unit", "chart"] value
  return ⟨← source? (← Fields.field? fields "observable"), ← source? (← Fields.field? fields "unit"),
    ← source? (← Fields.field? fields "chart")⟩

private def port? (value : Value) : Option Port := do
  let fields ← Fields.object? ["original", "signal"] value
  return ⟨← source? (← Fields.field? fields "original"), ← signal? (← Fields.field? fields "signal")⟩

private def component? (value : Value) : Option Component := do
  let fields ← Fields.object? ["model", "input", "output"] value
  return ⟨← source? (← Fields.field? fields "model"), ← port? (← Fields.field? fields "input"),
    ← port? (← Fields.field? fields "output")⟩

private def link? (value : Value) : Option Link := do
  let fields ← Fields.object? ["original", "sender", "receiver"] value
  return ⟨← source? (← Fields.field? fields "original"), ← port? (← Fields.field? fields "sender"),
    ← port? (← Fields.field? fields "receiver")⟩

private def plannedStage? (bits : ℕ) (value : Value) : Option PlannedStage := do
  let fields ← Fields.object? ["key", "components", "incoming", "operator"] value
  let key ← stageKey? (Fields.rational? bits) (← Fields.field? fields "key")
  let components ← pair? component? (← Fields.field? fields "components")
  let incoming ← pair? link? (← Fields.field? fields "incoming")
  return ⟨key, ⟨components, incoming⟩, ← decodeOperator bits (← Fields.field? fields "operator")⟩

private def work? (value : Value) : Option Work := do
  let fields ← Fields.object? ["draw_calls", "solver_steps"] value
  return ⟨← natural (← Fields.field? fields "draw_calls"), ← natural (← Fields.field? fields "solver_steps")⟩

private def attemptPlan? (value : Value) : Option AttemptPlan := do
  let fields ← Fields.object? ["procedure", "law", "slots", "maximum_attempts", "maximum_work"] value
  return ⟨← source? (← Fields.field? fields "procedure"), ← source? (← Fields.field? fields "law"),
    ← Fields.array? source? (← Fields.field? fields "slots"),
    ← natural (← Fields.field? fields "maximum_attempts"), ← work? (← Fields.field? fields "maximum_work")⟩

private def parameters? (read : Value → Option ℚ) (value : Value) : Option BernoulliReport.Parameters := do
  let fields ← Fields.object? ["count", "lower", "upper", "numerical", "radius"] value
  return ⟨← natural (← Fields.field? fields "count"), ← read (← Fields.field? fields "lower"),
    ← read (← Fields.field? fields "upper"), ← read (← Fields.field? fields "numerical"),
    ← read (← Fields.field? fields "radius")⟩

private def procedure? (read : Value → Option ℚ) (value : Value) : Option Procedure := do
  let fields ← Fields.object? ["plan", "component", "parameters"] value
  let .integer component ← Fields.field? fields "component" | none
  let port ← match component with
    | 0 => some (0 : Fin 2)
    | 1 => some (1 : Fin 2)
    | _ => none
  return ⟨← attemptPlan? (← Fields.field? fields "plan"), port,
    ← parameters? read (← Fields.field? fields "parameters")⟩

def decodeSelection (bits : ℕ) (value : Value) : Option Selection := do
  let read := Fields.rational? bits
  match ← tagged? value with
  | .string "temporal" =>
    let fields ← Fields.object? ["format", "kind", "method", "horizon", "initial_reference",
      "planned_stages", "maximum_error", "procedure"] value
    Fields.literal? "geolean-scientific-schedule-selection/1" (← Fields.field? fields "format")
    let method ← source? (← Fields.field? fields "method")
    let horizon ← horizon? read (← Fields.field? fields "horizon")
    let initial ← pair? read (← Fields.field? fields "initial_reference")
    let planned ← Fields.array? (plannedStage? bits) (← Fields.field? fields "planned_stages")
    let maximum ← pair? read (← Fields.field? fields "maximum_error")
    return .temporal ⟨method, horizon, initial, planned, maximum⟩
      (← procedure? read (← Fields.field? fields "procedure"))
  | .string "static" =>
    let fields ← Fields.object? ["format", "kind", "method", "system"] value
    Fields.literal? "geolean-scientific-schedule-selection/1" (← Fields.field? fields "format")
    return .static (← source? (← Fields.field? fields "method"))
      (← staticSystem? read (← Fields.field? fields "system"))
  | _ => none

theorem original_selection {bits : ℕ} {input : List UInt8} {limits : Limits} {selected : Selection}
    (decoded : Fields.decodeBytes (decodeSelection bits) input limits = some selected) :
    ∃ value, Grammar.ByteDocument input value ∧ Grammar.Admissible limits input value ∧
      decodeSelection bits value = some selected :=
  Fields.decodeBytes_sound decoded

inductive Report where
  | temporal (run : Submission)
  | static (method : SourceIndex) (system : StaticSystem) (result : StaticAnswer)

private def checkpoint? (read : Value → Option ℚ) (value : Value) : Option Checkpoint := do
  let fields ← Fields.object? ["reference", "candidate", "channels"] value
  let channels ← Fields.object? ["initial", "solver", "interface"] (← Fields.field? fields "channels")
  let errors : Channels := ⟨← pair? read (← Fields.field? channels "initial"),
    ← pair? read (← Fields.field? channels "solver"), ← pair? read (← Fields.field? channels "interface")⟩
  return ⟨← pair? read (← Fields.field? fields "reference"),
    ← pair? read (← Fields.field? fields "candidate"), errors⟩

private def observedStage? (read : Value → Option ℚ) (value : Value) : Option ObservedStage := do
  let fields ← Fields.object? ["key", "incoming", "received", "after"] value
  return ⟨← stageKey? read (← Fields.field? fields "key"), ← pair? source? (← Fields.field? fields "incoming"),
    ⟨← pair? read (← Fields.field? fields "received"), ← pair? read (← Fields.field? fields "after")⟩⟩

private def solverFailure? : Value → Option SolverFailure
  | .string "rejected" => some .rejected
  | .string "timed_out" => some .timedOut
  | .string "interrupted" => some .interrupted
  | _ => none

private def drawFailure? : Value → Option DrawFailure
  | .string "cancelled_before_draw" => some .cancelledBeforeDraw
  | .string "source_rejected" => some .sourceRejected
  | _ => none

private def outcome? (read : Value → Option ℚ) (value : Value) : Option AttemptOutcome := do
  match ← tagged? value with
  | .string "completed" =>
    let fields ← Fields.object? ["kind", "bit", "candidate", "error"] value
    let .bool bit ← Fields.field? fields "bit" | none
    return .completed bit (← read (← Fields.field? fields "candidate")) (← read (← Fields.field? fields "error"))
  | .string "solver_failed" =>
    let fields ← Fields.object? ["kind", "bit", "reason"] value
    let .bool bit ← Fields.field? fields "bit" | none
    return .solverFailed bit (← solverFailure? (← Fields.field? fields "reason"))
  | .string "draw_failed" =>
    let fields ← Fields.object? ["kind", "reason"] value
    return .drawFailed (← drawFailure? (← Fields.field? fields "reason"))
  | _ => none

private def attempt? (read : Value → Option ℚ) (value : Value) : Option Attempt := do
  let fields ← Fields.object? ["slot", "original", "outcome", "work"] value
  return ⟨← source? (← Fields.field? fields "slot"), ← source? (← Fields.field? fields "original"),
    ← outcome? read (← Fields.field? fields "outcome"), ← work? (← Fields.field? fields "work")⟩

private def attemptTrace? (read : Value → Option ℚ) (value : Value) : Option AttemptTrace := do
  let fields ← Fields.object? ["procedure", "law", "entries"] value
  return ⟨← source? (← Fields.field? fields "procedure"), ← source? (← Fields.field? fields "law"),
    ← Fields.array? (attempt? read) (← Fields.field? fields "entries")⟩

private def summary? (read : Value → Option ℚ) (value : Value) : Option Summary := do
  match ← tagged? value with
  | .string "incomplete" =>
    let _ ← Fields.object? ["kind"] value
    return .incomplete
  | .string "bounded" =>
    let fields ← Fields.object? ["kind", "lower", "upper"] value
    return .bounded (← read (← Fields.field? fields "lower")) (← read (← Fields.field? fields "upper"))
  | _ => none

private def staticResult? (read : Value → Option ℚ) (value : Value) : Option StaticAnswer := do
  match ← tagged? value with
  | .string "solution" =>
    let fields ← Fields.object? ["kind", "left", "right"] value
    return .solution (← read (← Fields.field? fields "left")) (← read (← Fields.field? fields "right"))
  | .string "infeasible" =>
    let _ ← Fields.object? ["kind"] value
    return .infeasible
  | _ => none

def decodeReport (bits : ℕ) (value : Value) : Option Report := do
  let read := Fields.rational? bits
  match ← tagged? value with
  | .string "temporal" =>
    let fields ← Fields.object? ["format", "kind", "method", "horizon", "initial_field",
      "observed_stages", "checkpoints", "attempts", "summary"] value
    Fields.literal? "geolean-scientific-schedule-report/1" (← Fields.field? fields "format")
    let method ← source? (← Fields.field? fields "method")
    let horizon ← horizon? read (← Fields.field? fields "horizon")
    let initial ← pair? read (← Fields.field? fields "initial_field")
    let observed ← Fields.array? (observedStage? read) (← Fields.field? fields "observed_stages")
    let points ← Fields.array? (checkpoint? read) (← Fields.field? fields "checkpoints")
    return .temporal ⟨⟨method, horizon, initial, observed, points⟩,
      ← attemptTrace? read (← Fields.field? fields "attempts"), ← summary? read (← Fields.field? fields "summary")⟩
  | .string "static" =>
    let fields ← Fields.object? ["format", "kind", "method", "system", "result"] value
    Fields.literal? "geolean-scientific-schedule-report/1" (← Fields.field? fields "format")
    return .static (← source? (← Fields.field? fields "method"))
      (← staticSystem? read (← Fields.field? fields "system"))
      (← staticResult? read (← Fields.field? fields "result"))
  | _ => none

inductive Evidence : Selection → Report → Type
  | temporal {schedule : ScheduledModel} {procedure : Procedure} {run : Submission}
      (checked : CheckedProcedure schedule procedure run) : Evidence (.temporal schedule procedure) (.temporal run)
  | static {method submittedMethod : SourceIndex} {system submittedSystem : StaticSystem} {result : StaticAnswer}
      (call : CheckedCall ⟨method, .static system⟩ ⟨submittedMethod, .static submittedSystem⟩)
      (answer_exact : result = system.answer) :
    Evidence (.static method system) (.static submittedMethod submittedSystem result)

inductive Failure where
  | selectionRejected
  | reportRejected
  | kindMismatch
  | temporal (reason : ProcedureFailure)
  | staticCall (reason : ScientificSchedule.Failure)
  | staticResult
  deriving DecidableEq, Repr

def check (selected : Selection) (report : Report) : Except Failure (Evidence selected report) :=
  match selected, report with
  | .temporal schedule procedure, .temporal run =>
    ((checkProcedure schedule procedure run).mapError .temporal).map Evidence.temporal
  | .static method system, .static submittedMethod submittedSystem result =>
    match checkCall ⟨method, .static system⟩ ⟨submittedMethod, .static submittedSystem⟩ with
    | .error failure => .error (.staticCall failure)
    | .ok call =>
      if equal : result = system.answer then .ok (.static call equal) else .error .staticResult
  | _, _ => .error .kindMismatch

theorem Evidence.static_result {method submittedMethod : SourceIndex} {system submittedSystem : StaticSystem}
    {result : StaticAnswer} (checked : Evidence (.static method system) (.static submittedMethod submittedSystem result)) :
    result.Sound system := by
  cases checked with
  | static _ answer => exact answer.symm ▸ system.answer_sound

structure CheckedOriginal (selectionBytes reportBytes : List UInt8) (limits : Limits) (bits : ℕ) where
  selected : Selection
  report : Report
  selected_original : Fields.decodeBytes (decodeSelection bits) selectionBytes limits = some selected
  report_original : Fields.decodeBytes (decodeReport bits) reportBytes limits = some report
  evidence : Evidence selected report

def replay (selectionBytes reportBytes : List UInt8) (limits : Limits) (bits : ℕ) :
    Except Failure (CheckedOriginal selectionBytes reportBytes limits bits) :=
  match selectionExact : Fields.decodeBytes (decodeSelection bits) selectionBytes limits with
  | none => .error .selectionRejected
  | some selected =>
    match reportExact : Fields.decodeBytes (decodeReport bits) reportBytes limits with
    | none => .error .reportRejected
    | some report =>
      (check selected report).map (fun checked => ⟨selected, report, selectionExact, reportExact, checked⟩)

theorem CheckedOriginal.original_documents {selectionBytes reportBytes : List UInt8} {limits : Limits} {bits : ℕ}
    (checked : CheckedOriginal selectionBytes reportBytes limits bits) :
    (∃ value, Grammar.ByteDocument selectionBytes value ∧ Grammar.Admissible limits selectionBytes value ∧
      decodeSelection bits value = some checked.selected) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodeReport bits value = some checked.report) :=
  ⟨original_selection checked.selected_original, Fields.decodeBytes_sound checked.report_original⟩

#print axioms original_selection
#print axioms Evidence.static_result
#print axioms CheckedOriginal.original_documents

end GeoLean.Dynamics.ScientificSchedule.Source
