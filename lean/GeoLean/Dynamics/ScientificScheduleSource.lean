import GeoLean.Dynamics.ScientificSchedule
import GeoLean.Scientific.Measures

/-! Original document ingress for the scoped scientific schedule. -/
namespace GeoLean.Dynamics.ScientificSchedule.Source

open GeoLean.Wire
open GeoLean.General (SourceIndex)
open GeoLean.Statistics
open CoupledExchangeHistory (StageKey State)
open ModelRelationLimits (StaticSystem)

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

#print axioms original_selection

end GeoLean.Dynamics.ScientificSchedule.Source
