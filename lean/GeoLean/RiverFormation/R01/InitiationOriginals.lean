import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Original-byte replay of the finite SciCert River R01 initiation procedure.
The host measures and selects the digests. This checker recomputes the conditional
report from the selected request, antecedent station chart, criterion and runoff. -/

namespace GeoLean.RiverFormation.R01.InitiationOriginals

open GeoLean.Wire GeoLean.Wire.Fields

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  chart : Original
  model : Original
  forcing : Original
  report : Original

def Documents.pins (documents : Documents) : List String :=
  [documents.request.measuredDigest, documents.chart.measuredDigest, documents.model.measuredDigest,
   documents.forcing.measuredDigest, documents.report.measuredDigest]

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Band.zero : Band := ⟨0, 0⟩

def Band.add (first second : Band) : Band := ⟨first.lower + second.lower, first.upper + second.upper⟩

def Band.scale (band : Band) (scale : ℚ) : Band := ⟨scale * band.lower, scale * band.upper⟩

structure Scope where
  catchment : String
  horizontalDatum : String
  verticalDatum : String
  epoch : String
  deriving DecidableEq, Repr

structure Cell where
  name : String
  area : ℚ
  width : ℚ
  slope : Band
  channelized : Bool
  downstream : List (String × ℚ)

structure Chart where
  scope : Scope
  acquired : ℚ
  available : ℚ
  cells : List Cell

inductive Outcome where
  | initiation | noInitiation | unresolved
  deriving DecidableEq, Repr

inductive Decision where
  | within | outside | unresolved
  deriving DecidableEq, Repr

structure Request where
  window : Band
  targets : List (String × Outcome)

structure Target where
  cell : Cell
  expected : Outcome
  critical : ℚ
  threshold : ℚ
  slopeFactor : Band

structure Segment where
  window : Band
  runoff : List Band

structure Inputs where
  request : Request
  chart : Chart
  targets : List Target
  segments : List Segment

structure TargetReport where
  finalWork : Band
  possible : Option ℚ
  guaranteed : Option ℚ
  outcome : Outcome
  expected : Outcome
  decision : Decision
  deriving DecidableEq, Repr

structure Report where
  scope : Scope
  window : Band
  exportVolume : Band
  targets : List (String × TargetReport)
  decision : Decision
  deriving DecidableEq, Repr

private def ensure (condition : Prop) [Decidable condition] : Option Unit :=
  if condition then some () else none

private def tag? : Value → Option String
  | .string name => do
    let first ← name.toList.head?
    let last ← name.toList.getLast?
    ensure (name.length ≤ 128 ∧ first.isWhitespace = false ∧ last.isWhitespace = false)
    return name
  | _ => none

private def outcome? : Value → Option Outcome
  | .string "INITIATION" => some .initiation
  | .string "NO_INITIATION" => some .noInitiation
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

private def decision? : Value → Option Decision
  | .string "WITHIN_TOLERANCE" => some .within
  | .string "OUTSIDE_TOLERANCE" => some .outside
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

private def band? (bits : Nat) : Value → Option Band
  | .array [first, last] => do
    let lower ← rational? bits first
    let upper ← rational? bits last
    ensure (lower ≤ upper)
    return ⟨lower, upper⟩
  | _ => none

private def relativeTime? : Value → Option (Option ℚ)
  | .null => some none
  | value => (rational? 262144 value).map some

private def record? {α : Type} (read : Value → Option α) : Value → Option (List (String × α))
  | .object fields => fields.mapM fun (key, value) => do
      let name ← tag? (.string key)
      return (name, ← read value)
  | _ => none

private def format? (fields : List (String × Value)) (format : String) : Option Unit :=
  field? fields "format" >>= literal? format

private def literalField (fields : List (String × Value)) (name expected : String) : Option Unit :=
  field? fields name >>= literal? expected

private def pinFields (fields : List (String × Value)) (documents : Documents) : Option Unit := do
  literalField fields "chart_sha256" documents.chart.measuredDigest
  literalField fields "model_sha256" documents.model.measuredDigest
  literalField fields "forcing_sha256" documents.forcing.measuredDigest

private def request? (documents : Documents) (value : Value) : Option Request := do
  let fields ← object? ["format", "chart_sha256", "model_sha256", "forcing_sha256", "window_s", "expected"] value
  format? fields "scicert-river-r01-initiation-request/1"
  pinFields fields documents
  let window ← field? fields "window_s" >>= band? 4096
  let targets ← field? fields "expected" >>= record? outcome?
  ensure (window.lower < window.upper ∧ targets ≠ [] ∧ targets.all (fun row => row.2 != .unresolved) = true)
  return ⟨window, targets⟩

private def scopeFields := ["catchment", "horizontal_datum", "vertical_datum", "time_epoch"]

private def readScope (fields : List (String × Value)) : Option Scope := do
  return ⟨← field? fields "catchment" >>= tag?, ← field? fields "horizontal_datum" >>= tag?,
    ← field? fields "vertical_datum" >>= tag?, ← field? fields "time_epoch" >>= tag?⟩

private def cell? (value : Value) : Option Cell := do
  let fields ← object? ["id", "area_m2", "effective_width_m", "slope", "channelized", "downstream_fractions"] value
  let name ← field? fields "id" >>= tag?
  let area ← field? fields "area_m2" >>= rational? 4096
  let width ← field? fields "effective_width_m" >>= rational? 4096
  let slope ← field? fields "slope" >>= band? 4096
  let .bool channelized ← field? fields "channelized" | none
  let downstream ← field? fields "downstream_fractions" >>= record? (rational? 4096)
  ensure (0 < area ∧ 0 < width ∧ 0 ≤ slope.lower ∧ (downstream.map Prod.snd).sum ≤ 1)
  return ⟨name, area, width, slope, channelized, downstream⟩

private def orderedEdges : List Cell → Bool
  | [] => true
  | cell :: remaining =>
    cell.downstream.all (fun (destination, weight) =>
      0 < weight && remaining.any (·.name == destination)) && orderedEdges remaining

private def chart? (request : Request) (value : Value) : Option Chart := do
  let fields ← object? (scopeFields ++ ["format", "acquired_s", "available_s", "cells"]) value
  format? fields "scicert-river-r01-antecedent-drainage/1"
  let scope ← readScope fields
  let acquired ← field? fields "acquired_s" >>= rational? 4096
  let available ← field? fields "available_s" >>= rational? 4096
  let cells ← field? fields "cells" >>= array? cell?
  ensure (acquired ≤ available ∧ available ≤ request.window.lower ∧ cells.isEmpty = false ∧
    (cells.map Cell.name).Nodup ∧ orderedEdges cells = true)
  return ⟨scope, acquired, available, cells⟩

private def target? (chart : Chart) (modelScale : ℚ) (fields : List (String × Value))
    (choice : String × Outcome) : Option Target := do
  let cell ← chart.cells.find? (·.name == choice.1)
  ensure (cell.channelized = false)
  let specification ← field? fields choice.1 >>= object? ["critical_power_w_m2", "trigger_work_j_m2"]
  let critical ← field? specification "critical_power_w_m2" >>= rational? 4096
  let threshold ← field? specification "trigger_work_j_m2" >>= rational? 4096
  ensure (0 ≤ critical ∧ 0 < threshold)
  return ⟨cell, choice.2, critical, threshold, cell.slope.scale (modelScale / cell.width)⟩

private def targets? (documents : Documents) (request : Request) (chart : Chart) (value : Value) : Option (List Target) := do
  let fields ← object? ["format", "chart_sha256", "water_density_kg_m3", "gravity_m_s2", "targets"] value
  format? fields "scicert-river-r01-stream-power-criterion/1"
  literalField fields "chart_sha256" documents.chart.measuredDigest
  let density ← field? fields "water_density_kg_m3" >>= rational? 4096
  let gravity ← field? fields "gravity_m_s2" >>= rational? 4096
  ensure (0 < density ∧ 0 < gravity)
  let targets ← field? fields "targets" >>= object? (request.targets.map Prod.fst)
  request.targets.mapM (target? chart (density * gravity) targets)

private def segment? (chart : Chart) (value : Value) : Option Segment := do
  let fields ← object? ["window_s", "local_runoff_m_s"] value
  let window ← field? fields "window_s" >>= band? 4096
  ensure (window.lower < window.upper)
  let named ← field? fields "local_runoff_m_s" >>= object? (chart.cells.map Cell.name)
  let rates ← chart.cells.mapM fun cell => do
    let band ← field? named cell.name >>= band? 4096
    ensure (0 ≤ band.lower)
    return band
  return ⟨window, rates⟩

private def covers (start finish : ℚ) : List Segment → Bool
  | [] => start == finish
  | segment :: rest => (segment.window.lower == start) && covers segment.window.upper finish rest

private def segments? (documents : Documents) (request : Request) (chart : Chart) (value : Value) : Option (List Segment) := do
  let fields ← object? ["format", "chart_sha256", "segments"] value
  format? fields "scicert-river-r01-runoff-enclosure/1"
  literalField fields "chart_sha256" documents.chart.measuredDigest
  let segments ← field? fields "segments" >>= array? (segment? chart)
  ensure (segments.isEmpty = false ∧ covers request.window.lower request.window.upper segments = true)
  return segments

def reopen (documents : Documents) (limits : Limits) : Option Inputs :=
  (ensure (documents.request.bytes.length + documents.chart.bytes.length + documents.model.bytes.length +
    documents.forcing.bytes.length ≤ limits.bytes)).bind fun _ =>
  (decodeBytes (request? documents) documents.request.bytes limits).bind fun request =>
  (decodeBytes (chart? request) documents.chart.bytes limits).bind fun chart =>
  (decodeBytes (targets? documents request chart) documents.model.bytes limits).bind fun targets =>
  (decodeBytes (segments? documents request chart) documents.forcing.bytes limits).bind fun segments =>
  some ⟨request, chart, targets, segments⟩

private structure FlowRow where
  cell : Cell
  discharge : Band

private structure Flow where
  processed : List FlowRow
  supplied : Band
  exported : Band

private def route (flow : Flow) (row : Cell × Band) : Flow :=
  let supplied := row.2.scale row.1.area
  let discharge := flow.processed.foldl (fun sum previous =>
    sum.add (previous.discharge.scale ((previous.cell.downstream.lookup row.1.name).getD 0))) supplied
  let exportFraction := 1 - (row.1.downstream.map Prod.snd).sum
  ⟨⟨row.1, discharge⟩ :: flow.processed, flow.supplied.add supplied,
    flow.exported.add (discharge.scale exportFraction)⟩

private structure Clock where
  work : ℚ
  hit : Option ℚ

private def Clock.advance (clock : Clock) (window : Band) (threshold rate : ℚ) : Clock :=
  let next := clock.work + rate * (window.upper - window.lower)
  let hit := if clock.hit.isNone && clock.work < threshold && threshold ≤ next then
    some (window.lower + (threshold - clock.work) / rate) else clock.hit
  ⟨next, hit⟩

private structure TargetState where
  target : Target
  low : Clock
  high : Clock

private def TargetState.advance (state : TargetState) (flow : Flow) (window : Band) : Option TargetState := do
  let row ← flow.processed.find? (·.cell.name == state.target.cell.name)
  let target := state.target
  let lower := max 0 (target.slopeFactor.lower * row.discharge.lower - target.critical)
  let upper := max 0 (target.slopeFactor.upper * row.discharge.upper - target.critical)
  return ⟨target, state.low.advance window target.threshold lower, state.high.advance window target.threshold upper⟩

private def TargetState.result (state : TargetState) : TargetReport :=
  let outcome := if state.low.hit.isSome then Outcome.initiation
    else if state.high.hit.isNone then .noInitiation else .unresolved
  let decision := if outcome = .unresolved then Decision.unresolved
    else if outcome = state.target.expected then .within else .outside
  ⟨⟨state.low.work, state.high.work⟩, state.high.hit, state.low.hit, outcome, state.target.expected, decision⟩

def recompute (inputs : Inputs) : Option Report := do
  let initial : List TargetState := inputs.targets.map (fun target => ⟨target, ⟨0, none⟩, ⟨0, none⟩⟩)
  let (volume, states) ← inputs.segments.foldlM (fun (volume, states) segment => do
    let flow := (inputs.chart.cells.zip segment.runoff).foldl route ⟨[], .zero, .zero⟩
    ensure (flow.supplied = flow.exported)
    let next ← states.mapM (fun state => state.advance flow segment.window)
    return (volume.add (flow.exported.scale (segment.window.upper - segment.window.lower)), next))
    (Band.zero, initial)
  let targets := states.map (fun state => (state.target.cell.name, state.result))
  let decision := if targets.any (fun row => row.2.decision == .outside) then Decision.outside
    else if targets.all (fun row => row.2.decision == .within) then .within else .unresolved
  return ⟨inputs.chart.scope, inputs.request.window, volume, targets, decision⟩

private def targetReport? (value : Value) : Option TargetReport := do
  let fields ← object? ["final_excess_work_j_m2", "trigger_time_lower_bound_s", "trigger_time_upper_bound_s",
    "outcome", "expected", "decision"] value
  return ⟨← field? fields "final_excess_work_j_m2" >>= band? 262144,
    ← field? fields "trigger_time_lower_bound_s" >>= relativeTime?,
    ← field? fields "trigger_time_upper_bound_s" >>= relativeTime?,
    ← field? fields "outcome" >>= outcome?, ← field? fields "expected" >>= outcome?,
    ← field? fields "decision" >>= decision?⟩

private def report? (documents : Documents) (request : Request) (value : Value) : Option Report := do
  let closed := ["native_proof_established", "physical_initiation_established", "field_reference_authenticated",
    "field_qualification_established"]
  let fields ← object? (["format", "status", "request_sha256", "originals", "scope", "window_s",
    "network_runoff_export_m3", "targets", "decision"] ++ closed) value
  format? fields "scicert-river-r01-initiation-comparison/1"
  literalField fields "status" "CONDITIONAL_FINITE_INITIATION_CRITERION"
  literalField fields "request_sha256" documents.request.measuredDigest
  let pins ← field? fields "originals" >>= object? ["chart_sha256", "model_sha256", "forcing_sha256"]
  pinFields pins documents
  ensure (closed.all (fun name => field? fields name == some (.bool false)) = true)
  let scope ← field? fields "scope" >>= object? scopeFields >>= readScope
  let window ← field? fields "window_s" >>= band? 4096
  let volume ← field? fields "network_runoff_export_m3" >>= band? 262144
  let reports ← field? fields "targets" >>= object? (request.targets.map Prod.fst)
  let targets ← request.targets.mapM fun (name, _) => do
    return (name, ← field? reports name >>= targetReport?)
  let decision ← field? fields "decision" >>= decision?
  return ⟨scope, window, volume, targets, decision⟩

structure Checked (selected : List String) (documents : Documents) (limits : Limits) where
  inputs : Inputs
  report : Report
  originalsExact : documents.pins = selected
  inputExact : reopen documents limits = some inputs
  reportExact : decodeBytes (report? documents inputs.request) documents.report.bytes limits = some report
  calculationExact : recompute inputs = some report

inductive Failure where
  | originalMismatch | inputsRejected | reportRejected | calculationMismatch
  deriving DecidableEq, Repr

def check (selected : List String) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  if originals : documents.pins = selected then
    if selected.Nodup ∧ selected.all Graph.digestSyntax = true then
      match inputExact : reopen documents limits with
      | none => .error .inputsRejected
      | some inputs =>
        match reportExact : decodeBytes (report? documents inputs.request) documents.report.bytes limits with
        | none => .error .reportRejected
        | some report =>
          if calculationExact : recompute inputs = some report then
            .ok ⟨inputs, report, originals, inputExact, reportExact, calculationExact⟩
          else .error .calculationMismatch
    else .error .originalMismatch
  else .error .originalMismatch

theorem Checked.reportByteMeaning {selected documents limits} (checked : Checked selected documents limits) :
    ∃ value, Grammar.ByteDocument documents.report.bytes value ∧ Grammar.Admissible limits documents.report.bytes value ∧
      report? documents checked.inputs.request value = some checked.report :=
  decodeBytes_sound checked.reportExact

theorem Checked.inputByteMeaning {selected documents limits} (checked : Checked selected documents limits) :
    ∀ original ∈ [documents.request, documents.chart, documents.model, documents.forcing],
      ∃ value, Grammar.ByteDocument original.bytes value ∧ Grammar.Admissible limits original.bytes value := by
  have accepted := checked.inputExact
  simp only [reopen, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, request, requestExact, chart, chartExact, targets, modelExact, segments, forcingExact, _⟩ := accepted
  obtain ⟨requestValue, requestBytes, requestLimits, _⟩ := decodeBytes_sound requestExact
  obtain ⟨chartValue, chartBytes, chartLimits, _⟩ := decodeBytes_sound chartExact
  obtain ⟨modelValue, modelBytes, modelLimits, _⟩ := decodeBytes_sound modelExact
  obtain ⟨forcingValue, forcingBytes, forcingLimits, _⟩ := decodeBytes_sound forcingExact
  intro original member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨requestValue, requestBytes, requestLimits⟩
  · exact ⟨chartValue, chartBytes, chartLimits⟩
  · exact ⟨modelValue, modelBytes, modelLimits⟩
  · exact ⟨forcingValue, forcingBytes, forcingLimits⟩

theorem Checked.recomputedOriginal {selected documents limits} (checked : Checked selected documents limits) :
    reopen documents limits >>= recompute = some checked.report := by
  rw [checked.inputExact]
  exact checked.calculationExact

end GeoLean.RiverFormation.R01.InitiationOriginals
