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
  factor : ℚ
  factorNonnegative : 0 ≤ factor
  slopeNonnegative : 0 ≤ cell.slope.lower
  thresholdPositive : 0 < threshold

def Target.rates (target : Target) (discharge : Band) : Band :=
  ⟨max 0 ((target.factor * target.cell.slope.lower) * discharge.lower - target.critical),
   max 0 ((target.factor * target.cell.slope.upper) * discharge.upper - target.critical)⟩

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
  ensure (0 ≤ critical)
  let factor := modelScale / cell.width
  if admitted : 0 ≤ factor ∧ 0 ≤ cell.slope.lower ∧ 0 < threshold then
    some ⟨cell, choice.2, critical, threshold, factor, admitted.1, admitted.2.1, admitted.2.2⟩ else none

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

def covers (start finish : ℚ) : List Segment → Bool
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

def sumCells {count : ℕ} (term : Fin count → ℚ) : ℚ := (List.ofFn term).sum

def Chart.weight (chart : Chart) (source target : Fin chart.cells.length) : ℚ :=
  ((chart.cells.get source).downstream.lookup (chart.cells.get target).name).getD 0

def Segment.supplied (segment : Segment) (chart : Chart) (cell : Fin chart.cells.length) : Band :=
  (segment.runoff[cell.val]?.getD .zero).scale (chart.cells.get cell).area

structure CheckedChart (chart : Chart) : Type where
  nonnegative : ∀ source target, 0 ≤ chart.weight source target
  later : ∀ source target, target.val ≤ source.val → chart.weight source target = 0
  rowBound : ∀ source, sumCells (chart.weight source) ≤ 1

def certifyChart (chart : Chart) : Option (CheckedChart chart) :=
  if nonnegative : ∀ source target, 0 ≤ chart.weight source target then
    if later : ∀ source target, target.val ≤ source.val → chart.weight source target = 0 then
      if bound : ∀ source, sumCells (chart.weight source) ≤ 1 then some ⟨nonnegative, later, bound⟩ else none
    else none
  else none

structure CheckedSegment (chart : Chart) (segment : Segment) where
  discharge : Fin chart.cells.length → Band
  exported : Band
  ordered : segment.window.lower < segment.window.upper
  sourceBounds : ∀ node, 0 ≤ (segment.supplied chart node).lower ∧
    (segment.supplied chart node).lower ≤ (segment.supplied chart node).upper
  lowerBalance : ∀ node, (discharge node).lower = (segment.supplied chart node).lower +
    sumCells (fun source => (discharge source).lower * chart.weight source node)
  upperBalance : ∀ node, (discharge node).upper = (segment.supplied chart node).upper +
    sumCells (fun source => (discharge source).upper * chart.weight source node)
  exportLower : exported.lower = sumCells (fun node => (segment.supplied chart node).lower)
  exportUpper : exported.upper = sumCells (fun node => (segment.supplied chart node).upper)

/-- Check the exact cell equations on the values produced by the chronological evaluator. -/
def certifySegment (chart : Chart) (segment : Segment) : Option (CheckedSegment chart segment) := do
  ensure (segment.runoff.length = chart.cells.length)
  let flow := (chart.cells.zip segment.runoff).foldl route ⟨[], .zero, .zero⟩
  let roster := flow.processed.reverse.toArray
  ensure (roster.size = chart.cells.length ∧ flow.supplied = flow.exported)
  let discharge := fun node : Fin chart.cells.length =>
    (roster[node.val]?.map FlowRow.discharge).getD .zero
  if valid : (segment.window.lower < segment.window.upper) ∧
      (∀ node, 0 ≤ (segment.supplied chart node).lower ∧
        (segment.supplied chart node).lower ≤ (segment.supplied chart node).upper) ∧
      (∀ node, (discharge node).lower = (segment.supplied chart node).lower +
        sumCells (fun source => (discharge source).lower * chart.weight source node)) ∧
      (∀ node, (discharge node).upper = (segment.supplied chart node).upper +
        sumCells (fun source => (discharge source).upper * chart.weight source node)) ∧
      flow.exported.lower = sumCells (fun node => (segment.supplied chart node).lower) ∧
      flow.exported.upper = sumCells (fun node => (segment.supplied chart node).upper) then
    some (by
      rcases valid with ⟨ordered, sourceBounds, lowerBalance, upperBalance, exportLower, exportUpper⟩
      exact ⟨discharge, flow.exported, ordered, sourceBounds, lowerBalance, upperBalance, exportLower, exportUpper⟩)
  else none

inductive CheckedWindows (chart : Chart) : List Segment → Type
  | nil : CheckedWindows chart []
  | cons {window rest} : CheckedSegment chart window → CheckedWindows chart rest → CheckedWindows chart (window :: rest)

def certifyWindows (chart : Chart) : (segments : List Segment) → Option (CheckedWindows chart segments)
  | [] => some .nil
  | window :: rest => do
    return .cons (← certifySegment chart window) (← certifyWindows chart rest)

def CheckedWindows.get {chart : Chart} : {segments : List Segment} → CheckedWindows chart segments →
    (index : Fin segments.length) → CheckedSegment chart (segments.get index)
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .cons current rest, index => Fin.cases current (fun next => get rest next) index

structure Prepared (inputs : Inputs) where
  chart : CheckedChart inputs.chart
  windows : CheckedWindows inputs.chart inputs.segments
  coverage : covers inputs.request.window.lower inputs.request.window.upper inputs.segments = true

def prepare (inputs : Inputs) : Option (Prepared inputs) :=
  if coverage : covers inputs.request.window.lower inputs.request.window.upper inputs.segments = true then do
    return ⟨← certifyChart inputs.chart, ← certifyWindows inputs.chart inputs.segments, coverage⟩
  else none

structure Clock where
  work : ℚ
  hit : Option ℚ

def Clock.advance (clock : Clock) (window : Band) (threshold rate : ℚ) : Clock :=
  let next := clock.work + rate * (window.upper - window.lower)
  let hit := if clock.hit.isNone && clock.work < threshold && threshold ≤ next then
    some (window.lower + (threshold - clock.work) / rate) else clock.hit
  ⟨next, hit⟩

structure TargetClock where
  low : Clock
  high : Clock

def TargetClock.zero : TargetClock := ⟨⟨0, none⟩, ⟨0, none⟩⟩

def TargetClock.advance (state : TargetClock) (target : Target) {chart : Chart} {segment : Segment}
    (flow : CheckedSegment chart segment) (node : Fin chart.cells.length) : TargetClock :=
  let rates := target.rates (flow.discharge node)
  ⟨state.low.advance segment.window target.threshold rates.lower,
   state.high.advance segment.window target.threshold rates.upper⟩

def TargetClock.result (state : TargetClock) (expected : Outcome) : TargetReport :=
  let outcome := if state.low.hit.isSome then Outcome.initiation
    else if state.high.hit.isNone then .noInitiation else .unresolved
  let decision := if outcome = .unresolved then Decision.unresolved
    else if outcome = expected then .within else .outside
  ⟨⟨state.low.work, state.high.work⟩, state.high.hit, state.low.hit, outcome, expected, decision⟩

def CheckedWindows.run {chart : Chart} (target : Target) (node : Fin chart.cells.length) :
    {segments : List Segment} → CheckedWindows chart segments → TargetClock → TargetClock
  | _, .nil, clock => clock
  | _, .cons flow rest, clock => run target node rest (clock.advance target flow node)

def CheckedWindows.exportVolume {chart : Chart} : {segments : List Segment} → CheckedWindows chart segments → Band
  | _, .nil => .zero
  | _, @CheckedWindows.cons _ segment _ flow rest =>
    (flow.exported.scale (segment.window.upper - segment.window.lower)).add rest.exportVolume

def Prepared.targetNode (chart : Chart) (target : Target) : Option (Fin chart.cells.length) :=
  (List.finRange chart.cells.length).find? (fun node => (chart.cells.get node).name == target.cell.name)

def Prepared.targetRow {inputs : Inputs} (prepared : Prepared inputs) (target : Target) :
    Option (String × TargetReport) :=
  (Prepared.targetNode inputs.chart target).map fun node =>
    (target.cell.name, (prepared.windows.run target node .zero).result target.expected)

def Prepared.result {inputs : Inputs} (prepared : Prepared inputs) : Option Report :=
  (inputs.targets.mapM prepared.targetRow).map fun targets =>
    let decision := if targets.any (fun row => row.2.decision == .outside) then Decision.outside
      else if targets.all (fun row => row.2.decision == .within) then .within else .unresolved
    ⟨inputs.chart.scope, inputs.request.window, prepared.windows.exportVolume, targets, decision⟩

def recompute (inputs : Inputs) : Option Report := (prepare inputs).bind Prepared.result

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

theorem Checked.preparedReplay {selected documents limits} (checked : Checked selected documents limits) :
    ∃ prepared : Prepared checked.inputs,
      prepare checked.inputs = some prepared ∧ prepared.result = some checked.report :=
  Option.bind_eq_some_iff.mp checked.calculationExact

end GeoLean.RiverFormation.R01.InitiationOriginals
