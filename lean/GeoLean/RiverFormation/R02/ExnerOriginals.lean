import GeoLean.RiverFormation.R02.AxialExner
import GeoLean.RiverFormation.R02.AxialRemapMeasure
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Reconstruct the finite R02 report from the selected original SciCert documents.
The host measures the six original digests and independently selects their role order. -/

namespace GeoLean.RiverFormation.R02.ExnerOriginals

open GeoLean.Wire GeoLean.Wire.Fields
open AxialRemap AxialExner
open MeasureTheory
open scoped BigOperators

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  chart : Original
  opening : Original
  closing : Original
  flux : Original
  report : Original

def Documents.inputs (documents : Documents) : List Original :=
  [documents.request, documents.chart, documents.opening, documents.closing, documents.flux]

def Documents.pins (documents : Documents) : List String :=
  (documents.inputs ++ [documents.report]).map Original.measuredDigest

structure Limits where
  wire : Wire.Limits := {}
  inputBits : Nat := 4096
  resultBits : Nat := 262144

structure Frame where
  reachId : String
  coordinateFrame : String
  verticalDatum : String
  epoch : String
  deriving DecidableEq

structure Scope where
  frame : Frame
  bounds : Span
  width : ℚ
  deriving DecidableEq

structure RegisteredChart where
  grainNames : List String
  frame : Frame
  chart : Chart grainNames.length

def RegisteredChart.scope (registered : RegisteredChart) : Scope :=
  ⟨registered.frame, registered.chart.reach, registered.chart.width⟩

structure Prepared where
  registered : RegisteredChart
  opening : Inventory registered.chart
  closing : Inventory registered.chart
  event : Event opening closing

structure GrainReport where
  name : String
  cells : List (String × Balance)
  reach : Balance
  deriving DecidableEq

structure Report where
  scope : Scope
  window : Span
  grains : List GrainReport
  decision : Decision
  deriving DecidableEq

private def require (condition : Prop) [Decidable condition] : Option Unit :=
  if condition then some () else none

private def label? : Value → Option String
  | .string name => do
    let first ← name.toList.head?
    let last ← name.toList.getLast?
    require (name.length ≤ 128 ∧ first.isWhitespace = false ∧ last.isWhitespace = false)
    return name
  | _ => none

private def exact (fields : List (String × Value)) (name expected : String) : Option Unit :=
  field? fields name >>= literal? expected

private def band? (bits : Nat) : Value → Option Band
  | .array [first, last] => do
    let lower ← rational? bits first
    let upper ← rational? bits last
    if ordered : lower ≤ upper then some ⟨lower, upper, ordered⟩ else none
  | _ => none

private def span? (bits : Nat) (value : Value) : Option Span := do
  let band ← band? bits value
  if ordered : band.lower < band.upper then some ⟨band.lower, band.upper, ordered⟩ else none

private def readNamed {α : Type} (read : Value → Option α) (fields : List (String × Value)) :
    (keys : List String) → Option (Fin keys.length → α)
  | [] => some Fin.elim0
  | key :: rest => do
    let head ← field? fields key >>= read
    let tail ← readNamed read fields rest
    return Fin.cases head tail

private def keyed? {α : Type} (names : List String) (read : Value → Option α) (value : Value) :
    Option (Fin names.length → α) := do
  let fields ← object? names value
  readNamed read fields names

private def inventoryPins := ["chart_sha256", "opening_sha256", "closing_sha256"]
private def inputPins := inventoryPins ++ ["flux_sha256"]

private def pinnedInventories (documents : Documents) (fields : List (String × Value)) : Option Unit := do
  exact fields "chart_sha256" documents.chart.measuredDigest
  exact fields "opening_sha256" documents.opening.measuredDigest
  exact fields "closing_sha256" documents.closing.measuredDigest

private def pinnedInputs (documents : Documents) (fields : List (String × Value)) : Option Unit := do
  pinnedInventories documents fields
  exact fields "flux_sha256" documents.flux.measuredDigest

private def request? (documents : Documents) (value : Value) : Option Value := do
  let fields ← object? (["format", "tolerance_kg"] ++ inputPins) value
  exact fields "format" "scicert-river-r02-exner-request/1"
  pinnedInputs documents fields
  field? fields "tolerance_kg"

private def scopeFields := ["reach_id", "coordinate_frame", "vertical_datum", "time_epoch", "bounds_m", "width_m"]

private def readScope (bits : Nat) (fields : List (String × Value)) : Option Scope := do
  let reach ← field? fields "reach_id" >>= label?
  let coordinates ← field? fields "coordinate_frame" >>= label?
  let datum ← field? fields "vertical_datum" >>= label?
  let epoch ← field? fields "time_epoch" >>= label?
  let bounds ← field? fields "bounds_m" >>= span? bits
  let width ← field? fields "width_m" >>= rational? bits
  return ⟨⟨reach, coordinates, datum, epoch⟩, bounds, width⟩

private def chart? (bits : Nat) (value : Value) : Option RegisteredChart := do
  let fields ← object? (["format", "grain_density_kg_m3"] ++ scopeFields) value
  exact fields "format" "scicert-river-r02-axial-chart/1"
  let scope ← readScope bits fields
  let .object materials ← field? fields "grain_density_kg_m3" | none
  let names ← materials.mapM (fun entry => label? (.string entry.1))
  require (names ≠ [] ∧ names.Nodup)
  let density ← readNamed (rational? bits) materials names
  if positive : (0 < scope.width) ∧ (∀ grain, 0 < density grain) then
    return ⟨names, scope.frame, scope.bounds, scope.width, density, positive.1, positive.2⟩
  else none

private def cell? (bits : Nat) (registered : RegisteredChart) (value : Value) :
    Option (BedCell registered.grainNames.length) := do
  let fields ← object? ["id", "bounds_m", "thickness_m", "porosity", "solid_volume_fractions"] value
  let name ← field? fields "id" >>= label?
  let span ← field? fields "bounds_m" >>= span? bits
  let thickness ← field? fields "thickness_m" >>= rational? bits
  let porosity ← field? fields "porosity" >>= rational? bits
  let fractions ← field? fields "solid_volume_fractions" >>= keyed? registered.grainNames (rational? bits)
  if physical : 0 ≤ thickness ∧ 0 ≤ porosity ∧ porosity < 1 ∧
      (∀ grain, 0 ≤ fractions grain) ∧ (∑ grain, fractions grain) = 1 then
    return ⟨name, span, thickness, porosity, fractions, physical.1, physical.2.1,
      physical.2.2.1, physical.2.2.2.1, physical.2.2.2.2⟩
  else none

private def inventory? (bits : Nat) (chartPin : String) (registered : RegisteredChart) (value : Value) :
    Option (Inventory registered.chart) := do
  let fields ← object? ["format", "chart_sha256", "at_s", "cells"] value
  exact fields "format" "scicert-river-r02-bed-inventory/1"
  exact fields "chart_sha256" chartPin
  let time ← field? fields "at_s" >>= rational? bits
  let cells ← field? fields "cells" >>= array? (cell? bits registered)
  let covered ← Partition.check BedCell.span registered.chart.reach.lower registered.chart.reach.upper cells
  if unique : (cells.map BedCell.id).Nodup then some ⟨time, cells, unique, covered.down⟩ else none

private def face? (bits : Nat) (registered : RegisteredChart) (value : Value) :
    Option (Face registered.grainNames.length) := do
  let fields ← object? ["at_m", "downstream_kg"] value
  return ⟨← field? fields "at_m" >>= rational? bits,
    ← field? fields "downstream_kg" >>= keyed? registered.grainNames (band? bits)⟩

private def event? (bits : Nat) (documents : Documents) (registered : RegisteredChart)
    (opening closing : Inventory registered.chart) (requestTolerance value : Value) : Option (Event opening closing) := do
  let fields ← object? (["format", "window_s", "faces", "bed_sources"] ++ inventoryPins) value
  exact fields "format" "scicert-river-r02-integrated-flux/1"
  pinnedInventories documents fields
  let window ← field? fields "window_s" >>= span? bits
  require (window.lower = opening.time ∧ window.upper = closing.time)
  let first :: rest ← field? fields "faces" >>= array? (face? bits registered) | none
  let sourceFields ← field? fields "bed_sources" >>= object? (closing.cells.map BedCell.id)
  let sources ← closing.cells.mapM fun cell => do
    return (cell.id, ← field? sourceFields cell.id >>= keyed? registered.grainNames (band? bits))
  let ⟨last, path⟩ ← FluxPath.check closing.cells first rest sources
  let tolerance ← keyed? registered.grainNames (rational? bits) requestTolerance
  if bound : opening.time < closing.time ∧ first.position = registered.chart.reach.lower ∧
      last.position = registered.chart.reach.upper ∧ ∀ grain, 0 ≤ tolerance grain then
    return ⟨first, last, path, bound.1, bound.2.1, bound.2.2.1, tolerance, bound.2.2.2⟩
  else none

def reopen (documents : Documents) (limits : Limits) : Option Prepared :=
  (require (((documents.inputs ++ [documents.report]).map (·.bytes.length)).sum ≤ limits.wire.bytes)).bind fun _ =>
  (decodeBytes (request? documents) documents.request.bytes limits.wire).bind fun request =>
  (decodeBytes (chart? limits.inputBits) documents.chart.bytes limits.wire).bind fun registered =>
  let readInventory := inventory? limits.inputBits documents.chart.measuredDigest registered
  (decodeBytes readInventory documents.opening.bytes limits.wire).bind fun opening =>
  (decodeBytes readInventory documents.closing.bytes limits.wire).bind fun closing =>
  (decodeBytes (event? limits.inputBits documents registered opening closing request)
    documents.flux.bytes limits.wire).bind fun event =>
  some ⟨registered, opening, closing, event⟩

def Prepared.grainReport (prepared : Prepared) (grain : Fin prepared.registered.grainNames.length) : GrainReport :=
  ⟨prepared.registered.grainNames.get grain, prepared.event.cellBalances grain, prepared.event.reachBalance grain⟩

def Prepared.result (prepared : Prepared) : Report :=
  ⟨prepared.registered.scope, ⟨prepared.opening.time, prepared.closing.time, prepared.event.timeOrdered⟩,
    List.ofFn prepared.grainReport, prepared.event.decision⟩

private def decision? : Value → Option Decision
  | .string "WITHIN_TOLERANCE" => some .within
  | .string "OUTSIDE_TOLERANCE" => some .outside
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

private def balance? (bits : Nat) (value : Value) : Option Balance := do
  let fields ← object? ["opening_kg", "closing_kg", "net_inward_and_bed_source_kg", "residual_kg", "tolerance_kg", "decision"] value
  return ⟨← field? fields "opening_kg" >>= rational? bits, ← field? fields "closing_kg" >>= rational? bits,
    ← field? fields "net_inward_and_bed_source_kg" >>= band? bits, ← field? fields "residual_kg" >>= band? bits,
    ← field? fields "tolerance_kg" >>= rational? bits, ← field? fields "decision" >>= decision?⟩

private def report? (documents : Documents) (prepared : Prepared) (limits : Limits) (value : Value) : Option Report := do
  let closed := ["native_proof_established", "continuous_motion_error_established", "observation_origin_authenticated",
    "field_qualification_established"]
  let fields ← object? (["format", "status", "request_sha256", "originals", "scope", "window_s", "cells", "reach",
    "decision", "opening_remap_conservative"] ++ closed) value
  exact fields "format" "scicert-river-r02-exner-balance/1"
  exact fields "status" "CONDITIONAL_FINITE_EXNER_BALANCE"
  exact fields "request_sha256" documents.request.measuredDigest
  let pins ← field? fields "originals" >>= object? inputPins
  pinnedInputs documents pins
  let .bool true ← field? fields "opening_remap_conservative" | none
  require (closed.all (fun name => field? fields name == some (.bool false)) = true)
  let scope ← field? fields "scope" >>= object? scopeFields >>= readScope limits.inputBits
  let window ← field? fields "window_s" >>= span? limits.inputBits
  let grains := prepared.registered.grainNames
  let cells := prepared.closing.cells.map BedCell.id
  let rawCells ← field? fields "cells" >>= object? cells
  let readBalance := balance? limits.resultBits
  let namedCells ← cells.mapM fun name => do
    return (name, ← field? rawCells name >>= object? grains)
  let reach ← field? fields "reach" >>= object? grains
  let rows ← grains.mapM fun grain => do
    let cellRows ← namedCells.mapM fun (name, row) => do
      return (name, ← field? row grain >>= readBalance)
    return ⟨grain, cellRows, ← field? reach grain >>= readBalance⟩
  return ⟨scope, window, rows, ← field? fields "decision" >>= decision?⟩

structure Checked (selected : List String) (documents : Documents) (limits : Limits) where
  prepared : Prepared
  report : Report
  originalsExact : documents.pins = selected
  inputsExact : reopen documents limits = some prepared
  reportExact : decodeBytes (report? documents prepared limits) documents.report.bytes limits.wire = some report
  calculationExact : prepared.result = report

inductive Failure where
  | originalMismatch | inputsRejected | reportRejected | calculationMismatch
  deriving DecidableEq, Repr

def check (selected : List String) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  if originals : documents.pins = selected then
    if selected.Nodup ∧ selected.all Graph.digestSyntax = true then
      match inputExact : reopen documents limits with
      | none => .error .inputsRejected
      | some prepared =>
        match reportExact : decodeBytes (report? documents prepared limits) documents.report.bytes limits.wire with
        | none => .error .reportRejected
        | some report =>
          if calculationExact : prepared.result = report then
            .ok ⟨prepared, report, originals, inputExact, reportExact, calculationExact⟩
          else .error .calculationMismatch
    else .error .originalMismatch
  else .error .originalMismatch

theorem Checked.reportByteMeaning {selected documents limits} (checked : Checked selected documents limits) :
    ∃ value, Grammar.ByteDocument documents.report.bytes value ∧ Grammar.Admissible limits.wire documents.report.bytes value ∧
      report? documents checked.prepared limits value = some checked.report :=
  decodeBytes_sound checked.reportExact

theorem Checked.inputByteMeaning {selected documents limits} (checked : Checked selected documents limits) :
    ∀ original ∈ documents.inputs,
      ∃ value, Grammar.ByteDocument original.bytes value ∧ Grammar.Admissible limits.wire original.bytes value := by
  have accepted := checked.inputsExact
  simp only [reopen, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, request, requestExact, chart, chartExact, opening, openingExact, closing, closingExact,
    event, fluxExact, _⟩ := accepted
  obtain ⟨requestValue, requestBytes, requestLimits, _⟩ := decodeBytes_sound requestExact
  obtain ⟨chartValue, chartBytes, chartLimits, _⟩ := decodeBytes_sound chartExact
  obtain ⟨openingValue, openingBytes, openingLimits, _⟩ := decodeBytes_sound openingExact
  obtain ⟨closingValue, closingBytes, closingLimits, _⟩ := decodeBytes_sound closingExact
  obtain ⟨fluxValue, fluxBytes, fluxLimits, _⟩ := decodeBytes_sound fluxExact
  intro original member
  simp only [Documents.inputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact ⟨requestValue, requestBytes, requestLimits⟩
  · exact ⟨chartValue, chartBytes, chartLimits⟩
  · exact ⟨openingValue, openingBytes, openingLimits⟩
  · exact ⟨closingValue, closingBytes, closingLimits⟩
  · exact ⟨fluxValue, fluxBytes, fluxLimits⟩

theorem Checked.grainExact {selected documents limits} (checked : Checked selected documents limits)
    (grain : Fin checked.prepared.registered.grainNames.length) :
    checked.report.grains[grain.val]? = some (checked.prepared.grainReport grain) := by
  rw [← checked.calculationExact]
  simp [Prepared.result]

private theorem openingRows {grains : ℕ} (chart : Chart grains) (opening : Inventory chart) (grain : Fin grains)
    (tolerance : ℚ) {cells : List (BedCell grains)} {first last : Face grains} (path : FluxPath grains cells first last) :
    ((path.cellsFor chart opening grain tolerance).map fun row => (row.1, row.2.opening)) =
      cells.map (fun cell => (cell.id, opening.remapped chart cell.span grain)) := by
  induction path with
  | finish => rfl
  | step _ _ _ _ _ ih => simp only [FluxPath.cellsFor, List.map_cons, balance, ih]

/-- Opening mass in each original row is the receiver integral of the checked donor field. -/
theorem Checked.reportedOpeningSound {selected documents limits} (checked : Checked selected documents limits)
    (grain : Fin checked.prepared.registered.grainNames.length) :
    let prepared := checked.prepared
    ∃ row, checked.report.grains[grain.val]? = some row ∧
      (row.cells.map fun cell => (cell.1, (cell.2.opening : ℝ))) =
        (prepared.closing.cells.map fun cell =>
          (cell.id, ∫ x in cell.span.realSupport, prepared.opening.densityAt prepared.registered.chart grain x)) ∧
      (row.cells.map fun cell => cell.2.opening).sum = row.reach.opening := by
  let prepared := checked.prepared
  let chart := prepared.registered.chart
  let event := prepared.event
  let row := prepared.grainReport grain
  have rows := openingRows chart prepared.opening grain (event.tolerance grain) event.flux
  change (row.cells.map fun cell => (cell.1, cell.2.opening)) = _ at rows
  refine ⟨row, checked.grainExact grain, ?_, ?_⟩
  · calc
      (row.cells.map fun cell => (cell.1, (cell.2.opening : ℝ))) =
          (row.cells.map (fun cell => (cell.1, cell.2.opening))).map (fun cell => (cell.1, (cell.2 : ℝ))) := by
        simp only [List.map_map, Function.comp_def]
      _ = _ := by
        rw [rows]
        simp only [List.map_map, Function.comp_def, Inventory.remapped_integral]
        rfl
  · calc
      (row.cells.map fun cell => cell.2.opening).sum =
          ((row.cells.map fun cell => (cell.1, cell.2.opening)).map Prod.snd).sum := by
        simp only [List.map_map, Function.comp_def]
      _ = row.reach.opening := by
        rw [rows]
        simp only [List.map_map, Function.comp_def]
        exact prepared.opening.remap_conserves chart prepared.closing grain

theorem Checked.reportedGrainSound {selected documents limits} (checked : Checked selected documents limits)
    (grain : Fin checked.prepared.registered.grainNames.length)
    (faceValue : ℚ → Fin checked.prepared.registered.grainNames.length → ℝ)
    (bedValue : String → Fin checked.prepared.registered.grainNames.length → ℝ)
    (faces : checked.prepared.event.flux.faceAmounts faceValue)
    (sources : checked.prepared.event.flux.bedAmounts bedValue) :
    let event := checked.prepared.event
    let actual := event.flux.realResiduals checked.prepared.registered.chart checked.prepared.opening grain faceValue bedValue
    ∃ row, checked.report.grains[grain.val]? = some row ∧
      row.name = checked.prepared.registered.grainNames.get grain ∧
      List.Forall₂ (fun cell value => cell.2.residual.contains value) row.cells actual ∧
      row.reach.residual.contains actual.sum := by
  refine ⟨checked.prepared.grainReport grain, checked.grainExact grain, rfl, ?_, ?_⟩
  · exact checked.prepared.event.flux.locally_enclosed checked.prepared.registered.chart checked.prepared.opening
      grain (checked.prepared.event.tolerance grain) faces sources
  · exact checked.prepared.event.reach_enclosed grain faces sources

end GeoLean.RiverFormation.R02.ExnerOriginals
