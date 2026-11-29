import GeoLean.RiverFormation.R03.MigrationPolyline
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Exact original chart and ordered projected centerline replay.
The host measures the original byte identities and authorizes access to the released survey. -/
namespace GeoLean.RiverFormation.R03.MigrationOriginals

open GeoLean.Wire GeoLean.Wire.Fields MigrationGate MigrationPolyline

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  chart : Original
  baseline : Original
  forecast : Original
  followup : Original

def Documents.all (documents : Documents) : List Original :=
  [documents.request, documents.chart, documents.baseline, documents.forecast, documents.followup]

def Documents.pins (documents : Documents) : List String := documents.all.map Original.measuredDigest

structure GateRow where
  id : String
  gate : Gate
  scale : ℚ
  maximumError : ℚ
  minimumImprovement : ℚ

structure Chart where
  reach : String
  crs : String
  gates : List GateRow

structure Placement where
  origins : List String
  lines : List (List Point)
  radii : List (String × Option ℚ)

structure Survey where
  placement : Placement
  first : Nat
  last : Nat
  available : Nat

structure Forecast where
  placement : Placement
  issue : Nat
  horizon : Nat

structure Prepared where
  chart : Chart
  baseline : Survey
  forecast : Forecast
  followup : Survey
  archive : String

private def require (p : Prop) [Decidable p] : Option Unit := if p then some () else none

private def same (fields : List (String × Value)) (key text : String) : Option Unit :=
  field? fields key >>= literal? text

private def identifier? : Value → Option String
  | .string value => do
    let first :: tail := value.toList | none
    require (tail.length < 128 ∧ (Graph.letter first || first.isDigit) = true ∧
      tail.all Graph.identifierTail = true)
    return value
  | _ => none

private def digest? : Value → Option String
  | .string value => if Graph.digestSyntax value then some value else none
  | _ => none

private def metricUTM? : Value → Option String
  | .string crs => do
    let 'E' :: 'P' :: 'S' :: 'G' :: ':' :: digits := crs.toList | none
    require (digits.length = 5)
    let code ← digits.foldlM (fun accumulated digit =>
      if digit.isDigit then some (10 * accumulated + (digit.toNat - '0'.toNat)) else none) (0 : Nat)
    require (26901 ≤ code ∧ code ≤ 26923 ∨ 32601 ≤ code ∧ code ≤ 32660 ∨ 32701 ≤ code ∧ code ≤ 32760)
    return crs
  | _ => none

private def point? (bits : Nat) : Value → Option Point
  | .array [x, y] => do return (← rational? bits x, ← rational? bits y)
  | _ => none

private def gate? (bits : Nat) (value : Value) : Option GateRow := do
  let fields ← object? ["id", "start_m", "end_m", "normalization_m", "maximum_normalized_error",
    "minimum_relative_improvement"] value
  let id ← field? fields "id" >>= identifier?
  let start ← field? fields "start_m" >>= point? bits
  let finish ← field? fields "end_m" >>= point? bits
  let gate : Gate := ⟨start, (finish.1 - start.1, finish.2 - start.2)⟩
  let scale ← field? fields "normalization_m" >>= rational? bits
  let maximumError ← field? fields "maximum_normalized_error" >>= rational? bits
  let minimumImprovement ← field? fields "minimum_relative_improvement" >>= rational? bits
  require (0 < gate.squaredLength ∧ 0 < scale ∧ 0 ≤ maximumError ∧ 0 < minimumImprovement ∧ minimumImprovement ≤ 1)
  return ⟨id, gate, scale, maximumError, minimumImprovement⟩

def chart? (bits : Nat) (value : Value) : Option Chart := do
  let fields ← object? ["format", "reach_id", "projected_crs", "time_epoch", "gates"] value
  same fields "format" "scicert-river-r03-migration-chart/1"
  same fields "time_epoch" "unix-s"
  let reach ← field? fields "reach_id" >>= identifier?
  let crs ← field? fields "projected_crs" >>= metricUTM?
  let gates ← field? fields "gates" >>= array? (gate? bits)
  require (0 < gates.length ∧ (gates.map GateRow.id).Nodup)
  return ⟨reach, crs, gates⟩

private def line? (bits : Nat) (value : Value) : Option (List Point) := do
  let points ← array? (point? bits) value
  require (2 ≤ points.length ∧ (∀ edge ∈ points.zip points.tail, edge.1 ≠ edge.2))
  return points

private def radius? (bits : Nat) : Value → Option (Option ℚ)
  | .null => some none
  | value => do
    let radius ← rational? bits value
    require (0 ≤ radius)
    return some radius

private def projectionKeys := ["chart_sha256", "origin_sha256s", "lines_m", "gate_station_radius_m"]

private def placement? (bits : Nat) (chartPin : String) (chart : Chart)
    (fields : List (String × Value)) : Option Placement := do
  same fields "chart_sha256" chartPin
  let origins ← field? fields "origin_sha256s" >>= array? digest?
  require (0 < origins.length ∧ origins.length ≤ 128 ∧ origins.Nodup)
  let lines ← field? fields "lines_m" >>= array? (line? bits)
  let ids := chart.gates.map GateRow.id
  let fields ← field? fields "gate_station_radius_m" >>= object? ids
  let radii ← ids.mapM fun id => do return (id, ← field? fields id >>= radius? bits)
  return ⟨origins, lines, radii⟩

private def timestamp? := natural? (2 ^ 63 - 1)

def survey? (bits : Nat) (chartPin : String) (chart : Chart) (value : Value) : Option Survey := do
  let fields ← object? (projectionKeys ++ ["format", "acquired_s", "available_s"]) value
  same fields "format" "scicert-river-r03-migration-survey/1"
  let placement ← placement? bits chartPin chart fields
  let .array [start, finish] ← field? fields "acquired_s" | none
  let first ← timestamp? start
  let last ← timestamp? finish
  let available ← field? fields "available_s" >>= timestamp?
  require (0 < first ∧ first ≤ last ∧ last ≤ available)
  return ⟨placement, first, last, available⟩

def forecast? (bits : Nat) (doc : Documents) (chart : Chart) (value : Value) : Option Forecast := do
  let fields ← object? (projectionKeys ++ ["format", "baseline_sha256", "issued_s", "horizon_s"]) value
  same fields "format" "scicert-river-r03-migration-forecast/1"
  same fields "baseline_sha256" doc.baseline.measuredDigest
  let placement ← placement? bits doc.chart.measuredDigest chart fields
  let issue ← field? fields "issued_s" >>= timestamp?
  let horizon ← field? fields "horizon_s" >>= timestamp?
  require (0 < issue ∧ issue < horizon)
  return ⟨placement, issue, horizon⟩

private def request? (doc : Documents) (value : Value) : Option (List String) := do
  let fields ← object? ["format", "chart", "baseline", "forecast", "followup", "reserved_origin_sha256s"] value
  same fields "format" "scicert-river-r03-migration-request/1"
  same fields "chart" doc.chart.measuredDigest
  same fields "baseline" doc.baseline.measuredDigest
  same fields "forecast" doc.forecast.measuredDigest
  same fields "followup" doc.followup.measuredDigest
  let reserved ← field? fields "reserved_origin_sha256s" >>= array? digest?
  require (0 < reserved.length ∧ reserved.length ≤ 128 ∧ (doc.pins ++ reserved).Nodup)
  return reserved

def reopen (doc : Documents) (expected : List String) (archive : String) (limits : Wire.Limits)
    (bits : Nat := 4096) : Option Prepared :=
  (require (doc.pins = expected ∧ doc.pins.all Graph.digestSyntax = true ∧
    (doc.all.map (·.bytes.length)).sum ≤ limits.bytes)).bind fun _ =>
  (decodeBytes (request? doc) doc.request.bytes limits).bind fun reserved =>
  (decodeBytes (chart? bits) doc.chart.bytes limits).bind fun chart =>
  (decodeBytes (survey? bits doc.chart.measuredDigest chart) doc.baseline.bytes limits).bind fun baseline =>
  (decodeBytes (forecast? bits doc chart) doc.forecast.bytes limits).bind fun forecast =>
  (require (baseline.available ≤ forecast.issue ∧
    (∀ source ∈ baseline.placement.origins ++ forecast.placement.origins,
      source ∉ reserved ∧ source ≠ doc.followup.measuredDigest ∧ source ≠ doc.request.measuredDigest))).bind fun _ =>
  (decodeBytes (survey? bits doc.chart.measuredDigest chart) doc.followup.bytes limits).bind fun followup =>
  (require (forecast.issue < followup.first ∧ followup.last ≤ forecast.horizon ∧
    List.Perm followup.placement.origins reserved ∧ archive ∈ reserved)).bind fun _ =>
  some ⟨chart, baseline, forecast, followup, archive⟩

structure GateSupport where
  id : String
  baseline : Option ℚ
  forecast : Option ℚ
  followup : Option ℚ
  deriving DecidableEq, Repr

def Prepared.support (prepared : Prepared) : List GateSupport :=
  prepared.chart.gates.map fun row =>
    ⟨row.id, stationFraction row.gate prepared.baseline.placement.lines,
      stationFraction row.gate prepared.forecast.placement.lines,
      stationFraction row.gate prepared.followup.placement.lines⟩

/-- The gate roster and all three geometries used in the scan are meanings of the selected original bytes. -/
theorem original_geometry {doc : Documents} {expected : List String} {archive : String}
    {limits : Wire.Limits} {bits : Nat} {prepared : Prepared}
    (accepted : reopen doc expected archive limits bits = some prepared) :
    (∃ value, Grammar.ByteDocument doc.chart.bytes value ∧ Grammar.Admissible limits doc.chart.bytes value ∧
      chart? bits value = some prepared.chart) ∧
    (∃ value, Grammar.ByteDocument doc.baseline.bytes value ∧ Grammar.Admissible limits doc.baseline.bytes value ∧
      survey? bits doc.chart.measuredDigest prepared.chart value = some prepared.baseline) ∧
    (∃ value, Grammar.ByteDocument doc.forecast.bytes value ∧ Grammar.Admissible limits doc.forecast.bytes value ∧
      forecast? bits doc prepared.chart value = some prepared.forecast) ∧
    (∃ value, Grammar.ByteDocument doc.followup.bytes value ∧ Grammar.Admissible limits doc.followup.bytes value ∧
      survey? bits doc.chart.measuredDigest prepared.chart value = some prepared.followup) := by
  simp only [reopen, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, _, _, chart, exactChart, _, exactBaseline, _, exactForecast, _, _, _, exactAfter, _, _, same⟩ := accepted
  cases same
  exact ⟨decodeBytes_sound exactChart, decodeBytes_sound exactBaseline, decodeBytes_sound exactForecast,
    decodeBytes_sound exactAfter⟩

end GeoLean.RiverFormation.R03.MigrationOriginals
