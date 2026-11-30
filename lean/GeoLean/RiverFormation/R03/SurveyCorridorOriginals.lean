import GeoLean.RiverFormation.R03.RouteOriginals
import GeoLean.RiverFormation.R03.SurveyCorridor

/-! Exact finite edge classification on selected projected survey originals.
The host measures the supplied digests, derives the projection from the original
GeoPackage and authorizes the error and completeness premises. -/
namespace GeoLean.RiverFormation.R03.SurveyCorridorOriginals

open GeoLean.Wire GeoLean.Wire.Fields
open RouteOriginals (Documents Original digest? exact label? require scopeKeys scope?)
open SnapshotEnclosure (EdgeState)
open MigrationGate (Point)
open SurveyCorridor (expandedHull project projectedMargin)

private def wireLimits : Wire.Limits := ⟨4 * 1024 * 1024, 32, 96000, 8192⟩
private def rational := rational? 4096
private def coordinate? : Value → Option Point
  | .array [x, y] => do return (← rational x, ← rational y)
  | _ => none

private def utmMetres (datum : String) : Bool :=
  match datum.toList with
  | ['E', 'P', 'S', 'G', ':', '2', '6', '9', a, b] =>
      let zone := 10 * (a.toNat - '0'.toNat) + (b.toNat - '0'.toNat)
      decide ('0' ≤ a ∧ a ≤ '9' ∧ '0' ≤ b ∧ b ≤ '9' ∧ 1 ≤ zone ∧ zone ≤ 23)
  | ['E', 'P', 'S', 'G', ':', '3', '2', h, a, b] =>
      let zone := 10 * (a.toNat - '0'.toNat) + (b.toNat - '0'.toNat)
      decide ((h = '6' ∨ h = '7') ∧ '0' ≤ a ∧ a ≤ '9' ∧ '0' ≤ b ∧ b ≤ '9' ∧ 1 ≤ zone ∧ zone ≤ 60)
  | _ => false

private structure ChartEdge where
  id : String
  upstream : String
  downstream : String
  deriving DecidableEq

private def chartEdge? (value : Value) : Option ChartEdge := do
  let fields ← object? ["id", "upstream", "downstream"] value
  return ⟨← field? fields "id" >>= label?, ← field? fields "upstream" >>= label?,
    ← field? fields "downstream" >>= label?⟩

private def chart? (value : Value) : Option (String × List String) := do
  let fields ← object? (["format", "nodes", "outlet_nodes", "edges"] ++ scopeKeys) value
  exact fields "format" "scicert-river-r03-network-chart/1"
  let scope ← scope? fields
  require (utmMetres scope.horizontalDatum = true)
  let nodes ← field? fields "nodes" >>= array? label?
  let outlets ← field? fields "outlet_nodes" >>= array? label?
  let edges ← field? fields "edges" >>= array? chartEdge?
  let ids := edges.map ChartEdge.id
  require (3 ≤ nodes.length ∧ 2 ≤ outlets.length ∧ edges ≠ [] ∧
    nodes.Nodup ∧ outlets.Nodup ∧ ids.Nodup ∧ (∀ outlet ∈ outlets, outlet ∈ nodes) ∧
    (∀ edge ∈ edges, edge.upstream ∈ nodes ∧ edge.downstream ∈ nodes ∧
      edge.upstream ∉ outlets ∧ edge.upstream ≠ edge.downstream))
  return (scope.horizontalDatum, ids)

structure Corridor where
  id : String
  start : Point
  finish : Point
  width : ℚ

def Corridor.direction (corridor : Corridor) : Point :=
  (corridor.finish.1 - corridor.start.1, corridor.finish.2 - corridor.start.2)

def Corridor.stationLimit (corridor : Corridor) : ℚ :=
  corridor.direction.1 * corridor.direction.1 + corridor.direction.2 * corridor.direction.2

private def corridor? (value : Value) : Option Corridor := do
  let fields ← object? ["id", "upstream_m", "downstream_m", "max_abs_cross_m2"] value
  let corridor : Corridor := ⟨← field? fields "id" >>= label?, ← field? fields "upstream_m" >>= coordinate?,
    ← field? fields "downstream_m" >>= coordinate?, ← field? fields "max_abs_cross_m2" >>= rational⟩
  require (0 < corridor.stationLimit ∧ 0 < corridor.width)
  return corridor

private def distinctAxes : List Corridor → Bool
  | [] => true
  | first :: rest => rest.all (fun next => decide
        (¬ (first.start = next.start ∧ first.finish = next.finish) ∧
         ¬ (first.start = next.finish ∧ first.finish = next.start))) && distinctAxes rest

private def design? (chartPin crs : String) (roster : List String) (value : Value) : Option (List Corridor) := do
  let fields ← object? ["format", "chart_sha256", "projected_crs", "corridors"] value
  exact fields "format" "scicert-river-r03-survey-corridors/1"
  exact fields "chart_sha256" chartPin
  exact fields "projected_crs" crs
  let corridors ← field? fields "corridors" >>= array? corridor?
  require (corridors.map Corridor.id = roster ∧ distinctAxes corridors = true)
  return corridors

private structure Clock where
  start : String
  finish : String
  available : String
  deriving DecidableEq

private def chronology? (fields : List (String × Value)) : Option Clock := do
  let .array [.string start, .string finish] ← field? fields "acquired_s" | none
  let .string available ← field? fields "available_s" | none
  let a ← rational (.string start)
  let b ← rational (.string finish)
  let c ← rational (.string available)
  require (a ≤ b ∧ b ≤ c)
  return ⟨start, finish, available⟩

private structure Snapshot where
  survey : String
  registration : String
  clock : Clock
  states : List (String × EdgeState)

private def state? (value : Value) : Option (String × EdgeState) := do
  let fields ← object? ["id", "state"] value
  let id ← field? fields "id" >>= label?
  match ← field? fields "state" with
  | .string "PRESENT" => return (id, .present)
  | .string "ABSENT" => return (id, .absent)
  | .string "UNRESOLVED" => return (id, .unresolved)
  | _ => none

private def snapshot? (chartPin : String) (value : Value) : Option Snapshot := do
  let fields ← object? ["format", "chart_sha256", "survey_sha256", "survey_to_chart_sha256",
    "acquired_s", "available_s", "edge_states"] value
  exact fields "format" "scicert-river-r03-connectivity-snapshot/1"
  exact fields "chart_sha256" chartPin
  return ⟨← field? fields "survey_sha256" >>= digest?, ← field? fields "survey_to_chart_sha256" >>= digest?,
    ← chronology? fields, ← field? fields "edge_states" >>= array? state?⟩

structure Registration where
  projection : String
  radius : ℚ
  completed : List String
  emptyFeatures : List Int

private def feature? : Value → Option Int
  | .integer feature => if -(2^63 : Int) ≤ feature ∧ feature < 2^63 then some feature else none
  | _ => none

private def registration? (designPin : String) (snapshot : Snapshot) (roster : List String)
    (value : Value) : Option Registration := do
  let fields ← object? ["format", "survey_sha256", "survey_design_sha256", "layer", "coordinate_radius_m",
      "acquired_s", "available_s", "complete_edge_ids", "centerline_projection_sha256", "empty_feature_ids"] value
  exact fields "format" "scicert-river-r03-survey-corridor-registration/2"
  exact fields "survey_sha256" snapshot.survey
  exact fields "survey_design_sha256" designPin
  let .string layer ← field? fields "layer" | none
  require (0 < layer.length ∧ layer.length ≤ 256)
  let clocks ← chronology? fields
  require (clocks = snapshot.clock)
  let radius ← field? fields "coordinate_radius_m" >>= rational
  let complete ← field? fields "complete_edge_ids" >>= array? label?
  let empty ← field? fields "empty_feature_ids" >>= array? feature?
  require (0 ≤ radius ∧ complete.Pairwise (· < ·) ∧ (∀ edge ∈ complete, edge ∈ roster) ∧
    empty.length ≤ 24000 ∧ empty.Pairwise (· < ·))
  return ⟨← field? fields "centerline_projection_sha256" >>= digest?, radius, complete, empty⟩

private def projection? (surveyPin : String) (value : Value) : Option (List (List Point)) := do
  let fields ← object? ["format", "survey_sha256", "lines_m"] value
  exact fields "format" "scicert-river-r03-survey-centerline-projection/1"
  exact fields "survey_sha256" surveyPin
  let lines ← field? fields "lines_m" >>= array? (array? coordinate?)
  require ((∀ line ∈ lines, 2 ≤ line.length) ∧ (lines.map List.length).sum ≤ 24000)
  return lines

private structure Scan where
  previous : Option Point := none
  seenUpstream : Bool := false
  seenDownstream : Bool := false
  span : Bool := false
  upstreamPossible : Bool := false
  downstreamPossible : Bool := false

private def visit (width limit margin : ℚ) (scan : Scan) (point : Point) : Scan :=
  let inside := decide (|point.2| + margin < width)
  let seenUpstream := inside && (scan.seenUpstream || decide (point.1 + margin < 0))
  let seenDownstream := inside && (scan.seenDownstream || decide (limit < point.1 - margin))
  let (upstream, downstream) := match scan.previous with
    | none => (false, false)
    | some previous =>
      let across := expandedHull margin previous.2 point.2
      let along := expandedHull margin previous.1 point.1
      let mayIntersect := decide (across.1 ≤ width ∧ -width ≤ across.2)
      (mayIntersect && decide (along.1 ≤ 0 ∧ 0 ≤ along.2),
       mayIntersect && decide (along.1 ≤ limit ∧ limit ≤ along.2))
  ⟨some point, seenUpstream, seenDownstream, scan.span || (seenUpstream && seenDownstream),
    scan.upstreamPossible || upstream, scan.downstreamPossible || downstream⟩

/-- Three observations from the complete ordered projected roster; no span crosses between line parts. -/
def geometry (corridor : Corridor) (radius : ℚ) (lines : List (List Point)) : Bool × Bool × Bool :=
  let direction := corridor.direction
  let margin := projectedMargin direction radius
  lines.foldl (fun (span, upstream, downstream) line =>
    let result := line.foldl (fun scan point => visit corridor.width corridor.stationLimit margin scan
      (project corridor.start direction point)) {}
    (span || result.span, upstream || result.upstreamPossible, downstream || result.downstreamPossible))
    (false, false, false)

/-- Classification conditional on the supplied projection, error and complete-coverage registration. -/
def classify (registration : Registration) (lines : List (List Point)) (corridor : Corridor) : EdgeState :=
  let (span, upstream, downstream) := geometry corridor registration.radius lines
  let complete := !lines.isEmpty && registration.emptyFeatures.isEmpty && registration.completed.contains corridor.id
  if span then .present else if complete && !(upstream && downstream) then .absent else .unresolved

private def checkedSnapshot (documents : Documents) (designPin : String) (corridors : List Corridor)
    (snapshot : Snapshot) : Option (List (String × EdgeState)) := do
  let roots := [documents.chart.measuredDigest, designPin, snapshot.survey, snapshot.registration]
  require (roots.Nodup)
  let registration ← documents.original? snapshot.registration
  let registered ← decodeBytes (registration? designPin snapshot (corridors.map Corridor.id)) registration.bytes wireLimits
  require (registered.projection ∉ roots)
  let projection ← documents.original? registered.projection
  let lines ← decodeBytes (projection? snapshot.survey) projection.bytes wireLimits
  let expected := corridors.map (fun corridor => (corridor.id, classify registered lines corridor))
  require (expected = snapshot.states)
  return expected

/-- Recompute both exact signed state rosters from their selected registration and projection originals. -/
def reopen (documents : Documents) (designPin : String) :
    Option (List (String × EdgeState) × List (String × EdgeState)) := do
  require (documents.pins.Nodup ∧ Graph.digestSyntax documents.chart.measuredDigest ∧ Graph.digestSyntax designPin)
  let chartPin := documents.chart.measuredDigest
  let (crs, roster) ← decodeBytes chart? documents.chart.bytes wireLimits
  let design ← documents.original? designPin
  let corridors ← decodeBytes (design? chartPin crs roster) design.bytes wireLimits
  let before ← decodeBytes (snapshot? chartPin) documents.before.bytes wireLimits
  let after ← decodeBytes (snapshot? chartPin) documents.after.bytes wireLimits
  require (before.survey ≠ after.survey)
  let first ← checkedSnapshot documents designPin corridors before
  let second ← checkedSnapshot documents designPin corridors after
  return (first, second)

/-- The native wire guard used before the existing dated topology replay. -/
def check (documents : Documents) (designPin : String) : Bool := (reopen documents designPin).isSome

end GeoLean.RiverFormation.R03.SurveyCorridorOriginals
