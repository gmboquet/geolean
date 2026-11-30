import GeoLean.Coupling.TimeGeologyReceiverInput
import GeoLean.Statistics.ChronologyOriginals
import GeoLean.UQ.AffinePolygonMoments
import GeoLean.Wire.CanonicalValue
import GeoLean.Wire.ValueEquality

/-! Check both original chronology arms against their fit-only calibration
cells and event ages. Host-selected originals establish byte identity. Neither
withheld nor tuned inputs occur in the reduced replay. -/
namespace GeoLean.Coupling.TimeGeologyFitChronology

open GeoLean.Wire
open GeoLean.Coupling.TimeGeologyReceiverInput (Arms Original Plan Projection)

private abbrev Object := List (String × Value)
private abbrev Point := ℚ × ℚ
private abbrev Polygon := List Point

private def object? : Value → Option Object
  | .object fields => some fields
  | _ => none

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private structure Control where
  id : String
  pin : String
  role : String
  original : Value

private def control? (value : Value) : Option Control := do
  let fields ← Fields.object? ["id", "source", "role"] value
  let get := Fields.field? fields
  let role ← get "role" >>= text?
  guard (["fit", "withheld", "tuned"].contains role)
  return ⟨← get "id" >>= text?, ← get "source" >>= text?, role, value⟩

private structure Request where
  fields : Object
  model : String
  calibration : String
  controls : List Control
  events : List Value
  contrasts : List Value

private def readRequest (original : Original) : Option Request := do
  let fields ← Fields.object? ["format", "request_id", "model", "calibration", "controls", "events", "contrasts"] original.value
  let get := Fields.field? fields
  get "format" >>= Fields.literal? "scicert-joint-chronology-request/1"
  let controls ← get "controls" >>= Fields.array? control?
  guard (controls.length ≤ 64 ∧ (controls.map (·.pin)).Nodup ∧ (controls.map (·.id)).Nodup)
  guard (controls.any (fun control => control.role == "fit"))
  return ⟨fields, ← get "model" >>= text?, ← get "calibration" >>= text?, controls,
    ← get "events" >>= Fields.array? some, ← get "contrasts" >>= Fields.array? some⟩

private def byId (values : List Value) : Option Object := do
  guard (values.length ≤ 32)
  let rows ← values.mapM fun value => do
    let fields ← object? value
    return (← Fields.field? fields "id" >>= text?, value)
  guard ((rows.map Prod.fst).Nodup)
  return rows

private def sameRows (baseline changed : List Value) : Option Unit := do
  let a ← byId baseline
  let b ← byId changed
  guard (List.Perm (a.map Prod.fst) (b.map Prod.fst))
  for (id, value) in a do
    let peer ← b.lookup id
    guard (Canonical.valueEq (Canonical.normalize value) (Canonical.normalize peer))

private def requestWithFits (request : Request) : Value :=
  let fits := request.controls.filter (fun control => control.role == "fit")
  .object (request.fields.map fun (name, value) =>
    (name, if name == "controls" then .array (fits.map (·.original)) else value))

private def reconstruct (request : Request) (files : List Original) :
    Option GeoLean.Statistics.ChronologyOriginals.Reconstruction := do
  let fitPins := (request.controls.filter (fun control => control.role == "fit")).map (·.pin)
  let required := request.model :: request.calibration :: fitPins
  let originals := files.filter (fun file => required.contains file.pin)
  GeoLean.Statistics.ChronologyOriginals.reconstructValues (requestWithFits request)
    (originals.map (fun file => (file.pin, file.value))) [] none

/-- Reconstruct both selected chronology requests using only their common
fitted controls, with the original calibrated age-depth model of each arm. -/
def reconstructFitPair (selected : Arms String) (requests : Arms Original) (originals : List Original) :
    Option (Arms GeoLean.Statistics.ChronologyOriginals.Reconstruction) := do
  guard (requests.baseline.pin = selected.baseline ∧ requests.changed.pin = selected.changed)
  let baseline ← readRequest requests.baseline
  let changed ← readRequest requests.changed
  guard (baseline.calibration = changed.calibration ∧ baseline.model ≠ changed.model)
  let roles (request : Request) := request.controls.map fun control => (control.id, control.pin, control.role)
  guard (List.Perm (roles baseline) (roles changed))
  sameRows baseline.events changed.events
  sameRows baseline.contrasts changed.contrasts
  let nonFitPins := (baseline.controls.filter (fun control => control.role != "fit")).map (·.pin)
  let fitPins := (baseline.controls.filter (fun control => control.role == "fit")).map (·.pin)
  let required := baseline.model :: changed.model :: baseline.calibration :: fitPins
  guard (required.Nodup ∧ List.Perm (originals.map (·.pin)) required)
  guard (nonFitPins.all fun pin => !(required.contains pin ||
    [requests.baseline.pin, requests.changed.pin].contains pin))
  return ⟨← reconstruct baseline originals, ← reconstruct changed originals⟩

open GeoLean.Statistics.ChronologyAffineCells (Plane)
open GeoLean.UQ.AffinePolygonMoments (Form clip rectangle)

private def inequality (plane : Plane) : Form := ⟨plane.upper, -plane.calibration, -plane.deposition⟩

/-- The original reconstruction orders each rectangle before its fitted
controls. Use the same closed rational clip, retaining segments and points. -/
def fitPolygon (cell : GeoLean.Statistics.ChronologyOriginals.Cell) : Option Polygon := do
  let (_, xUpper) :: (_, xLower) :: (_, yUpper) :: (_, yLower) :: fitted := cell.fitRows | none
  let x := (-xLower.upper, xUpper.upper)
  let y := (-yLower.upper, yUpper.upper)
  let rows := fitted.map (fun (_, row) => inequality row)
  return rows.foldl clip (rectangle x y).eraseDups

private def event (name sectionId : String) (history : GeoLean.Statistics.ChronologyOriginals.History) : Option Point := do
  let row ← history.events.find? (fun row => row.location.name == name)
  guard (row.location.section = sectionId)
  return row.yearsBP

private def atDeposition (affine : Point) (point : Point) : ℚ := affine.1 + affine.2 * point.2

private def checksHistory (plan : Plan) (fit : GeoLean.Statistics.ChronologyOriginals.History)
    (reported : GeoLean.Coupling.TimeGeologyReceiverInput.History) : Option Unit := do
  let older ← event plan.older plan.sectionId fit
  let younger ← event plan.younger plan.sectionId fit
  let cells ← fit.cells.mapM fun cell => return (cell.index, ← fitPolygon cell)
  let surviving := cells.filter (fun (_, vertices) => !vertices.isEmpty)
  guard (surviving = reported.cells.map fun cell => (cell.index, cell.vertices.map (·.point)))
  for cell in reported.cells do
    for vertex in cell.vertices do
      let expectedOlder := atDeposition older vertex.point
      let expectedYounger := atDeposition younger vertex.point
      guard (vertex.older = expectedOlder ∧ vertex.younger = expectedYounger ∧
        vertex.duration = expectedOlder - expectedYounger)

private def checksProjection (plan : Plan) (fit : GeoLean.Statistics.ChronologyOriginals.Reconstruction)
    (reported : Projection) : Option Unit := do
  guard (reported.parameters = [fit.calibration, fit.deposition])
  guard (List.Perm (fit.histories.map (·.name)) (reported.histories.map (·.id)))
  for history in reported.histories do
    let recovered ← fit.histories.find? (fun row => row.name == history.id)
    checksHistory plan recovered history

/-- Compare every published receiver arm to the complete original fit support
and exactly reconstructed older and younger age at each retained vertex. -/
def replay (plan : Plan) (requests : Arms Original) (originals : List Original)
    (received : List (Bool × Arms Projection)) : Option Unit := do
  guard (!received.isEmpty)
  let fits ← reconstructFitPair plan.chronology requests originals
  for (_, arms) in received do
    checksProjection plan fits.baseline arms.baseline
    checksProjection plan fits.changed arms.changed

end GeoLean.Coupling.TimeGeologyFitChronology
