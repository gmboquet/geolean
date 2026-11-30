import GeoLean.Coupling.SourceReservoirOriginalCharge
import GeoLean.Coupling.TimeGeologyFitChronology

/-! Recover the five registered Source-to-Reservoir events and their common
fit cells from the selected original age-depth models and calibration. The
same dated coordinates carry into the finite charge and receiver originals. -/
namespace GeoLean.Coupling.SourceReservoirFittedEvents

open GeoLean.Wire
open GeoLean.Coupling.TimeGeologyReceiverInput (Arms Original)
open GeoLean.Coupling.TimeGeologyFitChronology (fitPolygon reconstructFitPair)

private abbrev Object := List (String × Value)
private abbrev Point := ℚ × ℚ
private def eventRoles := ["deposition", "trap", "seal", "charge", "checkpoint"]
private def scenarios := ["baseline", "age", "supply", "heat"]

private def object? : Value → Option Object
  | .object fields => some fields
  | _ => none

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def field (row : Object) (name : String) : Option String := Fields.field? row name >>= text?

private def point? (value : Value) : Option Point := do
  let .array [x, y] := value | none
  return (← Fields.rational? 8192 x, ← Fields.rational? 8192 y)

private def protocolEvents (protocol : Object) : Option (List (String × String)) := do
  let events ← Fields.field? protocol "events" >>= Fields.object? eventRoles
  eventRoles.mapM fun role => return (role, ← field events role)

private def eventAffines (sectionId : String) (selection : List (String × String))
    (history : GeoLean.Statistics.ChronologyOriginals.History) : Option (List (String × Point)) := do
  selection.mapM fun (role, name) => do
    let found ← history.events.find? (fun item => item.location.name == name)
    guard (found.location.section = sectionId)
    return (role, found.yearsBP)

private def compareAges (affines : List (String × Point)) (point : Point) (data : Value) : Option Unit := do
  let row ← Fields.object? ("parameters" :: eventRoles) data
  let coordinates ← Fields.field? row "parameters" >>= point?
  guard (coordinates = point)
  for (role, (base, slope)) in affines do
    let age ← Fields.field? row role >>= Fields.rational? 8192
    guard (age = base + slope * point.2)

private def compareCell (affines : List (String × Point)) (document : Value) : Option (Nat × List Point) := do
  let fields ← object? document
  let index ← Fields.field? fields "calibration_cell" >>= Fields.natural? 30
  let vertices ← Fields.field? fields "vertices" >>= Fields.array? fun vertex => do
    let fields ← object? vertex
    Fields.field? fields "parameters" >>= point?
  let ages ← Fields.field? fields "event_ages_bp_years" >>= Fields.array? some
  guard (vertices.length = ages.length)
  for (point, original) in vertices.zip ages do
    compareAges affines point original
  return (index, vertices)

private def compareHistory (sectionId : String) (events : List (String × String))
    (reconstructed : GeoLean.Statistics.ChronologyOriginals.History) (document : Value) : Option Unit := do
  let fields ← Fields.object? ["facies_id", "cells"] document
  let affines ← eventAffines sectionId events reconstructed
  let received ← Fields.field? fields "cells" >>= Fields.array? (compareCell affines)
  let expected ← reconstructed.cells.mapM (fun cell => return (cell.index, ← fitPolygon cell))
  guard (received = expected.filter (fun (_, polygon) => !polygon.isEmpty))

private def compareScenario (sectionId : String) (events : List (String × String))
    (reconstructed : GeoLean.Statistics.ChronologyOriginals.Reconstruction) (document : Value) : Option Unit := do
  let row ← object? document
  let parameters ← Fields.field? row "parameter_order" >>= Fields.array? text?
  guard (parameters = [reconstructed.calibration, reconstructed.deposition])
  let histories ← Fields.field? row "histories" >>= Fields.object? (reconstructed.histories.map (·.name))
  for history in reconstructed.histories do
    let original ← Fields.field? histories history.name
    compareHistory sectionId events history original

/-- Bind the selected finite receiver charge replay to original fit-only
models, both chronology selections and all five registered section events. -/
def replay (charge : SourceReservoirOriginalCharge.Originals) (requests : Arms Original)
    (assets : List Original) : Option Unit := do
  let _ ← SourceReservoirOriginalCharge.replay charge
  let protocol ← object? charge.protocol.value
  let sectionId ← field protocol "section"
  let events ← protocolEvents protocol
  let geological ← object? charge.geology.value
  let roots ← Fields.field? geological "chronologies" >>= Fields.object? ["baseline", "changed"]
  let selected : Arms String := ⟨← field roots "baseline", ← field roots "changed"⟩
  let fit ← reconstructFitPair selected requests assets
  let result ← object? charge.result.value
  let received ← Fields.field? result "scenarios" >>= Fields.object? scenarios
  for scenario in scenarios do
    let original ← Fields.field? received scenario
    let reconstructed := if scenario = "age" then fit.changed else fit.baseline
    compareScenario sectionId events reconstructed original

end GeoLean.Coupling.SourceReservoirFittedEvents
