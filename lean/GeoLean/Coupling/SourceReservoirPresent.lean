import GeoLean.Coupling.SourceReservoirOriginalCharge
import GeoLean.Coupling.TimeGeologyMaterialLaw

/-! Conditional reconstruction of present geometry and component retention
from independently selected original policies. Geological fit, charge and
material replay are separate predecessors. These checks never consume a well
protocol, release or observed outcome. -/
namespace GeoLean.Coupling.SourceReservoirPresent

open GeoLean.Wire
open GeoLean.Coupling.TimeGeologyReceiverInput (Original Materials Present Vertex)
open GeoLean.Coupling.TimeGeologyMaterialLaw (HistoricalLaw ModernLaw historicalLaws vertexMatches)

private abbrev Object := List (String × Value)
private abbrev Band := ℚ × ℚ
private abbrev Regime := String × String

private def scenarios := ["baseline", "age", "supply", "heat"]
private def components := ["oil_kg_c", "gas_kg_c"]
private def mappedReceivers : List (String × List String) := [
  ("CARBON", ["geological_weathering_burial_and_climate_feedback"]),
  ("OIL", ["heterogeneous_fractured_reservoirs"]),
  ("MINERALS", ["heterogeneous_grade_geometry_and_sample_support"]),
  ("RIVER_FORMATION", ["tectonic_climate_baselevel_and_engineered_changes"]),
  ("RESERVOIR_FORMATION", ["source_quality_and_thermal_maturation", "clastic_and_carbonate_reservoir_quality"])]
private def timeGeologyMap := "sha256:15df7c13482609b5954cb9d75c4aafc10b75542328ce29e1b4a90bd355488891"
private def vertexFields := ["parameters", "older_age_bp_years", "younger_age_bp_years", "duration_bp_years",
  "burial_m", "retained_carbon_kg", "retained_dry_sediment_kg"]

structure Originals where
  registration : Original
  geometryPolicy : Original
  geometryAssumptionsPin : String
  retentionPolicy : Original
  retentionAssumptionsPin : String

private def object? : Value → Option Object
  | .object fields => some fields
  | _ => none

private def label? : Value → Option String
  | .string value => if value.isEmpty then none else some value
  | _ => none

private def field (row : Object) (key : String) : Option String := Fields.field? row key >>= label?
private def named (row : Object) (key value : String) : Option Unit :=
  Fields.field? row key >>= Fields.literal? value

private def point? (value : Value) : Option (ℚ × ℚ) := do
  let .array [x, y] := value | none
  return (← Fields.rational? 8192 x, ← Fields.rational? 8192 y)

private def vertex (row : Object) (present : Option Present) : Option Vertex := do
  let q (key : String) := Fields.field? row key >>= Fields.rational? 8192
  let point ← Fields.field? row "parameters" >>= point?
  let materials : Materials := ⟨← q "burial_m", ← q "retained_carbon_kg", ← q "retained_dry_sediment_kg"⟩
  return ⟨point, ← q "older_age_bp_years", ← q "younger_age_bp_years", ← q "duration_bp_years", materials, present⟩

private def geologicalVertex (value : Value) : Option Vertex := do
  let row ← Fields.object? vertexFields value
  vertex row none

private def transportedVertex (value : Value) : Option Vertex := do
  let row ← Fields.object? (vertexFields ++ ["target_age_bp_years", "extrapolation_duration_bp_years",
    "transported_burial_m", "transported_retained_carbon_kg", "transported_retained_dry_sediment_kg"]) value
  let q (key : String) := Fields.field? row key >>= Fields.rational? 8192
  let materials : Materials := ⟨← q "transported_burial_m", ← q "transported_retained_carbon_kg",
    ← q "transported_retained_dry_sediment_kg"⟩
  let present : Present := ⟨← q "target_age_bp_years", ← q "extrapolation_duration_bp_years", materials⟩
  vertex row (some present)

private def regime? (value : Value) : Option Regime := do
  let row ← Fields.object? ["case_id", "regime_cell"] value
  return (← field row "case_id", ← field row "regime_cell")

private def slot (key : Regime) (value : Value) : Option (Option Regime) := do
  let row ← Fields.object? ["receiver_id", "target", "inputs"] value
  let target ← field row "target"
  guard (target = "present" ∨ target = "geological")
  let _ ← field row "receiver_id"
  let inputs ← Fields.field? row "inputs" >>= Fields.object? ["baseline", "changed"]
  let _ ← field inputs "baseline"
  let _ ← field inputs "changed"
  return if target = "present" then some key else none

private def presentRegimes (geology : Object) (registration : Original) (mapped : Bool)
    (frame sectionId : String) : Option (List Regime) := do
  named geology "receivers_sha256" registration.pin
  let common := ["format", "frame", "section", "receivers"]
  let row ← Fields.object? (if mapped then "link_map_sha256" :: common else common) registration.value
  let version := if mapped then "/2" else "/1"
  named row "format" ("scicert-time-geology-receiver-registration" ++ version)
  named row "frame" frame
  named row "section" sectionId
  let raw ← Fields.field? row "receivers"
  if mapped then
    named row "link_map_sha256" timeGeologyMap
    named geology "link_map_sha256" timeGeologyMap
    let cases ← Fields.object? (mappedReceivers.map Prod.fst) raw
    let nested ← cases.mapM fun (caseId, rows) => do
      let names ← mappedReceivers.lookup caseId
      let regimes ← Fields.object? names rows
      regimes.mapM fun (regime, value) => slot (caseId, regime) value
    return nested.flatten.filterMap id
  let cases ← object? raw
  guard (cases.all (fun (name, _) => (mappedReceivers.map Prod.fst).contains name))
  let flat ← cases.mapM fun (caseId, value) => slot (caseId, "") value
  return flat.filterMap id

private def modernRate? (value : Value) : Option Materials := do
  let row ← Fields.object? ["burial_change_m_per_bp_year", "carbon_change_kg_per_bp_year",
    "dry_sediment_change_kg_per_bp_year"] value
  let q (key : String) := Fields.field? row key >>= Fields.rational? 96
  return ⟨← q "burial_change_m_per_bp_year", ← q "carbon_change_kg_per_bp_year", ← q "dry_sediment_change_kg_per_bp_year"⟩

private structure Scope where
  protocol : Object
  geology : Object
  frame : String
  sectionId : String
  target : String
  geometry : Object
  histories : List (String × Value)

private def readScope (charge : SourceReservoirOriginalCharge.Originals) (sources : Originals) : Option Scope := do
  let protocol ← object? charge.protocol.value
  let geology ← object? charge.geology.value
  let result ← object? charge.result.value
  named protocol "readout" "modern"
  named result "readout" "modern"
  let frame ← field protocol "frame"
  let sectionId ← field protocol "section"
  let target ← field result "target_reference_id"
  named geology "frame" frame
  named geology "section" sectionId
  named geology "present_transport_sha256" sources.geometryPolicy.pin
  let geometry ← Fields.object? ["format", "frame", "section", "younger_event", "target_reference_id",
    "target_age_bp_years", "receivers", "assumptions_sha256", "rates_by_history"] sources.geometryPolicy.value
  named geometry "frame" frame
  named geometry "section" sectionId
  named geometry "younger_event" (← field geology "younger_event")
  named geometry "target_reference_id" target
  let variants ← Fields.field? result "scenarios" >>= Fields.object? scenarios
  let histories ← variants.mapM fun (_, data) => do
    let row ← object? data
    Fields.field? row "histories" >>= object?
  return ⟨protocol, geology, frame, sectionId, target, geometry, histories.flatten⟩

private def geometryLaws (scope : Scope) (sources : Originals) (names : List String) :
    Option (List (String × ModernLaw)) := do
  let format ← field scope.geology "format"
  let mapped := format = "scicert-time-geology-transfer-request/2"
  guard (mapped ∨ format = "scicert-time-geology-transfer-request/1")
  let version := if mapped then "/2" else "/1"
  named scope.geometry "format" ("scicert-time-geology-present-transport" ++ version)
  named scope.geometry "assumptions_sha256" sources.geometryAssumptionsPin
  let regimes ← presentRegimes scope.geology sources.registration mapped scope.frame scope.sectionId
  guard (!regimes.isEmpty)
  let parse (item : Value) : Option Regime := if mapped then regime? item else do
    return ((← label? item), "")
  let declared ← Fields.field? scope.geometry "receivers" >>= Fields.array? parse
  guard (List.Perm declared regimes)
  let targetAge ← Fields.field? scope.geometry "target_age_bp_years" >>= Fields.rational? 96
  guard (targetAge ≤ 0)
  let rates ← Fields.field? scope.geometry "rates_by_history" >>= Fields.object? names
  rates.mapM fun (name, value) => return (name, ⟨targetAge, ← modernRate? value⟩)

private def checkGeometry (historical : HistoricalLaw) (modern : ModernLaw) (value : Value) : Option Unit := do
  let row ← Fields.object? ["facies_id", "cells"] value
  named row "facies_id" historical.facies
  let cells ← Fields.field? row "cells" >>= Fields.array? object?
  for cell in cells do
    let original ← Fields.field? cell "vertices" >>= Fields.array? geologicalVertex
    let transported ← Fields.field? cell "modern_geometry" >>= Fields.array? transportedVertex
    guard (original = transported.map (fun entry => { entry with present := none }))
    guard (transported.all (vertexMatches historical (some modern)))

/-- Check original present geometry in the order of the checked geological
vertices, without projecting to an independent age or geometry rectangle. -/
def replayGeometry (charge : SourceReservoirOriginalCharge.Originals) (material : Original)
    (sources : Originals) : Option Unit := do
  let selection ← readScope charge sources
  let names := (selection.histories.map Prod.fst).eraseDups
  let pin ← field selection.geology "materials_sha256"
  let historical ← historicalLaws selection.frame selection.sectionId pin names material
  let modern ← geometryLaws selection sources names
  for (name, value) in selection.histories do
    checkGeometry (← historical.lookup name) (← modern.lookup name) value

private def band? (bits : Nat) (value : Value) : Option Band := do
  let .array [a, b] := value | none
  let left ← Fields.rational? bits a
  let right ← Fields.rational? bits b
  guard (0 ≤ left ∧ left ≤ right)
  return (left, right)

private def checkRetention (rates : List (String × Band)) (value : Value) : Option Unit := do
  let row ← Fields.object? ["facies_id", "cells"] value
  let cells ← Fields.field? row "cells" >>= Fields.array? object?
  for cell in cells do
    let reserves ← Fields.field? cell "components" >>= Fields.object? components
    let modern ← Fields.field? cell "modern_components" >>= Fields.object? components
    for (component, rate) in rates do
      let opening ← reserves.lookup component >>= object?
      let hold ← Fields.field? opening "retained" >>= band? 8192
      let reported ← modern.lookup component >>= Fields.object? ["retained", "lost_after_checkpoint"]
      let retained ← Fields.field? reported "retained" >>= band? 8192
      let lost ← Fields.field? reported "lost_after_checkpoint" >>= band? 8192
      guard (retained = (hold.1 * rate.1, hold.2 * rate.2))
      guard (lost = (hold.1 * (1 - rate.2), hold.2 * (1 - rate.1)))

/-- Check the oil and gas enclosures separately from each geological stock
and the original component-specific retention fractions. -/
def replayRetention (charge : SourceReservoirOriginalCharge.Originals) (sources : Originals) : Option Unit := do
  let selection ← readScope charge sources
  named selection.protocol "modern_charge_sha256" sources.retentionPolicy.pin
  let row ← Fields.object? ["format", "formation", "trap", "frame", "section", "geometry_transport_sha256",
    "target_reference_id", "assumptions_sha256", "retention"] sources.retentionPolicy.value
  named row "format" "scicert-source-reservoir-modern-retention/1"
  for key in ["formation", "trap", "frame", "section"] do
    named row key (← field selection.protocol key)
  named row "geometry_transport_sha256" sources.geometryPolicy.pin
  named row "target_reference_id" selection.target
  named row "assumptions_sha256" sources.retentionAssumptionsPin
  let fractions ← Fields.field? row "retention" >>= Fields.object? components
  let rates ← fractions.mapM fun (component, value) => do
    let range ← band? 96 value
    guard (range.2 ≤ 1)
    return (component, range)
  for (_, value) in selection.histories do
    checkRetention rates value

/-- A pointwise identity in the shared retained stock and retention fraction.
The independently reported interval extrema need not add to the opening extrema. -/
theorem component_conserves (hold fraction : ℚ) :
    hold * fraction + hold * (1 - fraction) = hold := by ring

end GeoLean.Coupling.SourceReservoirPresent
