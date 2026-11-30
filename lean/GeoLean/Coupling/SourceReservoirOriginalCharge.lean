import GeoLean.Coupling.SourceReservoirCharge
import GeoLean.Coupling.TimeGeologyReceiverInput
import GeoLean.Wire.CanonicalValue
import GeoLean.Wire.ValueEquality

/-! Reopen the registered finite Source-to-Reservoir charge originals. The
scoped calculation binds the event clock and the original first allocation
of source carbon and dry sediment. Conversion, transport and well evidence
have separate validation premises. -/
namespace GeoLean.Coupling.SourceReservoirOriginalCharge

open GeoLean.Wire
open GeoLean.Coupling.SourceReservoirCharge (Ages)
open GeoLean.Coupling.TimeGeologyReceiverInput (Arms Original)

private abbrev Object := List (String × Value)
private abbrev Band := ℚ × ℚ
private def scenarios := ["baseline", "age", "supply", "heat"]
private def events := ["deposition", "trap", "seal", "charge", "checkpoint"]
private def channels := ["oil_kg_c", "gas_kg_c"]
private def context := ["formation", "trap", "frame", "section"]
private def axis := "calendar-year-BP1950"
private def prefixName := "scicert-source-reservoir-"

private def object? : Value → Option Object
  | .object fields => some fields
  | _ => none

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def field (row : Object) (name : String) : Option String := Fields.field? row name >>= text?

private def named (row : Object) (name expected : String) : Option Unit :=
  Fields.field? row name >>= Fields.literal? expected

private def same (first second : Value) : Bool :=
  Canonical.valueEq (Canonical.normalize first) (Canonical.normalize second)

private def sameFields (left right : Object) (keys : List String) : Option Unit := do
  for key in keys do
    guard (same (← Fields.field? left key) (← Fields.field? right key))

private def armPins? (value : Value) : Option (Arms String) := do
  let row ← Fields.object? ["baseline", "changed"] value
  return ⟨← field row "baseline", ← field row "changed"⟩

private def pair? (bits : Nat) (value : Value) : Option Band := do
  let .array [a, b] := value | none
  return (← Fields.rational? bits a, ← Fields.rational? bits b)

private def band? (bits : Nat) (value : Value) : Option Band := do
  let (lo, hi) ← pair? bits value
  guard (0 ≤ lo ∧ lo ≤ hi)
  return (lo, hi)

private def envelope : List ℚ → Option Band
  | [] => none
  | first :: rest => some (rest.foldl (fun (lo, hi) amount => (min lo amount, max hi amount)) (first, first))

private def scaled (band : Band) (factor : ℚ) : Band := (band.1 * factor, band.2 * factor)

structure SupplyOriginals where
  request : Original
  river : Original
  carbon : Original

structure ReceiverOriginals where
  caseId : String
  scenario : String
  input : Original

structure Originals where
  transfer : Original
  protocol : Original
  geology : Original
  registration : Original
  result : Original
  law : Original
  supply : Arms SupplyOriginals
  receivers : List ReceiverOriginals

private def supplier (scope : Object) (case quantity : String) (root : Original) : Option ℚ := do
  let row ← Fields.object? ["format", "frame", "section", "case_id", quantity] root.value
  named row "format" (prefixName ++ "supply-source/1")
  named row "case_id" case
  sameFields scope row ["frame", "section"]
  let factor ← Fields.field? row quantity >>= Fields.rational? 96
  guard (0 < factor)
  return factor

private def supplyFactors (scope : Object) (pin : String) (source : SupplyOriginals) : Option Band := do
  guard (source.request.pin = pin)
  let row ← Fields.object? ["format", "frame", "section", "river_source_sha256", "organic_source_sha256"] source.request.value
  named row "format" (prefixName ++ "supply/1")
  sameFields scope row ["frame", "section"]
  named row "river_source_sha256" source.river.pin
  named row "organic_source_sha256" source.carbon.pin
  return (← supplier scope "CARBON" "organic_carbon_multiplier" source.carbon,
    ← supplier scope "RIVER_FORMATION" "dry_sediment_multiplier" source.river)

private def fraction? (value : Value) : Option ℚ := do
  let row ← Fields.object? ["initial_potential_fraction", "capacity_kg_c", "expelled_fraction", "migration_survival",
    "trap_capture", "carry_over_retention"] value
  let share ← Fields.field? row "initial_potential_fraction" >>= Fields.rational? 96
  guard (0 ≤ share ∧ share ≤ 1)
  let _ ← Fields.field? row "capacity_kg_c" >>= band? 96
  for key in ["expelled_fraction", "migration_survival", "trap_capture", "carry_over_retention"] do
    let (_, hi) ← Fields.field? row key >>= band? 96
    guard (hi ≤ 1)
  return share

private def initialShares (scope : Object) (law : Original) : Option Band := do
  named scope "law_sha256" law.pin
  let row ← Fields.object? (["format", "components"] ++ context) law.value
  named row "format" (prefixName ++ "charge-law/1")
  sameFields scope row context
  let parts ← Fields.field? row "components" >>= Fields.object? channels
  let oil ← Fields.field? parts "oil_kg_c" >>= fraction?
  let gas ← Fields.field? parts "gas_kg_c" >>= fraction?
  guard (oil + gas ≤ 1)
  return (oil, gas)

/-- At every selected original source mass, the component shares and the
unallocated part close on the same mass. -/
theorem allocation_conserves (carbon oil gas : ℚ) :
    carbon * (1 - oil - gas) + carbon * oil + carbon * gas = carbon := by ring

private structure Vertex where
  point : Band
  duration : ℚ
  carbon : ℚ
  sediment : ℚ

private def sourceVertex (original chronology : Value) : Option Vertex := do
  let vertex ← object? original
  let ages ← Fields.object? ("parameters" :: events) chronology
  sameFields vertex ages ["parameters"]
  let age key := Fields.field? ages key >>= Fields.rational? 8192
  let dated : Ages := ⟨← age "deposition", ← age "trap", ← age "seal", ← age "charge", ← age "checkpoint"⟩
  guard (dated.Ordered)
  let q key := Fields.field? vertex key >>= Fields.rational? 8192
  let older ← q "older_age_bp_years"
  let younger ← q "younger_age_bp_years"
  guard (older = dated.depositionAge ∧ younger = dated.checkpointAge)
  let point ← Fields.field? vertex "parameters" >>= pair? 8192
  let carbon ← q "retained_carbon_kg"
  let sediment ← q "retained_dry_sediment_kg"
  guard (0 ≤ carbon ∧ 0 ≤ sediment)
  return ⟨point, dated.depositionAge - dated.chargeAge, carbon, sediment⟩

private def declaredBand (row : Object) (role : String) (band : Band) : Option Unit := do
  let measured ← Fields.field? row role >>= band? 8192
  guard (measured = band)

private def checkCell (supply shares : Band) (value : Value) : Option Nat := do
  let row ← object? value
  let vertices ← Fields.field? row "vertices" >>= Fields.array? some
  let dated ← Fields.field? row "event_ages_bp_years" >>= Fields.array? some
  guard (vertices.length = dated.length)
  let selection ← (vertices.zip dated).mapM fun (original, chronology) => sourceVertex original chronology
  guard ((selection.map (·.point)).Nodup)
  let duration ← envelope (selection.map (·.duration))
  let carbon ← envelope (selection.map (·.carbon))
  let sediment ← envelope (selection.map (·.sediment))
  let carbon := scaled carbon supply.1
  let sediment := scaled sediment supply.2
  let source ← Fields.field? row "source" >>= Fields.object?
    ["retained_carbon_kg", "retained_dry_sediment_kg", "unallocated_carbon_kg"]
  declaredBand row "duration_bp_years" duration
  declaredBand source "retained_carbon_kg" carbon
  declaredBand source "retained_dry_sediment_kg" sediment
  declaredBand source "unallocated_carbon_kg" (scaled carbon (1 - shares.1 - shares.2))
  let parts ← Fields.field? row "components" >>= Fields.object? channels
  let oil ← Fields.field? parts "oil_kg_c" >>= object?
  let gas ← Fields.field? parts "gas_kg_c" >>= object?
  declaredBand oil "initial_potential" (scaled carbon shares.1)
  declaredBand gas "initial_potential" (scaled carbon shares.2)
  return selection.length

private def checkHistories (supply shares : Band) (value : Value) : Option Nat := do
  let histories ← object? value
  guard (!histories.isEmpty)
  let counts ← histories.mapM fun (_, history) => do
    let row ← Fields.object? ["facies_id", "cells"] history
    let cells ← Fields.field? row "cells" >>= Fields.array? some
    let indices ← cells.mapM fun cell => do
      let fields ← object? cell
      Fields.field? fields "calibration_cell" >>= Fields.natural? 30
    guard (indices.Nodup)
    let counts ← cells.mapM (checkCell supply shares)
    return counts.sum
  return counts.sum

private def registration (scope : Object) (original : Original) : Option Object := do
  let row ← Fields.object? (["format", "receivers"] ++ context) original.value
  named row "format" (prefixName ++ "receiver-registration/1")
  sameFields scope row context
  Fields.field? row "receivers" >>= Fields.object? ["RESERVOIR_FORMATION", "OIL"]

private def checkReceiver (formatVersion : String) (transfer protocol scenario : Object)
    (register : Object) (case scenarioId : String) (input : Original) : Option Unit := do
  let selected ← Fields.field? register case >>= Fields.object? ["receiver_id", "inputs"]
  let expected ← Fields.field? selected "inputs" >>= Fields.object? scenarios
  named expected scenarioId input.pin
  let row ← object? input.value
  named row "format" (prefixName ++ "receiver-input/" ++ formatVersion)
  named row "case_id" case
  named row "scenario" scenarioId
  named row "axis" axis
  sameFields row selected ["receiver_id"]
  sameFields row protocol (context ++ ["modern_charge_sha256", "readout"] ++
    (if formatVersion = "2" then ["charge_refinement_depth"] else []))
  sameFields row transfer ["protocol_sha256", "time_geology_sha256", "target_reference_id"]
  sameFields row scenario ["chronology_sha256", "supply_sha256", "heat_sha256", "parameter_order", "histories"]

/-- Validate both sets of receiver originals across all four perturbations. The
returned count is the number of original dated vertices checked in each arm. -/
def replay (originals : Originals) : Option (List Nat) := do
  let transfer ← Fields.object? ["format", "protocol_sha256", "time_geology_sha256", "receiver_registration_sha256"]
    originals.transfer.value
  named transfer "format" (prefixName ++ "transfer-request/1")
  named transfer "protocol_sha256" originals.protocol.pin
  named transfer "time_geology_sha256" originals.geology.pin
  named transfer "receiver_registration_sha256" originals.registration.pin
  let protocol ← object? originals.protocol.value
  let formatName ← field protocol "format"
  let v ← if formatName = prefixName ++ "transfer-protocol/1" then some "1"
    else if formatName = prefixName ++ "transfer-protocol/2" then some "2" else none
  let refined := if v = "2" then ["charge_refinement_depth"] else []
  if v = "2" then
    let depth ← Fields.field? protocol "charge_refinement_depth" >>= Fields.natural? 3
    guard (depth > 0)
  let eventNames ← Fields.field? protocol "events" >>= Fields.object? events
  let names ← events.mapM (field eventNames)
  guard names.Nodup
  let geology ← object? originals.geology.value
  let geologyVersion ← field geology "format"
  guard (geologyVersion = "scicert-time-geology-transfer-request/1" ∨
    geologyVersion = "scicert-time-geology-transfer-request/2")
  sameFields protocol geology ["frame", "section"]
  named geology "older_event" (← field eventNames "deposition")
  named geology "younger_event" (← field eventNames "checkpoint")
  let chronology ← Fields.field? geology "chronologies" >>= armPins?
  let protocolSupply ← Fields.field? protocol "supply" >>= armPins?
  let protocolHeat ← Fields.field? protocol "heat" >>= armPins?
  let baselineSupply ← supplyFactors protocol protocolSupply.baseline originals.supply.baseline
  let changedSupply ← supplyFactors protocol protocolSupply.changed originals.supply.changed
  let shares ← initialShares protocol originals.law
  let receiverRegistration ← registration protocol originals.registration
  let result ← object? originals.result.value
  named result "format" (prefixName ++ "transfer-result/" ++ v)
  named result "link_id" "L-SOURCE-TO-RESERVOIR"
  named result "axis" axis
  named result "request_sha256" originals.transfer.pin
  sameFields result transfer ["protocol_sha256", "time_geology_sha256", "receiver_registration_sha256"]
  sameFields result protocol (context ++ ["events", "readout", "law_sha256", "modern_charge_sha256", "well_protocol_sha256"] ++ refined)
  let declaredReceivers ← Fields.field? result "receivers"
  guard (same declaredReceivers (.object receiverRegistration))
  let received ← Fields.field? result "scenarios" >>= Fields.object? scenarios
  guard (originals.receivers.length = 8 ∧ (originals.receivers.map (·.input.pin)).Nodup)
  scenarios.mapM fun scenario => do
    let row ← Fields.field? received scenario >>= object?
    named row "format" (prefixName ++ "charge-projection/" ++ v)
    named row "readout" "geological"
    named row "unit" "kg-C"
    sameFields row protocol refined
    named row "chronology_sha256" (if scenario = "age" then chronology.changed else chronology.baseline)
    named row "supply_sha256" (if scenario = "supply" then protocolSupply.changed else protocolSupply.baseline)
    named row "heat_sha256" (if scenario = "heat" then protocolHeat.changed else protocolHeat.baseline)
    let supply := if scenario = "supply" then originals.supply.changed else originals.supply.baseline
    let declaredSupply ← Fields.field? row "supply_originals" >>= Fields.object? ["river_source_sha256", "organic_source_sha256"]
    named declaredSupply "river_source_sha256" supply.river.pin
    named declaredSupply "organic_source_sha256" supply.carbon.pin
    for case in ["RESERVOIR_FORMATION", "OIL"] do
      let [selected] := originals.receivers.filter (fun value => value.caseId == case && value.scenario == scenario) | none
      checkReceiver v result protocol row receiverRegistration case scenario selected.input
    let factors := if scenario = "supply" then changedSupply else baselineSupply
    Fields.field? row "histories" >>= checkHistories factors shares

end GeoLean.Coupling.SourceReservoirOriginalCharge
