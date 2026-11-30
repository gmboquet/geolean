import GeoLean.Wire.Fields

/-! Independent finite accounting for the GC038 selected, filed and held volume records.
The host selects the original source, registered chart, and custody originals. -/
namespace GeoLean.Language.V1.CatchmentBudgetOriginals
open GeoLean.Wire

abbrev Object := List (String × Value)

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def textAt (rows : Object) (key : String) : Option String :=
  Fields.field? rows key >>= text?

private def expect (rows : Object) (key label : String) : Option Unit :=
  Fields.field? rows key >>= Fields.literal? label

def record? (name : String) (keys : List String) (value : Value) : Option Object := do
  let wrapper ← Fields.object? ["kind", "type", "fields"] value
  expect wrapper "kind" "record"
  expect wrapper "type" name
  Fields.field? wrapper "fields" >>= Fields.object? keys

def variant? (name : String) (value : Value) : Option (String × List Value) := do
  let wrapper ← Fields.object? ["kind", "type", "case", "values"] value
  expect wrapper "kind" "enum"
  expect wrapper "type" name
  return (← textAt wrapper "case", ← Fields.field? wrapper "values" >>= Fields.array? some)

private def quantity? (unit : String) (value : Value) : Option Rat := do
  let wrapper ← Fields.object? ["kind", "unit", "value"] value
  expect wrapper "kind" "quantity"
  expect wrapper "unit" unit
  Fields.field? wrapper "value" >>= Fields.rational? 192

def quantityAt (rows : Object) (key unit : String) : Option Rat :=
  Fields.field? rows key >>= quantity? unit

def string? (value : Value) : Option String := do
  let wrapper ← Fields.object? ["kind", "value"] value
  expect wrapper "kind" "string"
  textAt wrapper "value"

def stringAt (rows : Object) (key : String) : Option String :=
  Fields.field? rows key >>= string?

private def boolAt (rows : Object) (key : String) : Option Bool := do
  let wrapper ← Fields.field? rows key >>= Fields.object? ["kind", "value"]
  expect wrapper "kind" "bool"
  let .bool flag ← Fields.field? wrapper "value" | none
  return flag

def recordAt (rows : Object) (key name : String) (fields : List String) : Option Object :=
  Fields.field? rows key >>= record? name fields

private def ids := ["catchment_id", "boundary_id", "storage_definition_id", "outlet_id",
  "input_vintage_id", "clock_id", "condition_id"]

structure Window where
  identifiers : List String
  condition : String
  track : String
  issue : Rat
  start : Rat
  finish : Rat
  deriving DecidableEq

private def window? (value : Value) : Option Window := do
  let rows ← record? "CatchmentWindow" (ids ++ ["track", "issue_at", "start_at", "end_at"]) value
  let identifiers ← ids.mapM (stringAt rows)
  let (track, []) ← Fields.field? rows "track" >>= variant? "OperatingTrack" | none
  guard (track ∈ ["DeclaredNormal", "DeclaredDrought", "DeclaredIntervention"])
  return ⟨identifiers, ← stringAt rows "condition_id", track, ← quantityAt rows "issue_at" "s",
    ← quantityAt rows "start_at" "s", ← quantityAt rows "end_at" "s"⟩

def windowAt (rows : Object) (name : String) : Option Window :=
  Fields.field? rows name >>= window?

def volume? (value : Value) : Option (Option Rat) := do
  match ← variant? "ReportedVolume" value with
  | ("Missing", []) => return none
  | ("Known", [amount]) => return some (← quantity? "m^3" amount)
  | _ => none

inductive Balance where
  | unadjusted (impliedClosing residual : Rat) (nonnegative : Bool)
  | missingFluxes (roles : List String)
  | invalidFluxes (roles : List String)
  deriving DecidableEq, Repr

inductive Comparison where
  | compared (filed lower upper errorLower errorUpper : Rat) (within : Bool)
  | unmatchedReadout | sensorGap | notMeasured | invalidBand | noIssuedValue
  deriving DecidableEq, Repr

inductive Held where
  | compared (storage discharge : Comparison)
  | changedCondition | unmatchedCatchment | reusedMeasurement
  deriving DecidableEq, Repr

inductive Outcome where
  | assessed (balance : Balance) (held : Held)
  | invalidSelection | unqualifiedIssue
  deriving DecidableEq, Repr

def fluxRoles : List (String × Rat) :=
  [("precipitation", 1), ("evapotranspiration", -1), ("discharge", -1),
    ("withdrawals", -1), ("net_boundary_inflow", 1)]

private def assessBalance (opening closing : Rat) (volumes : List (String × Option Rat)) : Balance :=
  let invalid := volumes.filterMap fun (name, amount) =>
    if name != "net_boundary_inflow" && (amount.map (fun value => decide (value < 0))).getD false then some name else none
  let missing := volumes.filterMap fun (name, amount) => if amount.isNone then some name else none
  if !invalid.isEmpty then .invalidFluxes invalid
  else if !missing.isEmpty then .missingFluxes missing
  else
    let implied := opening + (fluxRoles.map fun (role, sign) =>
      sign * ((volumes.lookup role).join.getD 0)).sum
    .unadjusted implied (implied - closing) (decide (0 ≤ implied))

private def compareReadout (target : Window) (amount : Option Rat) (rows : Object) : Option Comparison := do
  let readoutTarget ← windowAt rows "target"
  let measurement ← stringAt rows "measurement_class_id"
  let custody ← quantityAt rows "custody_at" "s"
  if readoutTarget ≠ target || measurement = "" || custody < target.finish then return .unmatchedReadout
  match ← Fields.field? rows "evidence" >>= variant? "VolumeEvidence" with
  | ("SensorGap", []) => return .sensorGap
  | ("NotMeasured", []) => return .notMeasured
  | ("Qualified", [value]) =>
    let band ← record? "VolumeBand" ["lower", "upper"] value
    let lo ← quantityAt band "lower" "m^3"
    let hi ← quantityAt band "upper" "m^3"
    if lo < 0 || hi < lo then return .invalidBand
    let some filed := amount | return .noIssuedValue
    if filed < 0 then return .noIssuedValue
    return .compared filed lo hi (filed - hi) (filed - lo) (decide (lo ≤ filed ∧ filed ≤ hi))
  | _ => none

def filedKeys : List String := ["target", "release_id", "fit_lineage", "original_issue",
  "latest_input_at", "published_at", "opening_storage", "closing_storage", "fluxes"]

def heldKeys : List String := ["target", "actual_condition_id", "closing_storage", "discharge"]

def readoutKeys : List String := ["target", "lineage", "measurement_class_id", "custody_at", "evidence"]

private def compareHeld (target : Window) (fitLineage : String) (closing : Rat) (discharge : Option Rat)
    (value : Value) : Option Held := do
  let held ← record? "HeldCatchment" heldKeys value
  let support ← windowAt held "target"
  if support ≠ target then return .unmatchedCatchment
  let condition ← stringAt held "actual_condition_id"
  if condition ≠ target.condition then return .changedCondition
  let storage ← recordAt held "closing_storage" "HeldReadout" readoutKeys
  let outlet ← recordAt held "discharge" "HeldReadout" readoutKeys
  let a ← stringAt storage "lineage"
  let b ← stringAt outlet "lineage"
  if a = "" || b = "" || a = b || a = fitLineage || b = fitLineage then return .reusedMeasurement
  return .compared (← compareReadout target (some closing) storage) (← compareReadout target discharge outlet)

/-- Derive the signed balance and the two distinct observation comparisons from the selected wire. -/
def assess (value : Value) : Option Outcome := do
  let inputs ← Fields.object? ["selected", "filed", "withheld"] value
  let target ← windowAt inputs "selected"
  if target.identifiers.any (· == "") || !(decide (target.issue < target.start ∧ target.start < target.finish)) then
    return .invalidSelection
  let filed ← recordAt inputs "filed" "FiledWaterBudget" filedKeys
  let filedTarget ← windowAt filed "target"
  let releaseId ← stringAt filed "release_id"
  let lineage ← stringAt filed "fit_lineage"
  let original ← boolAt filed "original_issue"
  let latest ← quantityAt filed "latest_input_at" "s"
  let published ← quantityAt filed "published_at" "s"
  let opening ← quantityAt filed "opening_storage" "m^3"
  let closing ← quantityAt filed "closing_storage" "m^3"
  if filedTarget ≠ target || releaseId = "" || lineage = "" || !original || latest > published ||
      published ≠ target.issue || opening < 0 || closing < 0 then return .unqualifiedIssue
  let fluxes ← recordAt filed "fluxes" "FluxRecord" (fluxRoles.map Prod.fst)
  let volumes ← (fluxRoles.map Prod.fst).mapM fun name => do
    return (name, ← Fields.field? fluxes name >>= volume?)
  return .assessed (assessBalance opening closing volumes)
    (← Fields.field? inputs "withheld" >>= compareHeld target lineage closing (volumes.lookup "discharge").join)

end GeoLean.Language.V1.CatchmentBudgetOriginals
