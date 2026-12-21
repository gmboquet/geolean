import GeoLean.Coupling.TimeGeologyRegimeRoster

/-! Replay the original Time–Geology v2 receiving inputs at the published fit
vertices. File measurements are supplied by the host. The fit itself and the
material laws remain independent premises of this receiver check. -/
namespace GeoLean.Coupling.TimeGeologyReceiverInput

open GeoLean.Wire
open GeoLean.Coupling.TimeGeologyRegimeRoster (Endpoint)

private abbrev Object := List (String × Value)
private abbrev Point := ℚ × ℚ

structure Arms (α : Type) where
  baseline : α
  changed : α
  deriving DecidableEq

structure Original where
  pin : String
  bytes : List UInt8
  value : Value
  original : Grammar.ByteDocument bytes value

structure PublishedReceiver where
  caseId : String
  regime : String
  originals : Arms Original

private def object? : Value → Option Object
  | .object fields => some fields
  | _ => none

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def optionalPin? : Value → Option (Option String)
  | .null => some none
  | .string value => some (some value)
  | _ => none

private def arms? {α : Type} (read : Value → Option α) (value : Value) : Option (Arms α) := do
  let fields ← Fields.object? ["baseline", "changed"] value
  return ⟨← Fields.field? fields "baseline" >>= read, ← Fields.field? fields "changed" >>= read⟩

private def flexible? (required optional : List String) (value : Value) : Option Object := do
  let fields ← object? value
  Fields.object? (required ++ optional.filter (fun key => (Fields.field? fields key).isSome)) value

/-- Selected independently of the transfer, publication and forecast.
    The host binds these constants to the installed donor profile. -/
structure DonorContract where
  caseId : String
  nativeTask : String
  regime : String
  forecastFormat : String
  forecastKey : String
  registrationKey : String
  registrationsKey : String

structure Plan where
  donor : DonorContract
  frame : String
  sectionId : String
  older : String
  younger : String
  materials : String
  forecast : String
  present : Option String
  chronology : Arms String
  donorRegistration : Option (Arms String)

structure Slot where
  caseId : String
  regime : String
  receiverId : String
  present : Bool
  inputs : Arms String

private def readPlan (donor : DonorContract) (mapPin registrationPin forecastPin : String) (value : Value) : Option Plan := do
  let fields ← flexible? ["format", "frame", "section", "older_event", "younger_event", "link_map_sha256",
    "materials_sha256", "present_transport_sha256", "chronologies", "receivers_sha256",
    donor.forecastKey] [donor.registrationsKey] value
  let get := Fields.field? fields
  get "format" >>= Fields.literal? "scicert-time-geology-transfer-request/2"
  get "link_map_sha256" >>= Fields.literal? mapPin
  get "receivers_sha256" >>= Fields.literal? registrationPin
  get donor.forecastKey >>= Fields.literal? forecastPin
  let older ← get "older_event" >>= text?
  let younger ← get "younger_event" >>= text?
  guard (older ≠ younger)
  let chronology ← get "chronologies" >>= arms? text?
  guard (chronology.baseline ≠ chronology.changed)
  let registrations ← (get donor.registrationsKey).mapM (arms? text?)
  return ⟨donor, ← get "frame" >>= text?, ← get "section" >>= text?, older, younger,
    ← get "materials_sha256" >>= text?, forecastPin, ← get "present_transport_sha256" >>= optionalPin?,
    chronology, registrations⟩

private def decodeRegistration (plan : Plan) (mapPin : String) (endpoints : List Endpoint)
    (value : Value) : Option (List Slot) := do
  let fields ← Fields.object? ["format", "frame", "section", "link_map_sha256", "receivers"] value
  let get := Fields.field? fields
  get "format" >>= Fields.literal? "scicert-time-geology-receiver-registration/2"
  get "frame" >>= Fields.literal? plan.frame
  get "section" >>= Fields.literal? plan.sectionId
  get "link_map_sha256" >>= Fields.literal? mapPin
  let cases ← get "receivers" >>= Fields.object? ((endpoints.map (·.caseId)).eraseDups)
  for (caseId, caseValue) in cases do
    let selected := endpoints.filter (fun endpoint => endpoint.caseId == caseId)
    let _ ← Fields.object? (selected.map (·.regime)) caseValue
  let slots ← endpoints.mapM fun endpoint => do
    let regimes ← Fields.field? cases endpoint.caseId >>= object?
    let row ← Fields.field? regimes endpoint.regime >>= Fields.object? ["receiver_id", "target", "inputs"]
    let receiverId ← Fields.field? row "receiver_id" >>= text?
    let target ← Fields.field? row "target" >>= text?
    guard (target = "geological" ∨ target = "present")
    let inputs ← Fields.field? row "inputs" >>= arms? text?
    return (⟨endpoint.caseId, endpoint.regime, receiverId, target == "present", inputs⟩ : Slot)
  guard ((slots.any (·.present)) = plan.present.isSome)
  guard ((slots.flatMap (fun slot => [slot.inputs.baseline, slot.inputs.changed])).Nodup)
  return slots

/-- Bind the strict original transfer plan and nested registration to the
independently checked downstream slots. -/
def registration (donor : DonorContract) (mapPin forecastPin : String) (endpoints : List Endpoint)
    (plan input : Original) : Option (Plan × List Slot) := do
  let plan ← readPlan donor mapPin input.pin forecastPin plan.value
  let slots ← decodeRegistration plan mapPin endpoints input.value
  return (plan, slots)

structure SelectedReceiver where
  slot : Slot
  inputs : Arms Object

private def inputIdentity (plan : Plan) (slot : Slot) (role chronology : String)
    (registrationPin : Option String) (value : Value) : Option Object := do
  let required := ["format", "case_id", "regime_cell", "receiver_id", "role", "chronology_sha256",
    "axis", "frame", "section", "older_event", "younger_event", "materials_sha256",
    "present_transport_sha256", "parameter_order", "histories"]
  let fields ← Fields.object? (if registrationPin.isSome then plan.donor.registrationKey :: required
    else required) value
  let get := Fields.field? fields
  for (key, expected) in [("format", "scicert-time-geology-receiver-input/2"), ("case_id", slot.caseId),
    ("regime_cell", slot.regime), ("receiver_id", slot.receiverId), ("role", role),
    ("chronology_sha256", chronology), ("axis", "calendar-year-BP1950"), ("frame", plan.frame),
    ("section", plan.sectionId), ("older_event", plan.older), ("younger_event", plan.younger),
    ("materials_sha256", plan.materials)] do
    get key >>= Fields.literal? expected
  let present ← get "present_transport_sha256" >>= optionalPin?
  guard (present = if slot.present then plan.present else none)
  if let some pin := registrationPin then
    get plan.donor.registrationKey >>= Fields.literal? pin
  return fields

/-- Open each exact published pair with its own case, regime and arm. -/
def selectOriginals (plan : Plan) (slots : List Slot)
    (published : List PublishedReceiver) : Option (List SelectedReceiver) := do
  guard (published.length = slots.length)
  (slots.zip published).mapM fun (slot, row) => do
    guard (slot.caseId = row.caseId ∧ slot.regime = row.regime)
    let inputs := row.originals
    guard (inputs.baseline.pin = slot.inputs.baseline ∧ inputs.changed.pin = slot.inputs.changed)
    let baseline ← inputIdentity plan slot "baseline" plan.chronology.baseline
      (plan.donorRegistration.map (·.baseline)) inputs.baseline.value
    let changed ← inputIdentity plan slot "changed" plan.chronology.changed
      (plan.donorRegistration.map (·.changed)) inputs.changed.value
    return {slot, inputs := ⟨baseline, changed⟩}

structure Materials where
  burial : ℚ
  carbon : ℚ
  drySediment : ℚ
  deriving DecidableEq

structure Present where
  targetAge : ℚ
  duration : ℚ
  materials : Materials
  deriving DecidableEq

structure Vertex where
  point : Point
  older : ℚ
  younger : ℚ
  duration : ℚ
  materials : Materials
  present : Option Present
  deriving DecidableEq

structure Cell where
  index : Nat
  vertices : List Vertex
  deriving DecidableEq

structure History where
  id : String
  facies : String
  cells : List Cell
  deriving DecidableEq

structure Projection where
  parameters : List String
  histories : List History

private def q? := Fields.rational? 8192

private def materials? (get : String → Option Value) (namePrefix : String) : Option Materials := do
  let burial ← get (namePrefix ++ "burial_m") >>= q?
  let carbon ← get (namePrefix ++ "retained_carbon_kg") >>= q?
  let sediment ← get (namePrefix ++ "retained_dry_sediment_kg") >>= q?
  guard (0 ≤ burial ∧ 0 ≤ carbon ∧ 0 ≤ sediment)
  return ⟨burial, carbon, sediment⟩

private def vertex? (present : Bool) (value : Value) : Option Vertex := do
  let common := ["parameters", "older_age_bp_years", "younger_age_bp_years", "duration_bp_years",
    "burial_m", "retained_carbon_kg", "retained_dry_sediment_kg"]
  let modern := ["target_age_bp_years", "extrapolation_duration_bp_years", "transported_burial_m",
    "transported_retained_carbon_kg", "transported_retained_dry_sediment_kg"]
  let fields ← Fields.object? (if present then common ++ modern else common) value
  let get := Fields.field? fields
  let [x, y] ← get "parameters" >>= Fields.array? q? | none
  let older ← get "older_age_bp_years" >>= q?
  let younger ← get "younger_age_bp_years" >>= q?
  let duration ← get "duration_bp_years" >>= q?
  guard (duration = older - younger ∧ 0 ≤ duration)
  let materials ← materials? get ""
  let continuation ← if present then do
      let target ← get "target_age_bp_years" >>= q?
      let elapsed ← get "extrapolation_duration_bp_years" >>= q?
      guard (target ≤ 0 ∧ elapsed = younger - target ∧ 0 ≤ elapsed)
      some <$> (do return ⟨target, elapsed, ← materials? get "transported_"⟩)
    else pure none
  return ⟨(x, y), older, younger, duration, materials, continuation⟩

private def cell? (present : Bool) (value : Value) : Option Cell := do
  let fields ← Fields.object? ["calibration_cell", "vertices"] value
  let index ← Fields.field? fields "calibration_cell" >>= Fields.natural? 65535
  let vertices ← Fields.field? fields "vertices" >>= Fields.array? (vertex? present)
  guard (!vertices.isEmpty)
  return ⟨index, vertices⟩

private def history? (present : Bool) (row : String × Value) : Option History := do
  let fields ← Fields.object? ["facies_id", "cells"] row.2
  let facies ← Fields.field? fields "facies_id" >>= text?
  let cells ← Fields.field? fields "cells" >>= Fields.array? (cell? present)
  guard ((cells.map (·.index)).Nodup)
  return ⟨row.1, facies, cells⟩

private def projection? (present : Bool) (fields : Object) : Option Projection := do
  let parameters ← Fields.field? fields "parameter_order" >>= Fields.array? text?
  guard (parameters.length = 2 ∧ parameters.Nodup)
  let histories ← Fields.field? fields "histories" >>= object? >>= List.mapM (history? present)
  guard (!histories.isEmpty)
  return ⟨parameters, histories⟩

private def removePresent (history : History) : History :=
  {history with cells := history.cells.map fun cell =>
    {cell with vertices := cell.vertices.map fun vertex => {vertex with present := none}}}

private def sameProjection (present : Bool) (first next : Projection) : Bool :=
  decide (first.parameters = next.parameters ∧
    if present then List.Perm first.histories next.histories
    else List.Perm (first.histories.map removePresent) (next.histories.map removePresent))

private def sameArms (present : Bool) (first next : Arms Projection) : Bool :=
  sameProjection present first.baseline next.baseline && sameProjection present first.changed next.changed

private def fitCell? (value : Value) : Option (Nat × List Point) := do
  let fields ← Fields.object? ["calibration_cell", "vertices"] value
  let index ← Fields.field? fields "calibration_cell" >>= Fields.natural? 65535
  let points ← Fields.field? fields "vertices" >>= Fields.array? fun vertex => do
    let [x, y] ← Fields.array? q? vertex | none
    return (x, y)
  return (index, points)

private def fitBaseline (donor : DonorContract) (chronology : String) (baseline : Projection) (value : Value) : Option Unit := do
  let fields ← object? value
  let get := Fields.field? fields
  get "format" >>= Fields.literal? donor.forecastFormat
  get "case_id" >>= Fields.literal? donor.caseId
  get "regime_cell" >>= Fields.literal? donor.regime
  get "source_scope" >>= Fields.literal? "FIT_CONTROLS_ONLY"
  get "time_axis" >>= Fields.literal? "calendar-year-BP1950"
  get "chronology_sha256" >>= Fields.literal? chronology
  let .bool false ← get "field_qualification_established" | none
  let order ← get "parameter_order" >>= Fields.array? text?
  guard (order = baseline.parameters)
  let histories ← get "histories" >>= Fields.object? (baseline.histories.map (·.id))
  guard (2 ≤ histories.length)
  for history in baseline.histories do
    let fit ← Fields.field? histories history.id >>= object?
    let support ← Fields.field? fit "fit_support" >>= Fields.array? fitCell?
    guard (support = history.cells.map fun cell => (cell.index, cell.vertices.map (·.point)))

/-- All receivers agree on the full geological projection for each arm at the
published vertices. Modern receivers also agree on their selected continuation. -/
def project (plan : Plan) (forecast : Original)
    (selected : List SelectedReceiver) : Option (List (Bool × Arms Projection)) := do
  let rows ← selected.mapM fun row => do
    let isPresent := row.slot.present
    let baseline ← projection? isPresent row.inputs.baseline
    let changed ← projection? isPresent row.inputs.changed
    return (isPresent, ⟨baseline, changed⟩)
  let (_, first) ← rows.head?
  guard (forecast.pin = plan.forecast)
  fitBaseline plan.donor plan.chronology.baseline first.baseline forecast.value
  guard (rows.all fun row => sameArms false first row.2)
  let modern := (rows.filter Prod.fst).map Prod.snd
  if let some firstModern := modern.head? then
    guard (modern.all (sameArms true firstModern))
  return rows

end GeoLean.Coupling.TimeGeologyReceiverInput
