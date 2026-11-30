import GeoLean.Wire.Fields

/-! Check the version-two formal request's endpoint roster against the
independently selected Time–Geology map. The host measures the map's byte
identity. This check covers prepared source scope and endpoint roles. -/
namespace GeoLean.Coupling.TimeGeologyRegimeRoster

open GeoLean.Wire

structure Endpoint where
  caseId : String
  regime : String
  nativeTask : String
  charterTask : String
  deriving DecidableEq, Repr

private def object? : Value → Option (List (String × Value))
  | .object fields => some fields
  | _ => none

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def mapEndpoint? (value : Value) : Option Endpoint := do
  let fields ← Fields.object?
    ["pilot", "regime", "native_task", "delivery_owner", "charter_task", "retained_original_role", "native_result"] value
  let get := Fields.field? fields
  return ⟨← get "pilot" >>= text?, ← get "regime" >>= text?,
    ← get "native_task" >>= text?, ← get "charter_task" >>= text?⟩

private def receipt? (role : String) (value : Value) : Option Endpoint := do
  let fields ← Fields.object?
    ["role", "pilot", "regime", "task", "selected_original_sha256", "signed_adoption"] value
  let get := Fields.field? fields
  get "role" >>= Fields.literal? role
  return ⟨← get "pilot" >>= text?, ← get "regime" >>= text?,
    ← get "task" >>= text?, ← get "signed_adoption" >>= text?⟩

/-- The first slot is upstream. Every downstream slot retains its independently
registered case and regime pair, native task and charter. -/
def replay (mapPin : String) (linkMap request : Value) : Option (List Endpoint) := do
  let mapFields ← object? linkMap
  let mapField := Fields.field? mapFields
  mapField "format" >>= Fields.literal? "scicert-implementation-task-handoff/1"
  mapField "task_id" >>= Fields.literal? "L-TIME-GEOLOGY-MAP"
  mapField "link" >>= Fields.literal? "L-TIME-GEOLOGY"
  let upstream ← mapField "upstream" >>= mapEndpoint?
  let downstream ← mapField "downstream" >>= Fields.array? mapEndpoint?
  let expected := upstream :: downstream
  guard (!downstream.isEmpty)
  guard ((expected.map fun endpoint => (endpoint.caseId, endpoint.regime)).Nodup)

  let requestFields ← object? request
  let requestField := Fields.field? requestFields
  requestField "format" >>= Fields.literal? "scicert-formal-proof-request/1"
  requestField "task_id" >>= Fields.literal? "PROOF-REQUEST-L-TIME-GEOLOGY"
  requestField "interface" >>= Fields.literal? "L-TIME-GEOLOGY"
  let wire ← requestField "wire" >>= object?
  let link ← Fields.field? wire "chronology_link" >>= object?
  Fields.field? link "request_format" >>= Fields.literal? "scicert-time-geology-transfer-request/2"
  Fields.field? link "link_map_sha256" >>= Fields.literal? mapPin
  let identityFields ← Fields.field? link "receiver_identity_fields" >>= Fields.array? text?
  guard (identityFields = ["case_id", "regime_cell"])
  let .array (source :: receivers) ← requestField "required_receipts" | none
  let selectedSource ← receipt? "upstream" source
  let selectedReceivers ← receivers.mapM (receipt? "downstream")
  guard (selectedSource :: selectedReceivers = expected)
  return expected

end GeoLean.Coupling.TimeGeologyRegimeRoster
