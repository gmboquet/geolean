import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes
import Mathlib.Algebra.Order.Ring.Rat

/-! One exact dewatering change and its conditional receiver drainage response.
The host authenticates the prospectively adopted route, measured reads and
physical enclosure premises. Receiver outflow and transferred dewatering
are independently retained magnitudes. -/
namespace GeoLean.Minerals.R03.DirectedDrainageResponse

open GeoLean.Wire GeoLean.Wire.Fields

abbrev Band := ℚ × ℚ

def Contains (enclosure : Band) (value : ℚ) : Prop :=
  enclosure.1 ≤ value ∧ value ≤ enclosure.2

def difference (before after : Band) : Band :=
  (after.1 - before.2, after.2 - before.1)

structure Row where
  excavation : ℚ
  injection : ℚ
  dewatering : ℚ
  received : Band
  drainage : Band

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  protocol : Original
  baseline : Original
  changed : Original
  routeSelection : Original
  route : Original
  baselineIntake : Original
  changedIntake : Original
  report : Original

def Documents.pins (documents : Documents) : List String :=
  [documents.request.measuredDigest, documents.protocol.measuredDigest, documents.baseline.measuredDigest,
    documents.changed.measuredDigest, documents.routeSelection.measuredDigest, documents.route.measuredDigest,
    documents.baselineIntake.measuredDigest, documents.changedIntake.measuredDigest, documents.report.measuredDigest]

structure Selected where
  pins : List String
  operationId : String
  changedIndex : Nat

structure Parsed where
  window : Band
  baseline : Row
  changed : Row
  report : Band
  sourceStatus : String

private def at? (value : Value) (name : String) : Option Value :=
  match value with
  | .object fields => field? fields name
  | _ => none

private def same (p : Prop) [Decidable p] : Option Unit :=
  if p then some () else none

private def text? : Value → Option String
  | .string s => some s
  | _ => none

private def digest? (value : Value) : Option String := do
  let digest ← text? value
  same (Graph.digestSyntax digest = true)
  return digest

private def matchField (first second : Value) (name : String) : Option Unit := do
  let expected ← at? first name
  let actual ← at? second name
  same (Canonical.normalize expected = Canonical.normalize actual)

private def band? (bits : Nat) (signed : Bool) : Value → Option Band
  | .array [lo, hi] => do
    let lower ← rational? bits lo
    let upper ← rational? bits hi
    same (lower ≤ upper ∧ (signed = true ∨ 0 ≤ lower))
    return (lower, upper)
  | _ => none

private def canonicalDocument (original : Original) (limits : Limits) : Option Value := do
  let value ← decodeBytes some original.bytes limits
  same (Canonical.candidate value = original.bytes)
  return value

private def contiguous : List Band → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a.2 == b.1 && contiguous (b :: rest)

private def scopeKeys := ["source_case", "operation_id", "water_receiver_id", "carbon_receiver_id",
  "frame", "time_epoch", "contaminant_id"]

private def runRows (document : Value) (protocolPin role : String) (windows : List Value) :
    Option (List Row) := do
  let _ ← object? ["format", "protocol_sha256", "role", "segments"] document
  at? document "format" >>= literal? "scicert-extraction-water-intervention-run/1"
  at? document "protocol_sha256" >>= literal? protocolPin
  at? document "role" >>= literal? role
  let .array rawRows ← at? document "segments" | none
  same (rawRows.length = windows.length)
  (windows.zip rawRows).mapM fun (window, raw) => do
    let _ ← object? ["window_s", "operations", "water", "contaminant", "carbon", "state"] raw
    same (at? raw "window_s" = some window)
    let operations ← at? raw "operations" >>=
      object? ["oil_production_m3", "excavated_mass_kg", "injection_m3", "dewatering_m3"]
    let read := field? operations
    let inactive ← read "oil_production_m3" >>= rational? 96
    let excavation ← read "excavated_mass_kg" >>= rational? 96
    let injection ← read "injection_m3" >>= rational? 96
    let dewatering ← read "dewatering_m3" >>= rational? 96
    same (inactive = 0 ∧ 0 ≤ excavation ∧ 0 ≤ injection ∧ 0 ≤ dewatering)
    let water ← at? raw "water"
    let received ← at? water "received_dewatering_m3" >>= band? 96 false
    let drainage ← at? water "receiver_out_m3" >>= band? 96 false
    return ⟨excavation, injection, dewatering, received, drainage⟩

private def transferKeys := ["quantity", "unit", "direction"]

private def transfer? (document : Value) : Option Unit := do
  at? document "quantity" >>= literal? "dewatering_m3"
  at? document "unit" >>= literal? "m3"
  at? document "direction" >>= literal? "SOURCE_TO_RECEIVER"

private def intake (document route scope : Value) (requestPin routePin runPin role : String)
    (windows : List Value) (runs : List Row) : Option Unit := do
  let _ ← object? ["format", "extraction_request_sha256", "route_sha256", "run_sha256", "role",
    "receiver_case_id", "receiver_id", "receiver_boundary_id", "scope", "rows"] document
  at? document "format" >>= literal? "scicert-extraction-water-dewatering-receiver-input/1"
  at? document "extraction_request_sha256" >>= literal? requestPin
  at? document "route_sha256" >>= literal? routePin
  at? document "run_sha256" >>= literal? runPin
  at? document "role" >>= literal? role
  at? document "receiver_case_id" >>= literal? "FLOODING"
  let receiver ← at? scope "water_receiver_id" >>= text?
  at? document "receiver_id" >>= literal? receiver
  matchField route document "receiver_boundary_id"
  same (at? document "scope" = some scope)
  let .array rows ← at? document "rows" | none
  same (rows.length = windows.length)
  let _ ← ((windows.zip runs).zip rows).mapM fun ((window, run), row) => do
    let _ ← object? (["window_s", "amount_m3"] ++ transferKeys) row
    transfer? row
    same (at? row "window_s" = some window)
    let amount ← at? row "amount_m3" >>= band? 96 false
    same (amount = run.received)
  return ()

private def decodeScope (selected : Selected) (documents : Documents) (limits : Limits) : Option Parsed := do
  let request ← decodeBytes some documents.request.bytes limits
  let protocol ← decodeBytes some documents.protocol.bytes limits
  let baseline ← decodeBytes some documents.baseline.bytes limits
  let changed ← decodeBytes some documents.changed.bytes limits
  let selection ← canonicalDocument documents.routeSelection limits
  let route ← canonicalDocument documents.route limits
  let baselineIntake ← canonicalDocument documents.baselineIntake limits
  let changedIntake ← canonicalDocument documents.changedIntake limits
  let report ← decodeBytes some documents.report.bytes limits
  let _ ← object? ["format", "protocol_sha256", "baseline_sha256", "changed_sha256"] request
  at? request "format" >>= literal? "scicert-extraction-water-intervention-request/1"
  at? request "protocol_sha256" >>= literal? documents.protocol.measuredDigest
  at? request "baseline_sha256" >>= literal? documents.baseline.measuredDigest
  at? request "changed_sha256" >>= literal? documents.changed.measuredDigest
  at? protocol "format" >>= literal? "scicert-extraction-water-intervention-protocol/1"
  at? protocol "source_case" >>= literal? "MINERALS"
  at? protocol "operation_id" >>= literal? selected.operationId
  let fixed ← at? protocol "fixed_inputs_sha256" >>= digest?
  let field ← at? protocol "field_protocol_sha256" >>= digest?
  same ((fixed :: field :: documents.pins).Nodup)
  let .array windows ← at? protocol "windows_s" | none
  let bounds ← windows.mapM (band? 96 false)
  same (windows.length ≤ 128 ∧ contiguous bounds = true ∧
    bounds.all (fun row => decide (row.1 < row.2)) = true)
  let selectedWindow ← bounds[selected.changedIndex]?
  let intervention ← at? protocol "intervention"
  let change := .array [.integer (Int.ofNat selected.changedIndex)]
  let _ ← object? ["operation", "window_indices"] intervention
  at? intervention "operation" >>= literal? "dewatering_m3"
  same (at? intervention "window_indices" = some change)
  let old ← runRows baseline documents.protocol.measuredDigest "baseline" windows
  let new ← runRows changed documents.protocol.measuredDigest "changed" windows
  let _ ← (old.zip new).zipIdx.mapM fun ((before, after), index) =>
    same (before.excavation = after.excavation ∧ before.injection = after.injection ∧
      (if index = selected.changedIndex then before.dewatering ≠ after.dewatering else before.dewatering = after.dewatering))
  let before ← old[selected.changedIndex]?
  let after ← new[selected.changedIndex]?
  let _ ← object? ["format", "extraction_request_sha256", "route_sha256", "receiver_inputs"] selection
  at? selection "format" >>= literal? "scicert-extraction-water-receiver-selection/1"
  at? selection "extraction_request_sha256" >>= literal? documents.request.measuredDigest
  at? selection "route_sha256" >>= literal? documents.route.measuredDigest
  let intakes ← at? selection "receiver_inputs" >>= object? ["baseline", "changed"]
  field? intakes "baseline" >>= literal? documents.baselineIntake.measuredDigest
  field? intakes "changed" >>= literal? documents.changedIntake.measuredDigest
  let _ ← object? (["format", "protocol_sha256", "scope", "windows_s", "source_boundary_id", "receiver_boundary_id"]
    ++ transferKeys) route
  at? route "format" >>= literal? "scicert-extraction-water-dewatering-route/1"
  at? route "protocol_sha256" >>= literal? documents.protocol.measuredDigest
  transfer? route
  matchField protocol route "windows_s"
  let sourceBoundary ← at? route "source_boundary_id" >>= text?
  let receiverBoundary ← at? route "receiver_boundary_id" >>= text?
  same (sourceBoundary ≠ "" ∧ receiverBoundary ≠ "" ∧ sourceBoundary ≠ receiverBoundary)
  let scope ← at? route "scope"
  let _ ← object? scopeKeys scope
  let _ ← scopeKeys.mapM fun key => do
    let value ← at? scope key >>= text?
    same (0 < value.length ∧ value.length ≤ 128)
    matchField protocol scope key
  intake baselineIntake route scope documents.request.measuredDigest documents.route.measuredDigest
    documents.baseline.measuredDigest "baseline" windows old
  intake changedIntake route scope documents.request.measuredDigest documents.route.measuredDigest
    documents.changed.measuredDigest "changed" windows new
  at? report "format" >>= literal? "scicert-extraction-water-intervention-result/1"
  at? report "link_id" >>= literal? "L-EXTRACTION-WATER"
  at? report "request_sha256" >>= literal? documents.request.measuredDigest
  let _ ← ["protocol_sha256", "baseline_sha256", "changed_sha256"].mapM (matchField request report)
  let _ ← (scopeKeys ++ ["fixed_inputs_sha256", "field_protocol_sha256", "windows_s", "intervention"]).mapM
    (matchField protocol report)
  same (at? report "changed_window_indices" = some change)
  let status ← at? report "status" >>= text?
  same (status ∈ ["OPEN", "REJECTED"])
  let .array segments ← at? report "segments" | none
  same (segments.length = windows.length)
  let _ ← (windows.zip segments).mapM fun (window, row) => same (at? row "window_s" = some window)
  let segment ← segments[selected.changedIndex]?
  let reported ← at? segment "predicted_delta" >>= fun endpoints => at? endpoints "receiver_drainage_m3" >>= band? 4096 true
  return ⟨selectedWindow, before, after, reported, status⟩

structure Checked (selected : Selected) (documents : Documents) (limits : Limits) where
  parsed : Parsed
  originals_exact : documents.pins = selected.pins
  scope_exact : decodeScope selected documents limits = some parsed
  response_exact : parsed.report = difference parsed.baseline.drainage parsed.changed.drainage

inductive Failure where
  | originalMismatch
  | scopeRejected
  | responseMismatch
  deriving DecidableEq, Repr

def check (selected : Selected) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  if original : documents.pins = selected.pins then
    if selected.pins.Nodup ∧ selected.pins.all Graph.digestSyntax = true then
      match decoded : decodeScope selected documents limits with
      | none => .error .scopeRejected
      | some parsed =>
        if exact : parsed.report = difference parsed.baseline.drainage parsed.changed.drainage then
          .ok ⟨parsed, original, decoded, exact⟩
        else .error .responseMismatch
    else .error .originalMismatch
  else .error .originalMismatch

/-- The two simultaneously enclosed outlet quantities determine the
response. The dewatering amount is retained independently. -/
theorem Checked.drainageResponse_enclosed {selected documents limits}
    (checked : Checked selected documents limits) {before after : ℚ}
    (baseline : Contains checked.parsed.baseline.drainage before)
    (changed : Contains checked.parsed.changed.drainage after) :
    Contains checked.parsed.report (after - before) := by
  rw [checked.response_exact]
  exact ⟨sub_le_sub changed.1 baseline.2, sub_le_sub changed.2 baseline.1⟩

theorem Checked.strictIncrease_sound {selected documents limits}
    (checked : Checked selected documents limits) {before after : ℚ}
    (baseline : Contains checked.parsed.baseline.drainage before)
    (changed : Contains checked.parsed.changed.drainage after)
    (positive : 0 < checked.parsed.report.1) : before < after :=
  sub_pos.mp (positive.trans_le (checked.drainageResponse_enclosed baseline changed).1)

#print axioms Checked.drainageResponse_enclosed
#print axioms Checked.strictIncrease_sound
end GeoLean.Minerals.R03.DirectedDrainageResponse
