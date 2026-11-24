import GeoLean.Coupling.PostfireRunoffRecovery
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Verify one baseline disturbance ledger and its Carbon receiver export.
The host authenticates the original signed case selection. Physical amounts
must share the selected event, burn window and accounting boundary. -/
namespace GeoLean.Carbon.R01.PostfireCarbonBudget

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Coupling

abbrev Band := ℚ × ℚ

def Contains (range : Band) (amount : ℚ) : Prop :=
  range.1 ≤ amount ∧ amount ≤ range.2

structure Ledger where
  input : Band
  emitted : Band
  retained : Band
  storage : Band

def Ledger.residual (ledger : Ledger) : Band :=
  (ledger.input.1 - ledger.emitted.2 - ledger.retained.2 - ledger.storage.2,
    ledger.input.2 - ledger.emitted.1 - ledger.retained.1 - ledger.storage.1)

inductive Decision where
  | within
  | outside
  | unresolved
  deriving DecidableEq, Repr

def classify (residual : Band) (tolerance : ℚ) : Decision :=
  if -tolerance ≤ residual.1 ∧ residual.2 ≤ tolerance then .within
  else if tolerance < residual.1 ∨ residual.2 < -tolerance then .outside
  else .unresolved

private theorem classify_within {residual : Band} {tolerance : ℚ}
    (within : classify residual tolerance = .within) :
    -tolerance ≤ residual.1 ∧ residual.2 ≤ tolerance := by
  unfold classify at within
  split at within
  · assumption
  · split at within <;> contradiction

structure Summary where
  residual : Band
  tolerance : ℚ
  decision : Decision
  deriving DecidableEq, Repr

def Ledger.summary (ledger : Ledger) (tolerance : ℚ) : Summary :=
  ⟨ledger.residual, tolerance, classify ledger.residual tolerance⟩

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  protocol : Original
  run : Original
  registration : Original
  receiver : Original
  report : Original

def Documents.pins (documents : Documents) : List String :=
  [documents.request.measuredDigest, documents.protocol.measuredDigest, documents.run.measuredDigest,
    documents.registration.measuredDigest, documents.receiver.measuredDigest, documents.report.measuredDigest]

structure Selected where
  pins : List String
  event : String

structure Parsed where
  ledger : Ledger
  burnWindow : Band
  tolerance : ℚ
  imported : Band
  reportedExport : Band
  fireSummary : Summary
  horizonSummary : Summary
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

private def matchField (first second : Value) (name : String) : Option Unit := do
  let expected ← at? first name
  let actual ← at? second name
  same (expected = actual)

private def band? (bits : Nat) (signed : Bool) : Value → Option Band
  | .array [lo, hi] => do
    let low ← rational? bits lo
    let high ← rational? bits hi
    same (low ≤ high ∧ (signed = true ∨ 0 ≤ low))
    return (low, high)
  | _ => none

private def decision? : Value → Option Decision
  | .string "WITHIN_TOLERANCE" => some .within
  | .string "OUTSIDE_TOLERANCE" => some .outside
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

private def ledger? (value : Value) : Option Ledger := do
  let fields ← object? ["input", "export", "retained", "storage_change"] value
  let get := field? fields
  return ⟨← get "input" >>= band? 96 false, ← get "export" >>= band? 96 false,
    ← get "retained" >>= band? 96 false, ← get "storage_change" >>= band? 96 true⟩

private def summary? (value : Value) : Option Summary := do
  let fields ← object? ["residual", "tolerance", "decision"] value
  return ⟨← field? fields "residual" >>= band? 4096 true, ← field? fields "tolerance" >>= rational? 96,
    ← field? fields "decision" >>= decision?⟩

private def context := ["event_id", "catchment_id", "frame", "time_epoch"]
private def sourcePins := ["protocol_sha256", "baseline_sha256", "changed_sha256", "receiver_registration_sha256"]

private def decodeCarbon (selected : Selected) (documents : Documents) (limits : Limits) : Option Parsed := do
  let request ← decodeBytes some documents.request.bytes limits
  let protocol ← decodeBytes some documents.protocol.bytes limits
  let producer ← decodeBytes some documents.run.bytes limits
  let registration ← decodeBytes some documents.registration.bytes limits
  let receiver ← decodeBytes some documents.receiver.bytes limits
  let report ← decodeBytes some documents.report.bytes limits
  let _ ← object? (["format"] ++ sourcePins) request
  at? request "format" >>= literal? "scicert-postfire-transfer-request/1"
  at? request "protocol_sha256" >>= literal? documents.protocol.measuredDigest
  at? request "baseline_sha256" >>= literal? documents.run.measuredDigest
  at? request "receiver_registration_sha256" >>= literal? documents.registration.measuredDigest
  let changed ← at? request "changed_sha256" >>= text?
  same (Graph.digestSyntax changed = true ∧ changed ∉ documents.pins)
  at? protocol "format" >>= literal? "scicert-postfire-transfer-protocol/1"
  at? protocol "event_id" >>= literal? selected.event
  let issue ← at? protocol "issue_time_s" >>= rational? 96
  let burnWindow ← at? protocol "burn_window_s"
  let (start, finish) ← band? 96 false burnWindow
  same (0 ≤ issue ∧ issue ≤ start ∧ start < finish)
  let tolerance ← at? protocol "balance_tolerances" >>= fun limits => at? limits "carbon_kg" >>= rational? 96
  same (0 ≤ tolerance)
  at? producer "format" >>= literal? "scicert-postfire-transfer-run/1"
  at? producer "role" >>= literal? "baseline"
  at? producer "protocol_sha256" >>= literal? documents.protocol.measuredDigest
  let ledger ← at? producer "fire" >>= fun fire => at? fire "carbon_kg" >>= ledger?
  let _ ← object? ["format", "protocol_sha256", "receivers", "imports"] registration
  at? registration "format" >>= literal? "scicert-postfire-receiver-registration/1"
  at? registration "protocol_sha256" >>= literal? documents.protocol.measuredDigest
  let receiverId ← at? registration "receivers" >>= fun roster => at? roster "CARBON" >>= text?
  same (receiverId ≠ "")
  let baselineImports ← at? registration "imports" >>= fun imports => at? imports "baseline"
  at? baselineImports "CARBON" >>= literal? documents.receiver.measuredDigest
  let _ ← object? (["format", "protocol_sha256", "run_sha256", "role", "case_id", "receiver_id", "rows"] ++ context)
    receiver
  at? receiver "format" >>= literal? "scicert-postfire-receiver-input/1"
  at? receiver "protocol_sha256" >>= literal? documents.protocol.measuredDigest
  at? receiver "run_sha256" >>= literal? documents.run.measuredDigest
  at? receiver "case_id" >>= literal? "CARBON"
  at? receiver "role" >>= literal? "baseline"
  at? receiver "receiver_id" >>= literal? receiverId
  let _ ← context.mapM (matchField protocol receiver)
  let .array [importedRow] ← at? receiver "rows" | none
  let _ ← object? ["window_s", "quantity", "unit", "amount"] importedRow
  at? importedRow "quantity" >>= literal? "carbon_kg"
  at? importedRow "unit" >>= literal? "kg-C"
  same (at? importedRow "window_s" = some burnWindow)
  let imported ← at? importedRow "amount" >>= band? 96 false
  at? report "format" >>= literal? "scicert-postfire-transfer-result/1"
  at? report "link_id" >>= literal? "L-FIRE-LAND-WATER-CARBON"
  at? report "request_sha256" >>= literal? documents.request.measuredDigest
  let _ ← sourcePins.mapM (matchField request report)
  let _ ← (context ++ ["issue_time_s", "burn_window_s", "fixed_inputs_sha256"]).mapM (matchField protocol report)
  let sourceStatus ← at? report "status" >>= text?
  same (sourceStatus ∈ ["OPEN", "REJECTED"])
  let exportRow ← at? report "outputs" >>= fun roles => at? roles "baseline" >>= fun role => at? role "fire"
  let reportedExport ← at? exportRow "carbon_kg" >>= band? 96 false
  let balanceRow ← at? report "balances" >>= fun roles => at? roles "baseline" >>= fun role => at? role "fire"
  let fireSummary ← at? balanceRow "carbon_kg" >>= summary?
  let horizonRow ← at? report "horizon_balances" >>= fun roles => at? roles "baseline"
  let horizonSummary ← at? horizonRow "carbon_kg" >>= summary?
  return ⟨ledger, (start, finish), tolerance, imported, reportedExport, fireSummary, horizonSummary, sourceStatus⟩

structure Checked (selected : Selected) (documents : Documents) (limits : Limits) where
  parsed : Parsed
  originals_exact : documents.pins = selected.pins
  fields_exact : decodeCarbon selected documents limits = some parsed
  route_exact : parsed.imported = parsed.ledger.emitted ∧ parsed.reportedExport = parsed.ledger.emitted
  summary_exact : parsed.fireSummary = parsed.ledger.summary parsed.tolerance ∧
    parsed.horizonSummary = parsed.fireSummary

inductive Failure where
  | originalMismatch
  | scopeRejected
  | routeMismatch
  | residualMismatch
  deriving DecidableEq, Repr

def check (selected : Selected) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  if original : documents.pins = selected.pins then
    if selected.pins.Nodup ∧ selected.pins.all Graph.digestSyntax = true then
      match decoded : decodeCarbon selected documents limits with
      | none => .error .scopeRejected
      | some parsed =>
        if route : parsed.imported = parsed.ledger.emitted ∧ parsed.reportedExport = parsed.ledger.emitted then
          if exact : parsed.fireSummary = parsed.ledger.summary parsed.tolerance ∧ parsed.horizonSummary = parsed.fireSummary then
            .ok ⟨parsed, original, decoded, route, exact⟩
          else .error .residualMismatch
        else .error .routeMismatch
    else .error .originalMismatch
  else .error .originalMismatch

/-- The received export can be used in exactly the directed residual formula
for the original burn ledger. These are simultaneous enclosure premises. -/
theorem Checked.receivingCarbonResidual_enclosed {selected documents limits}
    (checked : Checked selected documents limits) (input emitted retained storage : ℚ)
    (inputBound : Contains checked.parsed.ledger.input input) (importBound : Contains checked.parsed.imported emitted)
    (retainedBound : Contains checked.parsed.ledger.retained retained)
    (storageBound : Contains checked.parsed.ledger.storage storage) :
    Contains checked.parsed.fireSummary.residual (input - emitted - retained - storage) := by
  rw [checked.summary_exact.1]
  rw [checked.route_exact.1] at importBound
  let (start, finish) := checked.parsed.burnWindow
  let row : PostfireRunoffRecovery.Row := ⟨start, finish, input, emitted, retained, storage⟩
  let lowerUpper (range : Band) : PostfireRunoffRecovery.Band := ⟨range.1, range.2⟩
  exact PostfireRunoffRecovery.Row.residual_enclosed row
    (lowerUpper checked.parsed.ledger.input) (lowerUpper checked.parsed.ledger.emitted)
    (lowerUpper checked.parsed.ledger.retained) (lowerUpper checked.parsed.ledger.storage)
    inputBound importBound retainedBound storageBound

/-- A verified within-tolerance verdict constrains each simultaneously
enclosed realization, including a negative signed storage change. -/
theorem Checked.withinTolerance_sound {selected documents limits}
    (checked : Checked selected documents limits) (input emitted retained storage : ℚ)
    (inputBound : Contains checked.parsed.ledger.input input) (importBound : Contains checked.parsed.imported emitted)
    (retainedBound : Contains checked.parsed.ledger.retained retained)
    (storageBound : Contains checked.parsed.ledger.storage storage)
    (accepted : checked.parsed.fireSummary.decision = .within) :
    |input - emitted - retained - storage| ≤ checked.parsed.tolerance := by
  have enclosed := checked.receivingCarbonResidual_enclosed input emitted retained storage
    inputBound importBound retainedBound storageBound
  rw [checked.summary_exact.1] at enclosed accepted
  have limits := classify_within accepted
  exact abs_le.mpr ⟨limits.1.trans enclosed.1, enclosed.2.trans limits.2⟩

#print axioms Checked.receivingCarbonResidual_enclosed
#print axioms Checked.withinTolerance_sound
end GeoLean.Carbon.R01.PostfireCarbonBudget
