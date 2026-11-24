import GeoLean.Proof.ControlledStudyOriginals
import GeoLean.Wire.CanonicalEncoding
import GeoLean.Wire.Fields

/-! Original scientific-chain source and semantic request binding. Scientific
branch results and intended-use approval are separate from this binding. -/
namespace GeoLean.Proof.ScientificChainSource

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Wire.Graph
open GeoLean.Proof.ControlledStudyOriginals (Hasher Pinned)

private def text? : Value → Option String
  | .string text => if text.isEmpty then none else some text
  | _ => none

private def digest? (value : Value) : Option String := do
  let digest ← text? value
  if digestSyntax digest then some digest else none

private def withMeasurements? (keys : List String) (value : Value) :
    Option (List (String × Value) × Bool) :=
  match object? keys value with
  | some fields => some (fields, false)
  | none => do
    let fields ← object? ("measurement_binding" :: keys) value
    literal? "all-dated-and-fossil-records/v1" (← field? fields "measurement_binding")
    some (fields, true)

inductive Sampling where
  | actual | hypothetical | synthetic
  deriving DecidableEq

private def sampling? : Value → Option Sampling
  | .string "actual" => some .actual
  | .string "hypothetical" => some .hypothetical
  | .string "synthetic" => some .synthetic
  | _ => none

structure Horizon where
  id : String
  start : ℚ
  finish : ℚ
  source : String
  deriving DecidableEq

private def horizon? (bits : Nat) (value : Value) : Option Horizon := do
  let fields ← object? ["horizon_id", "start", "end", "source_digest"] value
  let id ← text? (← field? fields "horizon_id")
  let start ← rational? bits (← field? fields "start")
  let finish ← rational? bits (← field? fields "end")
  let source ← digest? (← field? fields "source_digest")
  if start < finish then some ⟨id, start, finish, source⟩ else none

structure Claim where
  id : String
  source : String
  sampling : Sampling
  target : String
  horizon : Horizon
  maximumUsefulWidth : ℚ
  allMeasurements : Bool
  deriving DecidableEq

def claim? (bits : Nat) (value : Value) : Option Claim := do
  let (fields, measurements) ← withMeasurements?
    ["request_id", "source_digest", "study_sampling", "target_id", "target_horizon", "maximum_useful_width"] value
  let id ← text? (← field? fields "request_id")
  let source ← digest? (← field? fields "source_digest")
  let sampling ← sampling? (← field? fields "study_sampling")
  let target ← text? (← field? fields "target_id")
  let horizon ← horizon? bits (← field? fields "target_horizon")
  let width ← rational? bits (← field? fields "maximum_useful_width")
  if 0 ≤ width then some ⟨id, source, sampling, target, horizon, width, measurements⟩ else none

def sourceClaim? (value : Value) : Option Value := do
  let fields ← object? ["format", "request", "coupled_physics", "chronology_observations",
    "fossil_observations", "historical_identification", "dependency_edges", "scale_maps", "uncertainties", "reward"] value
  literal? "scicert-scientific-chain/0.1" (← field? fields "format")
  field? fields "request"

structure Request where
  source : String
  claim : Value
  allMeasurements : Bool

def request? (value : Value) : Option Request := do
  let (fields, measurements) ← withMeasurements? ["format", "source", "claim"] value
  literal? "scicert-w48-scientific-chain-semantic-request/0.1" (← field? fields "format")
  some ⟨← digest? (← field? fields "source"), ← field? fields "claim", measurements⟩

structure Checked (hash : Hasher) (selectedRequest : String) (source request : List UInt8)
    (limits : Limits) (bits : Nat) where
  embedded : Value
  declared : Request
  claim : Claim
  canonicalClaim : List UInt8
  sourceRead : decodeBytes sourceClaim? source limits = some embedded
  requestRead : decodeBytes request? request limits = some declared
  sourcePinned : Pinned hash source declared.source
  requestPinned : Pinned hash request selectedRequest
  embeddedCanonical : (Canonical.canonicalEncode embedded limits).toOption = some canonicalClaim
  declaredCanonical : (Canonical.canonicalEncode declared.claim limits).toOption = some canonicalClaim
  embeddedClaimRead : claim? bits embedded = some claim
  claimRead : claim? bits declared.claim = some claim

/-- Select the original request by a separate verifier-owned pin before
    comparing the complete canonical claim carried by both documents. -/
def bind (hash : Hasher) (selectedRequest : String) (source request : List UInt8)
    (limits : Limits) (bits : Nat) : Option (Checked hash selectedRequest source request limits bits) := do
  let .isTrue requestPinned := inferInstanceAs (Decidable (Pinned hash request selectedRequest)) | none
  let ⟨declared, requestRead⟩ ← (decodeBytes request? request limits).attach
  let .isTrue sourcePinned := inferInstanceAs (Decidable (Pinned hash source declared.source)) | none
  let ⟨embedded, sourceRead⟩ ← (decodeBytes sourceClaim? source limits).attach
  let ⟨canonical, embeddedCanonical⟩ ← (Canonical.canonicalEncode embedded limits).toOption.attach
  let .isTrue declaredCanonical := inferInstanceAs
    (Decidable ((Canonical.canonicalEncode declared.claim limits).toOption = some canonical)) | none
  let ⟨claim, claimRead⟩ ← (claim? bits declared.claim).attach
  let .isTrue embeddedClaimRead := inferInstanceAs (Decidable (claim? bits embedded = some claim)) | none
  some ⟨embedded, declared, claim, canonical, sourceRead, requestRead, sourcePinned,
    requestPinned, embeddedCanonical, declaredCanonical, embeddedClaimRead, claimRead⟩

def Checked.requiresMeasurements {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) : Bool :=
  checked.declared.allMeasurements || checked.claim.allMeasurements

theorem Checked.source_meaning {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) :
    Pinned hash source checked.declared.source ∧ Pinned hash request selected ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      sourceClaim? document = some checked.embedded) ∧
    (∃ document, Grammar.ByteDocument request document ∧ Grammar.Admissible limits request document ∧
      request? document = some checked.declared) ∧
    claim? bits checked.embedded = some checked.claim ∧
    claim? bits checked.declared.claim = some checked.claim ∧
    (Canonical.canonicalEncode checked.embedded limits).toOption = some checked.canonicalClaim ∧
    (Canonical.canonicalEncode checked.declared.claim limits).toOption = some checked.canonicalClaim :=
  ⟨checked.sourcePinned, checked.requestPinned, decodeBytes_sound checked.sourceRead,
    decodeBytes_sound checked.requestRead, checked.embeddedClaimRead, checked.claimRead,
    checked.embeddedCanonical, checked.declaredCanonical⟩

theorem Checked.measurement_requirement {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) :
    checked.requiresMeasurements = true ↔
      checked.declared.allMeasurements = true ∨ checked.claim.allMeasurements = true :=
  Bool.or_eq_true_iff

#print axioms Checked.source_meaning
#print axioms Checked.measurement_requirement

end GeoLean.Proof.ScientificChainSource
