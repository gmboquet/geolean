import GeoLean.Proof.ControlledStudyOriginals
import GeoLean.Wire.CanonicalEncoding
import GeoLean.Wire.Fields
import Mathlib.Data.List.Dedup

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

private def sourceFields? (value : Value) : Option (List (String × Value)) := do
  let fields ← object? ["format", "request", "coupled_physics", "chronology_observations",
    "fossil_observations", "historical_identification", "dependency_edges", "scale_maps", "uncertainties", "reward"] value
  literal? "scicert-scientific-chain/0.1" (← field? fields "format")
  some fields

def sourceClaim? (value : Value) : Option Value := do
  field? (← sourceFields? value) "request"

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

structure Uncertainty where
  id : String
  source : String
  sharedGroup : String
  deriving DecidableEq

structure Uncertainties where
  numerical : Uncertainty
  closure : Uncertainty
  chronology : Uncertainty
  measurement : Uncertainty
  sampling : Uncertainty
  structural : Uncertainty
  deriving DecidableEq

def Uncertainties.channels (rows : Uncertainties) : List Uncertainty :=
  [rows.numerical, rows.closure, rows.chronology, rows.measurement, rows.sampling, rows.structural]

def Uncertainties.groups (rows : Uncertainties) : List String :=
  (rows.channels.map Uncertainty.sharedGroup).dedup

theorem Uncertainties.groups_preserve (rows : Uncertainties) :
    rows.groups.Nodup ∧ ∀ group,
      group ∈ rows.groups ↔ ∃ row ∈ rows.channels, row.sharedGroup = group := by
  refine ⟨List.nodup_dedup _, fun group => ?_⟩
  simp only [groups, List.mem_dedup, List.mem_map]

private def uncertainty? (value : Value) : Option Uncertainty := do
  let fields ← object? ["uncertainty_id", "source_digest", "shared_error_group"] value
  some ⟨← text? (← field? fields "uncertainty_id"), ← digest? (← field? fields "source_digest"),
    ← text? (← field? fields "shared_error_group")⟩

private def uncertainties? (value : Value) : Option Uncertainties := do
  let fields ← object? ["numerical", "closure", "chronology", "measurement", "sampling", "structural"] value
  some ⟨← uncertainty? (← field? fields "numerical"), ← uncertainty? (← field? fields "closure"),
    ← uncertainty? (← field? fields "chronology"), ← uncertainty? (← field? fields "measurement"),
    ← uncertainty? (← field? fields "sampling"), ← uncertainty? (← field? fields "structural")⟩

structure UncertaintySources where
  coupledPhysics : String
  chronology : String
  measurement : String
  sampling : String
  structural : String
  deriving DecidableEq

def UncertaintySources.channels (sources : UncertaintySources) : List String :=
  [sources.coupledPhysics, sources.coupledPhysics, sources.chronology, sources.measurement,
    sources.sampling, sources.structural]

private def lookup? (value : Value) (key : String) : Option Value :=
  match value with
  | .object fields => field? fields key
  | _ => none

private def uniqueRecord? (value : Value) (key : String) (id : String) : Option Value := do
  let entries ← array? some value
  match entries.filter (fun entry => (lookup? entry key).bind text? == some id) with
  | [matched] => some matched
  | _ => none

private def canonicalDigest? (hash : Hasher) (limits : Limits) (value : Value) : Option String := do
  let canonical ← (Canonical.canonicalEncode value limits).toOption
  digest? (.string (hash canonical))

private def chronologySource? (hash : Hasher) (limits : Limits) (remap dated : Value) : Option String := do
  let keys := ["dated_control_id", "inference_date_id", "scale", "offset"]
  let fields ← object? ("source_digest" :: keys) remap
  let controlId ← text? (← field? fields "dated_control_id")
  let control ← uniqueRecord? (← lookup? dated "dated_controls") "control_id" controlId
  let source ← canonicalDigest? hash limits (.object [
    ("format", .string "scicert-chronology-remap-source/0.1"), ("dated_control", control),
    ("remap", .object (fields.filter (fun entry => entry.1 != "source_digest")))])
  let declared ← digest? (← field? fields "source_digest")
  if declared = source then some source else none

/-- Independently measure the canonical branch originals and the specified
    chronology, sampling and structural preimages. A valid digest is required
    for every role, including roles shared across uncertainty channels. -/
def uncertaintyProjection? (hash : Hasher) (limits : Limits) (value : Value) :
    Option (Uncertainties × UncertaintySources) := do
  let fields ← sourceFields? value
  let rows ← uncertainties? (← field? fields "uncertainties")
  let physics ← field? fields "coupled_physics"
  let dated ← field? fields "chronology_observations"
  let fossils ← field? fields "fossil_observations"
  let identification ← field? fields "historical_identification"
  let maps ← object? ["forcing", "chronology", "fossil"] (← field? fields "scale_maps")
  let chronology ← chronologySource? hash limits (← field? maps "chronology") dated
  let fossilMap ← field? maps "fossil"
  let fossilId ← text? (← lookup? fossilMap "fossil_observation_id")
  let fossil ← uniqueRecord? (← lookup? fossils "observations") "observation_id" fossilId
  let measurement ← digest? (← lookup? fossil "source_digest")
  let physicsDigest ← canonicalDigest? hash limits physics
  let datedDigest ← canonicalDigest? hash limits dated
  let fossilDigest ← canonicalDigest? hash limits fossils
  let identificationDigest ← canonicalDigest? hash limits identification
  let request ← field? fields "request"
  let sampling ← canonicalDigest? hash limits (.object [
    ("format", .string "scicert-study-sampling-source/0.1"), ("request", request),
    ("supporting_document_digests", .object [("coupled-physics", .string physicsDigest),
      ("dated-chronology", .string datedDigest), ("fossil-observations", .string fossilDigest),
      ("historical-identification", .string identificationDigest)])])
  let worlds ← lookup? identification "worlds"
  let claim ← lookup? identification "claim"
  let structural ← canonicalDigest? hash limits (.object [
    ("format", .string "scicert-structural-uncertainty-source/0.1"), ("worlds", worlds),
    ("claim", claim), ("fossil_remap", fossilMap)])
  some (rows, ⟨physicsDigest, chronology, measurement, sampling, structural⟩)

structure CheckedUncertainties {hash selected source request limits bits}
    (_checked : Checked hash selected source request limits bits) where
  rows : Uncertainties
  sources : UncertaintySources
  original : decodeBytes (uncertaintyProjection? hash limits) source limits = some (rows, sources)
  matched : rows.channels.map Uncertainty.source = sources.channels

def Checked.bindUncertainties {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) : Option (CheckedUncertainties checked) := do
  let ⟨(rows, sources), original⟩ ← (decodeBytes (uncertaintyProjection? hash limits) source limits).attach
  let .isTrue matched := inferInstanceAs (Decidable (rows.channels.map Uncertainty.source = sources.channels)) | none
  some ⟨rows, sources, original, matched⟩

theorem CheckedUncertainties.source_meaning {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} (binding : CheckedUncertainties checked) :
    Pinned hash source checked.declared.source ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      uncertaintyProjection? hash limits document = some (binding.rows, binding.sources)) ∧
    binding.rows.channels.map Uncertainty.source = binding.sources.channels ∧
    binding.rows.groups.Nodup ∧ ∀ group,
      group ∈ binding.rows.groups ↔ ∃ row ∈ binding.rows.channels, row.sharedGroup = group :=
  ⟨checked.sourcePinned, decodeBytes_sound binding.original, binding.matched, binding.rows.groups_preserve⟩

#print axioms Checked.source_meaning
#print axioms Checked.measurement_requirement
#print axioms Uncertainties.groups_preserve
#print axioms CheckedUncertainties.source_meaning

end GeoLean.Proof.ScientificChainSource
