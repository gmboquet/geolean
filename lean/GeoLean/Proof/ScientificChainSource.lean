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

inductive SupportRole where
  | physics | chronology | fossils | identification
  deriving DecidableEq

def SupportRole.roster : List SupportRole := [.physics, .chronology, .fossils, .identification]

def SupportRole.name : SupportRole → String
  | .physics => "coupled-physics"
  | .chronology => "dated-chronology"
  | .fossils => "fossil-observations"
  | .identification => "historical-identification"

private def SupportRole.sourceField : SupportRole → String
  | .physics => "coupled_physics"
  | .chronology => "chronology_observations"
  | .fossils => "fossil_observations"
  | .identification => "historical_identification"

structure SupportDocuments where
  physics : Value
  chronology : Value
  fossils : Value
  identification : Value

private def supportDocuments? (fields : List (String × Value)) : Option SupportDocuments := do
  some ⟨← field? fields SupportRole.physics.sourceField, ← field? fields SupportRole.chronology.sourceField,
    ← field? fields SupportRole.fossils.sourceField, ← field? fields SupportRole.identification.sourceField⟩

structure SupportDigests where
  physics : String
  chronology : String
  fossils : String
  identification : String

def SupportDigests.get (digests : SupportDigests) : SupportRole → String
  | .physics => digests.physics
  | .chronology => digests.chronology
  | .fossils => digests.fossils
  | .identification => digests.identification

private def SupportDocuments.measure (documents : SupportDocuments) (hash : Hasher) (limits : Limits) :
    Option SupportDigests := do
  some ⟨← canonicalDigest? hash limits documents.physics, ← canonicalDigest? hash limits documents.chronology,
    ← canonicalDigest? hash limits documents.fossils, ← canonicalDigest? hash limits documents.identification⟩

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
  let documents ← supportDocuments? fields
  let digests ← documents.measure hash limits
  let maps ← object? ["forcing", "chronology", "fossil"] (← field? fields "scale_maps")
  let chronology ← chronologySource? hash limits (← field? maps "chronology") documents.chronology
  let fossilMap ← field? maps "fossil"
  let fossilId ← text? (← lookup? fossilMap "fossil_observation_id")
  let fossil ← uniqueRecord? (← lookup? documents.fossils "observations") "observation_id" fossilId
  let measurement ← digest? (← lookup? fossil "source_digest")
  let request ← field? fields "request"
  let supporting := .object (SupportRole.roster.map fun role => (role.name, .string (digests.get role)))
  let sampling ← canonicalDigest? hash limits (.object [
    ("format", .string "scicert-study-sampling-source/0.1"), ("request", request),
    ("supporting_document_digests", supporting)])
  let worlds ← lookup? documents.identification "worlds"
  let claim ← lookup? documents.identification "claim"
  let structural ← canonicalDigest? hash limits (.object [
    ("format", .string "scicert-structural-uncertainty-source/0.1"), ("worlds", worlds),
    ("claim", claim), ("fossil_remap", fossilMap)])
  some (rows, ⟨digests.physics, chronology, measurement, sampling, structural⟩)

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

structure Dependency where
  id : String
  role : SupportRole
  document : String
  sharedGroups : List String
  deriving DecidableEq

private def dependency? (value : Value) : Option Dependency := do
  let fields ← object? ["dependency_id", "role", "document_digest", "shared_error_groups"] value
  let id ← text? (← field? fields "dependency_id")
  let name ← text? (← field? fields "role")
  let role ← SupportRole.roster.find? (fun role => role.name == name)
  let document ← digest? (← field? fields "document_digest")
  let groups ← array? text? (← field? fields "shared_error_groups")
  if groups ≠ [] ∧ groups.Nodup then
    some ⟨id, role, document, groups.mergeSort (· ≤ ·)⟩
  else none

def dependencyProjection? (hash : Hasher) (limits : Limits) (value : Value) :
    Option (SupportDigests × List Dependency) := do
  let fields ← sourceFields? value
  let originals ← supportDocuments? fields
  let measured ← originals.measure hash limits
  let .array edges ← field? fields "dependency_edges" | none
  if edges ≠ [] ∧ edges.length ≤ 256 then
    some (measured, ← edges.mapM dependency?)
  else none

structure CheckedDependencies {hash selected source request limits bits}
    (_checked : Checked hash selected source request limits bits) where
  measured : SupportDigests
  originalEdges : List Dependency
  original : decodeBytes (dependencyProjection? hash limits) source limits = some (measured, originalEdges)
  digestsMatch : originalEdges.all (fun edge => edge.document == measured.get edge.role) = true
  allRoles : SupportRole.roster.all (fun role => originalEdges.any (fun edge => edge.role == role)) = true

def Checked.bindDependencies {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) : Option (CheckedDependencies checked) := do
  let ⟨(measured, edges), original⟩ ← (decodeBytes (dependencyProjection? hash limits) source limits).attach
  if digests : edges.all (fun edge => edge.document == measured.get edge.role) then
    if roles : SupportRole.roster.all (fun role => edges.any (fun edge => edge.role == role)) then
      some ⟨measured, edges, original, digests, roles⟩
    else none
  else none

def CheckedDependencies.edges {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} (bound : CheckedDependencies checked) :
    List Dependency := bound.originalEdges.dedup

def CheckedDependencies.sharedGroups {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} (bound : CheckedDependencies checked) : List String :=
  (bound.edges.flatMap Dependency.sharedGroups).dedup

theorem CheckedDependencies.source_meaning {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} (bound : CheckedDependencies checked) :
    Pinned hash source checked.declared.source ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      dependencyProjection? hash limits document = some (bound.measured, bound.originalEdges)) ∧
    (∀ edge ∈ bound.edges, edge.document = bound.measured.get edge.role) ∧
    (∀ role : SupportRole, ∃ edge ∈ bound.edges, edge.role = role) ∧
    bound.edges.Nodup ∧
    (∀ edge, edge ∈ bound.edges ↔ edge ∈ bound.originalEdges) ∧
    bound.sharedGroups.Nodup ∧
    (∀ group, group ∈ bound.sharedGroups ↔ ∃ edge ∈ bound.originalEdges, group ∈ edge.sharedGroups) := by
  refine ⟨checked.sourcePinned, decodeBytes_sound bound.original, ?_, ?_, List.nodup_dedup _,
    fun _ => List.mem_dedup, List.nodup_dedup _, ?_⟩
  · intro edge member
    exact beq_iff_eq.mp (List.all_eq_true.mp bound.digestsMatch edge (List.mem_dedup.mp member))
  · intro role
    have member : role ∈ SupportRole.roster := by cases role <;> simp [SupportRole.roster]
    obtain ⟨edge, belongs, same⟩ := List.any_eq_true.mp (List.all_eq_true.mp bound.allRoles role member)
    exact ⟨edge, List.mem_dedup.mpr belongs, beq_iff_eq.mp same⟩
  · intro group
    simp only [sharedGroups, List.mem_dedup, List.mem_flatMap, edges]

structure StageErrors where
  closureDefect : ℚ
  roundoff : ℚ
  deriving DecidableEq

private structure ForcingStage where
  start : ℚ
  finish : ℚ
  steps : Nat
  fastStates : List ℚ
  errors : StageErrors

private def nonnegative? (bits : Nat) (value : Value) : Option ℚ := do
  let number ← rational? bits value
  if 0 ≤ number then some number else none

private def forcingStage? (bits : Nat) (value : Value) : Option ForcingStage := do
  let fields ← object? ["stage_digest", "state_digest", "start", "end", "micro_steps", "slow_state",
    "fast_states", "defect_bound", "roundoff_bound"] value
  let start ← rational? bits (← field? fields "start")
  let finish ← rational? bits (← field? fields "end")
  let steps ← natural? 64 (← field? fields "micro_steps")
  let .array original ← field? fields "fast_states" | none
  unless start < finish && steps > 0 && original.length == steps + 1 do none
  let states ← original.mapM (rational? bits)
  let closure ← nonnegative? bits (← field? fields "defect_bound")
  let roundoff ← nonnegative? bits (← field? fields "roundoff_bound")
  some ⟨start, finish, steps, states, ⟨closure, roundoff⟩⟩

private def forcingHorizon? (start : ℚ) : List ForcingStage → Option ℚ
  | [] => some start
  | stage :: rest => if stage.start = start then forcingHorizon? stage.finish rest else none

structure ForcingCoordinate where
  stage : Nat
  microState : Nat
  deriving DecidableEq

structure ForcingEndpoint where
  coordinate : ForcingCoordinate
  time : ℚ
  fastState : ℚ
  observationForcing : ℚ
  observationSource : String
  measuredSource : String

private def forcingEndpoint? (hash : Hasher) (limits : Limits) (bits : Nat) (role : String)
    (rawMap reference observation : Value) (stages : List (Value × ForcingStage)) : Option ForcingEndpoint := do
  let fields ← object? ["stage_index", "micro_state_index"] reference
  let index ← natural? 511 (← field? fields "stage_index")
  let micro ← natural? 64 (← field? fields "micro_state_index")
  let (original, stage) ← stages[index]?
  let state ← stage.fastStates[micro]?
  let forcing ← rational? bits (← lookup? observation "forcing")
  let declared ← digest? (← lookup? observation "source_digest")
  let measured ← canonicalDigest? hash limits (.object [
    ("format", .string "scicert-forcing-observation-source/0.1"), ("role", .string role),
    ("physics_stage", original), ("state_reference", reference), ("remap", rawMap)])
  let time := stage.start + (stage.finish - stage.start) * (micro : ℚ) / (stage.steps : ℚ)
  some ⟨⟨index, micro⟩, time, state, forcing, declared, measured⟩

structure ForcingProjection where
  physics : String
  identification : String
  start : ℚ
  finish : ℚ
  initialError : ℚ
  stageErrors : List StageErrors
  scale : ℚ
  offset : ℚ
  mapSource : String
  measuredMap : String
  inverse : ForcingEndpoint
  heldOut : ForcingEndpoint

/-- Select raw microstates and their original observation lineages. This
    projection retains the separate declared defect and roundoff inputs. -/
def forcingProjection? (hash : Hasher) (limits : Limits) (bits : Nat) (value : Value) :
    Option ForcingProjection := do
  let fields ← sourceFields? value
  let documents ← supportDocuments? fields
  let physics ← canonicalDigest? hash limits documents.physics
  let identification ← canonicalDigest? hash limits documents.identification
  let physicsFields ← object? ["format", "model_digest", "scheme", "models", "domain", "initial_time",
    "initial_slow", "initial_fast", "initial_error", "stages", "events", "gronwall"] documents.physics
  literal? "scicert-multirate-coupling/0.1" (← field? physicsFields "format")
  literal? "frozen-slow-fast-micro-slow-macro/v1" (← field? physicsFields "scheme")
  let start ← rational? bits (← field? physicsFields "initial_time")
  let initialError ← nonnegative? bits (← field? physicsFields "initial_error")
  let .array originals ← field? physicsFields "stages" | none
  unless originals.length > 0 && originals.length ≤ 512 do none
  let stages ← originals.mapM (forcingStage? bits)
  let finish ← forcingHorizon? start stages
  let maps ← object? ["chronology", "forcing", "fossil"] (← field? fields "scale_maps")
  let map ← field? maps "forcing"
  let parts ← object? ["scale", "offset", "source_digest", "inverse_state", "held_out_state"] map
  let scale ← rational? bits (← field? parts "scale")
  let offset ← rational? bits (← field? parts "offset")
  let mapSource ← digest? (← field? parts "source_digest")
  let measuredMap ← canonicalDigest? hash limits (.object [
    ("format", .string "scicert-forcing-remap-source/0.1"), ("coupled_physics_digest", .string physics),
    ("remap", .object (parts.filter (fun field => field.1 != "source_digest")))])
  let history ← lookup? documents.identification "historical_uq"
  let indexed := originals.zip stages
  let inverse ← forcingEndpoint? hash limits bits "inverse_state" map (← field? parts "inverse_state")
    (← lookup? history "inverse_observation") indexed
  let heldOut ← forcingEndpoint? hash limits bits "held_out_state" map (← field? parts "held_out_state")
    (← lookup? history "held_out") indexed
  some ⟨physics, identification, start, finish, initialError, stages.map ForcingStage.errors,
    scale, offset, mapSource, measuredMap, inverse, heldOut⟩

def ForcingProjection.agrees (result : ForcingProjection) (horizon : Horizon) (supports : SupportDigests) : Prop :=
  result.physics = supports.physics ∧ result.identification = supports.identification ∧
  result.start = horizon.start ∧ result.finish = horizon.finish ∧ 0 < result.scale ∧
  result.mapSource = result.measuredMap ∧
  result.inverse.observationSource = result.inverse.measuredSource ∧
  result.heldOut.observationSource = result.heldOut.measuredSource ∧
  result.inverse.observationForcing = result.scale * result.inverse.fastState + result.offset ∧
  result.heldOut.observationForcing = result.scale * result.heldOut.fastState + result.offset

instance (result : ForcingProjection) (horizon : Horizon) (supports : SupportDigests) :
    Decidable (result.agrees horizon supports) := by
  unfold ForcingProjection.agrees
  infer_instance

structure CheckedForcing {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} (dependencies : CheckedDependencies checked) where
  projection : ForcingProjection
  original : decodeBytes (forcingProjection? hash limits bits) source limits = some projection
  agrees : projection.agrees checked.claim.horizon dependencies.measured

def CheckedDependencies.bindForcing {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} (dependencies : CheckedDependencies checked) :
    Option (CheckedForcing dependencies) := do
  let ⟨projection, original⟩ ← (decodeBytes (forcingProjection? hash limits bits) source limits).attach
  if agrees : projection.agrees checked.claim.horizon dependencies.measured then
    some ⟨projection, original, agrees⟩
  else none

theorem CheckedForcing.source_meaning {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    (forcing : CheckedForcing dependencies) :
    Pinned hash source checked.declared.source ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      forcingProjection? hash limits bits document = some forcing.projection) ∧
    forcing.projection.agrees checked.claim.horizon dependencies.measured :=
  ⟨checked.sourcePinned, decodeBytes_sound forcing.original, forcing.agrees⟩

#print axioms Checked.source_meaning
#print axioms Checked.measurement_requirement
#print axioms Uncertainties.groups_preserve
#print axioms CheckedUncertainties.source_meaning
#print axioms CheckedDependencies.source_meaning
#print axioms CheckedForcing.source_meaning

end GeoLean.Proof.ScientificChainSource
