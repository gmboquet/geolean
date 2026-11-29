import GeoLean.Dynamics.ScientificChainAffineSchedule
import GeoLean.General.TemporalTargetSource
import GeoLean.Historical.IdentificationSource
import GeoLean.Proof.ControlledStudyOriginals
import GeoLean.Proof.FossilObservationSource
import GeoLean.Proof.ScientificChainContinuousAge
import GeoLean.UQ.HistoricalUQ
import GeoLean.Validation.SharedBiasIntersection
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
    Option (List (String × Value) × Bool × Bool) :=
  match object? keys value with
  | some fields => some (fields, false, false)
  | none => do
    let fields ← object? ("measurement_binding" :: keys) value
    match ← field? fields "measurement_binding" with
    | .string "all-dated-and-fossil-records/v1" => some (fields, true, false)
    | .string "all-dated-fossil-and-climate-proxy-records/v1" => some (fields, true, true)
    | _ => none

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

inductive PropagationMethod where
  | marginal | joint | continuous
  deriving DecidableEq

def PropagationMethod.name : PropagationMethod → String
  | .marginal => "verified-stage-error-through-affine-history/v1"
  | .joint => "verified-stage-error-through-joint-affine-history/v2"
  | .continuous => "verified-stage-error-through-continuous-joint-history/v3"

private def propagationMethod? : Value → Option PropagationMethod
  | .string name =>
    if name == PropagationMethod.name .marginal then some .marginal
    else if name == PropagationMethod.name .joint then some .joint
    else if name == PropagationMethod.name .continuous then some .continuous
    else none
  | _ => none

structure Claim where
  id : String
  source : String
  sampling : Sampling
  target : String
  horizon : Horizon
  maximumUsefulWidth : ℚ
  allMeasurements : Bool
  climateProxy : Bool
  propagation : Option PropagationMethod
  discriminatorTransport : Bool
  deriving DecidableEq

def claim? (bits : Nat) (value : Value) : Option Claim := do
  let keys := ["request_id", "source_digest", "study_sampling", "target_id", "target_horizon", "maximum_useful_width"]
  let selection : Option (List (String × Value) × Bool × Bool × Option PropagationMethod × Bool) :=
    match withMeasurements? keys value with
    | some (fields, measurements, climateProxy) => some (fields, measurements, climateProxy, none, false)
    | none => do
      let transportKeys := "forcing_propagation" :: keys
      let (fields, measurements, climateProxy) ← (withMeasurements? transportKeys value).orElse fun _ =>
        withMeasurements? ("discriminator_propagation" :: transportKeys) value
      let method ← propagationMethod? (← field? fields "forcing_propagation")
      let discriminator ← (field? fields "discriminator_propagation").mapM
        (literal? "affine-inverse-parameter-bands/v1")
      some (fields, measurements, climateProxy, some method, discriminator.isSome)
  let (fields, measurements, climateProxy, method, discriminator) ← selection
  let id ← text? (← field? fields "request_id")
  let source ← digest? (← field? fields "source_digest")
  let sampling ← sampling? (← field? fields "study_sampling")
  let target ← text? (← field? fields "target_id")
  let horizon ← horizon? bits (← field? fields "target_horizon")
  let width ← rational? bits (← field? fields "maximum_useful_width")
  if 0 ≤ width then some ⟨id, source, sampling, target, horizon, width, measurements, climateProxy, method, discriminator⟩
  else none

private def sourceFields? (value : Value) : Option (List (String × Value)) := do
  let keys := ["format", "request", "coupled_physics", "chronology_observations", "fossil_observations",
    "historical_identification", "dependency_edges", "scale_maps", "uncertainties", "reward"]
  let fields ← (object? keys value).orElse fun _ => object? ("climate_proxy" :: keys) value
  literal? "scicert-scientific-chain/0.1" (← field? fields "format")
  some fields

def sourceClaim? (value : Value) : Option Value := do
  field? (← sourceFields? value) "request"

def scaleMaps? (value : Value) : Option (List (String × Value)) := do
  let maps ← field? (← sourceFields? value) "scale_maps"
  let keys := ["chronology", "forcing", "fossil"]
  (object? keys maps).orElse fun _ =>
    (object? ("inverse_target" :: keys) maps).orElse fun _ => object? ("discriminators" :: "inverse_target" :: keys) maps

structure Request where
  source : String
  claim : Value
  allMeasurements : Bool
  climateProxy : Bool

def request? (value : Value) : Option Request := do
  let (fields, measurements, climateProxy) ← withMeasurements? ["format", "source", "claim"] value
  literal? "scicert-w48-scientific-chain-semantic-request/0.1" (← field? fields "format")
  some ⟨← digest? (← field? fields "source"), ← field? fields "claim", measurements, climateProxy⟩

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

def Checked.requiresClimateProxy {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) : Bool :=
  checked.declared.climateProxy || checked.claim.climateProxy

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

def supportingDocuments? (value : Value) : Option SupportDocuments :=
  (sourceFields? value).bind supportDocuments?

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

private def chronologySelection? (remap dated : Value) : Option (List (String × Value) × Value) := do
  let keys := ["dated_control_id", "inference_date_id", "scale", "offset"]
  let fields ← object? ("source_digest" :: keys) remap
  let controlId ← text? (← field? fields "dated_control_id")
  let control ← uniqueRecord? (← lookup? dated "dated_controls") "control_id" controlId
  some (fields, control)

private def chronologySource? (hash : Hasher) (limits : Limits) (remap dated : Value) : Option String := do
  let (fields, control) ← chronologySelection? remap dated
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
  let maps ← scaleMaps? value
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
  let structural ← canonicalDigest? hash limits (.object ([
    ("format", .string "scicert-structural-uncertainty-source/0.1"), ("worlds", worlds),
    ("claim", claim), ("fossil_remap", fossilMap)] ++
      ((field? maps "discriminators").map fun laws => ("discriminators", laws)).toList))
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
  let maps ← scaleMaps? value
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

open GeoLean.General.TemporalTargetSource (Axis Interval)

private def ageInterval? (bits : Nat) (value : Value) : Option Interval := do
  let fields ← object? ["lower", "upper"] value
  let lower ← rational? bits (← field? fields "lower")
  let upper ← rational? bits (← field? fields "upper")
  if lower ≤ upper then some ⟨lower, upper⟩ else none

private def chronologyAxis? (bits : Nat) (value : Value) : Option Axis := do
  let fields ← object? ["convention_id", "canonical_meaning", "unit", "direction", "epoch_offset", "source_digest"] value
  literal? "years-CE/v1" (← field? fields "canonical_meaning")
  some ⟨← text? (← field? fields "convention_id"),
    ← GeoLean.General.TemporalTargetSource.decodeUnit (← field? fields "unit"),
    ← GeoLean.General.TemporalTargetSource.decodeDirection (← field? fields "direction"),
    ← rational? bits (← field? fields "epoch_offset"), ← digest? (← field? fields "source_digest")⟩

private def canonicalInterval (axis : Axis) (observed : Interval) : Interval :=
  let lo := axis.toCanonical observed.lower
  let hi := axis.toCanonical observed.upper
  ⟨min lo hi, max lo hi⟩

private def chronologyDate? (value : Value) : Option (String × String) := do
  let fields ← object? ["date_id", "shared_group"] value
  some (← text? (← field? fields "date_id"), ← text? (← field? fields "shared_group"))

private structure ChronologyMode where
  id : String
  mass : ℚ
  likelihood : ℚ
  state : ℚ
  ages : List (String × ℚ)

private def chronologyMode? (bits : Nat) (dates : List String) (value : Value) : Option ChronologyMode := do
  let fields ← object? ["mode_id", "prior_weight", "likelihood_weight", "ages", "state"] value
  let id ← text? (← field? fields "mode_id")
  let prior ← rational? bits (← field? fields "prior_weight")
  let likelihood ← rational? bits (← field? fields "likelihood_weight")
  unless 0 < prior && 0 < likelihood do none
  let ages ← object? dates (← field? fields "ages")
  let measured ← ages.mapM fun (id, original) => do
    some (id, ← rational? bits original)
  some ⟨id, prior * likelihood, likelihood, ← rational? bits (← field? fields "state"), measured⟩

structure InferredAge where
  id : String
  mean : ℚ
  enclosure : Interval
  deriving DecidableEq

private def chronologyFields? (value : Value) : Option (List (String × Value)) := do
  let fields ← object? ["format", "model", "dates", "modes", "withheld", "integration_error", "prior_alternatives", "claim"] value
  literal? "scicert-chronology-inference/0.1" (← field? fields "format")
  some fields

private def chronologyModes? (bits : Nat) (fields : List (String × Value)) :
    Option (List String × List ChronologyMode) := do
  let .array rawDates ← field? fields "dates" | none
  let .array rawModes ← field? fields "modes" | none
  unless 2 ≤ rawDates.length && rawDates.length ≤ 32 && 2 ≤ rawModes.length && rawModes.length ≤ 128 do none
  let dates ← rawDates.mapM chronologyDate?
  let ids := dates.map Prod.fst
  unless ids.Nodup && (dates.map Prod.snd).dedup.length == 1 do none
  let modes ← rawModes.mapM (chronologyMode? bits ids)
  unless (modes.map ChronologyMode.id).Nodup do none
  some (ids, modes)

private def chronologyErrors? (fields : List (String × Value)) : Option (List (String × Value)) :=
  (field? fields "integration_error").bind (object? ["age", "state", "prediction", "error_witness"])

private def chronologyClaim? (fields : List (String × Value)) : Option (List (String × Value)) :=
  (field? fields "claim").bind (object? ["normalizer", "age_means", "age_enclosures", "state_mean",
    "state_enclosure", "retained_modes", "temporal_order", "withheld_prediction"])

private def inferredAges? (bits : Nat) (value : Value) : Option (ℚ × ℚ × List InferredAge) := do
  let fields ← chronologyFields? value
  let (ids, modes) ← chronologyModes? bits fields
  let normalizer := (modes.map ChronologyMode.mass).sum
  let error ← chronologyErrors? fields
  let radius ← nonnegative? bits (← field? error "age")
  let claim ← chronologyClaim? fields
  let declaredNormalizer ← rational? bits (← field? claim "normalizer")
  unless 0 < normalizer && normalizer == declaredNormalizer do none
  let means ← object? ids (← field? claim "age_means")
  let enclosures ← object? ids (← field? claim "age_enclosures")
  let results ← ids.mapM fun id => do
    let products ← modes.mapM fun mode => do some (mode.mass * (← mode.ages.lookup id))
    let mean := products.sum / normalizer
    let enclosure : Interval := ⟨mean - radius, mean + radius⟩
    let declaredMean ← rational? bits (← field? means id)
    let declaredEnclosure ← ageInterval? bits (← field? enclosures id)
    if mean = declaredMean ∧ enclosure = declaredEnclosure then
      some (InferredAge.mk id mean enclosure)
    else none
  some (normalizer, radius, results)

structure ChronologyProjection where
  datedDocument : String
  identification : String
  remapSource : String
  control : String
  scale : ℚ
  offset : ℚ
  observed : Interval
  normalizer : ℚ
  radius : ℚ
  ages : List InferredAge
  selectedAge : InferredAge

def ChronologyProjection.mapped (projection : ChronologyProjection) : Interval :=
  ⟨projection.scale * projection.observed.lower + projection.offset,
    projection.scale * projection.observed.upper + projection.offset⟩

/-- Recompute the baseline finite-law age enclosures. The selected withheld
    observation is converted to CE years before applying the selected remap. -/
def chronologyProjection? (hash : Hasher) (limits : Limits) (bits : Nat) (value : Value) :
    Option ChronologyProjection := do
  let fields ← sourceFields? value
  let documents ← supportDocuments? fields
  let dated ← canonicalDigest? hash limits documents.chronology
  let identification ← canonicalDigest? hash limits documents.identification
  literal? "scicert-chronology-observations/0.1" (← lookup? documents.chronology "format")
  let maps ← scaleMaps? value
  let map ← field? maps "chronology"
  let (parts, rawControl) ← chronologySelection? map documents.chronology
  let remapSource ← chronologySource? hash limits map documents.chronology
  let control ← text? (← field? parts "dated_control_id")
  let id ← text? (← field? parts "inference_date_id")
  let scale ← rational? bits (← field? parts "scale")
  let offset ← rational? bits (← field? parts "offset")
  literal? "withheld" (← lookup? rawControl "partition")
  literal? "independent-of-candidate/v1" (← lookup? rawControl "dependence")
  let axis ← chronologyAxis? bits (← lookup? documents.chronology "time_axis")
  let observed ← ageInterval? bits (← lookup? rawControl "age_interval")
  let history ← lookup? documents.identification "historical_uq"
  let (normalizer, radius, ages) ← inferredAges? bits (← lookup? history "chronology")
  let age ← ages.find? (fun age => age.id == id)
  some ⟨dated, identification, remapSource, control, scale, offset, canonicalInterval axis observed,
    normalizer, radius, ages, age⟩

def ChronologyProjection.agrees (result : ChronologyProjection) (supports : SupportDigests)
    (channels : Uncertainties) : Prop :=
  result.datedDocument = supports.chronology ∧ result.identification = supports.identification ∧
  result.remapSource = channels.chronology.source ∧ 0 < result.scale ∧
  result.mapped.lower ≤ result.selectedAge.enclosure.lower ∧
  result.selectedAge.enclosure.upper ≤ result.mapped.upper

instance (result : ChronologyProjection) (supports : SupportDigests) (channels : Uncertainties) :
    Decidable (result.agrees supports channels) := by
  unfold ChronologyProjection.agrees
  infer_instance

structure CheckedChronology {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} (dependencies : CheckedDependencies checked)
    (uncertainties : CheckedUncertainties checked) where
  projection : ChronologyProjection
  original : decodeBytes (chronologyProjection? hash limits bits) source limits = some projection
  agrees : projection.agrees dependencies.measured uncertainties.rows

def CheckedDependencies.bindChronology {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} (dependencies : CheckedDependencies checked)
    (uncertainties : CheckedUncertainties checked) : Option (CheckedChronology dependencies uncertainties) := do
  let ⟨projection, original⟩ ← (decodeBytes (chronologyProjection? hash limits bits) source limits).attach
  if agrees : projection.agrees dependencies.measured uncertainties.rows then
    some ⟨projection, original, agrees⟩
  else none

theorem CheckedChronology.source_meaning {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} (chronology : CheckedChronology dependencies uncertainties) :
    Pinned hash source checked.declared.source ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      chronologyProjection? hash limits bits document = some chronology.projection) ∧
    chronology.projection.agrees dependencies.measured uncertainties.rows :=
  ⟨checked.sourcePinned, decodeBytes_sound chronology.original, chronology.agrees⟩

open GeoLean.Validation.SharedSystematicConsistency (Band Reading)

private structure DatedSegment where
  id : String
  lowerDepth : ℚ
  upperDepth : ℚ
  lowerTime : ℚ
  upperTime : ℚ
  error : ℚ

private def datedSegment? (bits : Nat) (axis : Axis) (group model : String) (value : Value) : Option DatedSegment := do
  let fields ← object? ["segment_id", "depth_lower", "depth_upper", "time_at_lower", "time_at_upper",
    "interpolation_error", "calibration_group", "deposition_model_digest"] value
  literal? group (← field? fields "calibration_group")
  literal? model (← field? fields "deposition_model_digest")
  let id ← text? (← field? fields "segment_id")
  let lower ← rational? bits (← field? fields "depth_lower")
  let upper ← rational? bits (← field? fields "depth_upper")
  let lowerTime := axis.toCanonical (← rational? bits (← field? fields "time_at_lower"))
  let upperTime := axis.toCanonical (← rational? bits (← field? fields "time_at_upper"))
  let error ← nonnegative? bits (← field? fields "interpolation_error")
  if lower < upper ∧ upperTime < lowerTime then
    some ⟨id, lower, upper, lowerTime, upperTime, axis.scale * error⟩
  else none

private structure DatedHiatus where
  id : String
  depth : ℚ
  before : ℚ
  after : ℚ

private def datedHiatus? (bits : Nat) (axis : Axis) (model : String)
    (pairs : List (DatedSegment × DatedSegment)) (value : Value) : Option DatedHiatus := do
  let fields ← object? ["hiatus_id", "depth", "time_before", "time_after", "source_digest", "deposition_model_digest"] value
  literal? model (← field? fields "deposition_model_digest")
  let _ ← digest? (← field? fields "source_digest")
  let id ← text? (← field? fields "hiatus_id")
  let depth ← rational? bits (← field? fields "depth")
  let before := axis.toCanonical (← rational? bits (← field? fields "time_before"))
  let after := axis.toCanonical (← rational? bits (← field? fields "time_after"))
  let matching := pairs.filter fun (first, second) =>
    first.upperDepth == depth && second.lowerDepth == depth && first.upperTime == before && second.lowerTime == after
  if after < before ∧ matching.length = 1 then some ⟨id, depth, before, after⟩ else none

private def interpolation (segment : DatedSegment) (depth : ℚ) : Band :=
  let proportion := (depth - segment.lowerDepth) / (segment.upperDepth - segment.lowerDepth)
  let center := segment.lowerTime + proportion * (segment.upperTime - segment.lowerTime)
  (center - segment.error, center + segment.error)

structure CalibrationControl where
  id : String
  depth : ℚ
  calibration : Bool
  reading : Reading

private def calibrationControl? (bits : Nat) (axis : Axis) (group : String) (segments : List DatedSegment)
    (hiatuses : List ℚ) (value : Value) : Option CalibrationControl := do
  let keys := ["control_id", "depth", "age_interval", "partition", "dependence",
    "source_likelihood_digest", "source_digest", "calibration_group"]
  let fields ← (object? keys value).orElse fun _ => object? ("acquisition_attachment" :: keys) value
  literal? group (← field? fields "calibration_group")
  let _ ← digest? (← field? fields "source_likelihood_digest")
  let _ ← digest? (← field? fields "source_digest")
  let id ← text? (← field? fields "control_id")
  let depth ← rational? bits (← field? fields "depth")
  let partition ← text? (← field? fields "partition")
  let dependence ← text? (← field? fields "dependence")
  unless !hiatuses.contains depth && ((partition == "withheld" && dependence == "independent-of-candidate/v1") ||
      (partition == "calibration" && (dependence == "independent-of-candidate/v1" ||
        dependence == "tuned-to-candidate/v1"))) do none
  let localBands := segments.filterMap fun segment =>
    if segment.lowerDepth ≤ depth ∧ depth ≤ segment.upperDepth then some (interpolation segment depth) else none
  let first :: rest := localBands | none
  let model := rest.foldl (fun band next => (min band.1 next.1, max band.2 next.2)) first
  let observed := canonicalInterval axis (← ageInterval? bits (← field? fields "age_interval"))
  some ⟨id, depth, partition == "calibration", ⟨0, (observed.lower, observed.upper), model⟩⟩

private def fittedControls (rows : List CalibrationControl) : List Reading :=
  (rows.filter CalibrationControl.calibration).map CalibrationControl.reading

private def supportedBand (band : Band) : Option Band :=
  if band.1 ≤ band.2 then some band else none

open GeoLean.Validation.SharedBiasIntersection (commonBias intersect)

/-- Compute the frozen fit exclusively from the calibration partition. -/
def calibrationOffset (prior : Band) (rows : List CalibrationControl) : Option Band :=
  supportedBand (commonBias prior (fittedControls rows))

theorem calibrationOffset_congr {prior : Band} {left right : List CalibrationControl}
    (sameCalibration : left.filter CalibrationControl.calibration = right.filter CalibrationControl.calibration) :
    calibrationOffset prior left = calibrationOffset prior right := by
  simp only [calibrationOffset, fittedControls, sameCalibration]

private def predictDated (offset : Option Band) (control : CalibrationControl) : Option Interval :=
  offset.map fun bounds => ⟨control.reading.residual.1 + bounds.1, control.reading.residual.2 + bounds.2⟩

private def optionalInterval? (bits : Nat) : Value → Option (Option Interval)
  | .null => some none
  | value => some <$> ageInterval? bits value

structure CalibrationProjection where
  dated : String
  commonAdditive : Bool
  calibrationSupport : Option Band
  allControlSupport : Option Band
  compatible : Bool
  withheldPrediction : Option Interval

def calibrationProjection? (hash : Hasher) (limits : Limits) (bits : Nat) (control : String)
    (value : Value) : Option CalibrationProjection := do
  let source ← sourceFields? value
  let dated ← field? source "chronology_observations"
  let identity ← canonicalDigest? hash limits dated
  let fields ← object? ["format", "model", "time_axis", "calibration", "segments", "hiatuses", "dated_controls", "claim"] dated
  literal? "scicert-chronology-observations/0.1" (← field? fields "format")
  let axis ← chronologyAxis? bits (← field? fields "time_axis")
  let model ← digest? (← lookup? (← field? fields "model") "deposition_model_digest")
  let calibration ← field? fields "calibration"
  let keys := ["group", "shared_error", "source_digest"]
  let (certificate, common) ← (object? keys calibration).map (·, false) |>.orElse fun _ => do
    let common ← object? ("offset_model" :: keys) calibration
    literal? "common-additive/v1" (← field? common "offset_model")
    some (common, true)
  let group ← text? (← field? certificate "group")
  let _ ← digest? (← field? certificate "source_digest")
  let error := axis.scale * (← nonnegative? bits (← field? certificate "shared_error"))
  let prior : Band := (-error, error)
  let .array rawSegments ← field? fields "segments" | none
  let .array rawHiatuses ← field? fields "hiatuses" | none
  let .array rawControls ← field? fields "dated_controls" | none
  unless 0 < rawSegments.length && rawSegments.length ≤ 128 && rawHiatuses.length ≤ 64 && rawControls.length ≤ 256 do none
  let segments ← rawSegments.mapM (datedSegment? bits axis group model)
  unless (segments.map DatedSegment.id).Nodup do none
  let sorted := segments.mergeSort (fun a b => a.lowerDepth ≤ b.lowerDepth)
  let adjacent := sorted.zip sorted.tail
  unless adjacent.all (fun (a,b) => a.upperDepth ≤ b.lowerDepth) do none
  let hiatuses ← rawHiatuses.mapM (datedHiatus? bits axis model adjacent)
  let depths := hiatuses.map DatedHiatus.depth
  unless (hiatuses.map DatedHiatus.id).Nodup && depths.Nodup do none
  unless adjacent.all (fun (a,b) => a.upperDepth < b.lowerDepth || depths.contains a.upperDepth || a.upperTime == b.lowerTime) do none
  let rows ← rawControls.mapM (calibrationControl? bits axis group sorted depths)
  let fitted := rows.filter CalibrationControl.calibration
  let withheld := rows.filter (fun row => !row.calibration)
  unless (rows.map CalibrationControl.id).Nodup && !fitted.isEmpty && !withheld.isEmpty do none
  unless withheld.all (fun row => fitted.all fun fit =>
      row.depth != fit.depth || row.reading.measured != fit.reading.measured) do none
  let calibrationSupport := if common then calibrationOffset prior rows else none
  let joint := if common then supportedBand (commonBias prior (rows.map CalibrationControl.reading)) else none
  let compatible := if common then joint.isSome else rows.all fun row => (supportedBand (intersect prior row.reading.permitted)).isSome
  let predictionOffset := if common then calibrationSupport else some prior
  let claim ← object? ["segment_support", "hiatus_support", "withheld_predictions", "all_controls_compatible"]
    (← field? fields "claim")
  let segmentClaims ← object? (sorted.map DatedSegment.id) (← field? claim "segment_support")
  for segment in sorted do
    let published ← object? ["time_at_lower", "time_at_upper", "interpolation_error"]
      (← field? segmentClaims segment.id)
    let lower ← rational? bits (← field? published "time_at_lower")
    let upper ← rational? bits (← field? published "time_at_upper")
    let error ← rational? bits (← field? published "interpolation_error")
    unless lower == segment.lowerTime && upper == segment.upperTime && error == segment.error do none
  let hiatusClaims ← object? (hiatuses.map DatedHiatus.id) (← field? claim "hiatus_support")
  for hiatus in hiatuses do
    let published ← object? ["time_before", "time_after"] (← field? hiatusClaims hiatus.id)
    let before ← rational? bits (← field? published "time_before")
    let after ← rational? bits (← field? published "time_after")
    unless before == hiatus.before && after == hiatus.after do none
  let declaredPredictions ← object? (withheld.map CalibrationControl.id) (← field? claim "withheld_predictions")
  let predictions ← withheld.mapM fun row => do
    let declared ← optionalInterval? bits (← field? declaredPredictions row.id)
    let expected := predictDated predictionOffset row
    if declared = expected then some (row.id, expected) else none
  let prediction ← predictions.lookup control
  match ← field? claim "all_controls_compatible" with
  | .bool declared =>
    if declared = compatible then some ⟨identity, common, calibrationSupport, joint, compatible, prediction⟩ else none
  | _ => none

structure CheckedCalibration {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} (chronology : CheckedChronology dependencies uncertainties) where
  projection : CalibrationProjection
  original : decodeBytes (calibrationProjection? hash limits bits chronology.projection.control) source limits = some projection
  datedMatch : projection.dated = chronology.projection.datedDocument

def CheckedChronology.bindCalibration {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} (chronology : CheckedChronology dependencies uncertainties) :
    Option (CheckedCalibration chronology) := do
  let ⟨projection, original⟩ ←
    (decodeBytes (calibrationProjection? hash limits bits chronology.projection.control) source limits).attach
  if same : projection.dated = chronology.projection.datedDocument then some ⟨projection, original, same⟩ else none

def CheckedCalibration.mappedPrediction {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} {chronology : CheckedChronology dependencies uncertainties}
    (bound : CheckedCalibration chronology) : Option Interval :=
  bound.projection.withheldPrediction.map fun band =>
    ⟨chronology.projection.scale * band.lower + chronology.projection.offset,
      chronology.projection.scale * band.upper + chronology.projection.offset⟩

def CheckedCalibration.supportsInference {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} {chronology : CheckedChronology dependencies uncertainties}
    (bound : CheckedCalibration chronology) : Bool :=
  !bound.projection.commonAdditive || bound.mappedPrediction.any fun band =>
    band.lower ≤ chronology.projection.selectedAge.enclosure.lower && chronology.projection.selectedAge.enclosure.upper ≤ band.upper

theorem CheckedCalibration.source_meaning {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} {chronology : CheckedChronology dependencies uncertainties}
    (bound : CheckedCalibration chronology) :
    Pinned hash source checked.declared.source ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      calibrationProjection? hash limits bits chronology.projection.control document = some bound.projection) ∧
    bound.projection.dated = chronology.projection.datedDocument :=
  ⟨checked.sourcePinned, decodeBytes_sound bound.original, bound.datedMatch⟩

private def probability? (bits : Nat) (value : Value) : Option ℚ := do
  let p ← rational? bits value
  if 0 ≤ p ∧ p ≤ 1 then some p else none

structure FossilProjection where
  document : String
  identification : String
  observation : String
  targetObservation : String
  measurement : String
  likelihood : String
  declaredLikelihood : String
  mapSource : String
  measuredMap : String
  inferenceSource : String
  measuredInference : String
  count : Nat
  countMass : ℚ
  scale : ℚ
  offset : ℚ
  structuralError : ℚ
  observed : Interval

def FossilProjection.mapped (fossil : FossilProjection) : Interval :=
  let center := fossil.scale * (fossil.count : ℚ) + fossil.offset
  ⟨center - fossil.structuralError, center + fossil.structuralError⟩

/-- Recompute the selected original recovered point count and classification
    under the declared finite law before applying its affine observation map. -/
def fossilProjection? (hash : Hasher) (limits : Limits) (bits : Nat) (value : Value) :
    Option FossilProjection := do
  let fields ← sourceFields? value
  let supports ← supportDocuments? fields
  let document ← canonicalDigest? hash limits supports.fossils
  let identification ← canonicalDigest? hash limits supports.identification
  let fossilFields ← FossilObservationSource.documentFields? supports.fossils
  let maps ← scaleMaps? value
  let map ← field? maps "fossil"
  let parts ← object? ["fossil_observation_id", "identification_observation_id", "scale", "offset",
    "structural_error", "likelihood_digest", "source_digest"] map
  let id ← text? (← field? parts "fossil_observation_id")
  let target ← text? (← field? parts "identification_observation_id")
  let original ← uniqueRecord? (← field? fossilFields "observations") "observation_id" id
  let observation ← FossilObservationSource.observationFields? original
  literal? "withheld" (← field? observation "partition")
  literal? "independent-of-candidate/v1" (← field? observation "dependence")
  let .bool true ← field? observation "recovered" | none
  let counts ← object? ["lower", "upper"] (← field? observation "observed_count_interval")
  let point ← natural? 128 (← field? counts "lower")
  let upper ← natural? 128 (← field? counts "upper")
  unless point == upper do none
  let mass ← FossilObservationSource.selectedPointMass? bits fossilFields observation point
  let .bool true ← lookup? (← lookup? (← field? fossilFields "claim") "observation_compatibility") id | none
  let measurement ← digest? (← field? observation "source_digest")
  let likelihood ← digest? (← field? observation "observation_likelihood_digest")
  let declaredLikelihood ← digest? (← field? parts "likelihood_digest")
  let mapSource ← digest? (← field? parts "source_digest")
  let measuredMap ← canonicalDigest? hash limits (.object [
    ("format", .string "scicert-fossil-remap-source/0.1"), ("fossil_observation", original),
    ("remap", .object (parts.filter (fun item => item.1 != "source_digest")))])
  let scale ← rational? bits (← field? parts "scale")
  let offset ← rational? bits (← field? parts "offset")
  let structural ← nonnegative? bits (← field? parts "structural_error")
  let targetRaw ← uniqueRecord? (← lookup? supports.identification "discriminating_observations") "observation_id" target
  let targetFields ← object? ["observation_id", "observed_value", "observation_error", "dependence",
    "source_digest", "exclusion_assumption_digest"] targetRaw
  literal? "independent-of-candidate/v1" (← field? targetFields "dependence")
  let _ ← digest? (← field? targetFields "exclusion_assumption_digest")
  let center ← rational? bits (← field? targetFields "observed_value")
  let radius ← nonnegative? bits (← field? targetFields "observation_error")
  let inferenceSource ← digest? (← field? targetFields "source_digest")
  let measuredInference ← canonicalDigest? hash limits (.object [
    ("format", .string "scicert-fossil-identification-source/0.1"), ("fossil_observation", original), ("remap", map)])
  some ⟨document, identification, id, target, measurement, likelihood, declaredLikelihood, mapSource,
    measuredMap, inferenceSource, measuredInference, point, mass, scale, offset, structural,
    ⟨center - radius, center + radius⟩⟩

def FossilProjection.agrees (result : FossilProjection) (supports : SupportDigests) (channels : Uncertainties) : Prop :=
  result.document = supports.fossils ∧ result.identification = supports.identification ∧
  result.measurement = channels.measurement.source ∧ result.likelihood = result.declaredLikelihood ∧
  result.mapSource = result.measuredMap ∧ result.inferenceSource = result.measuredInference ∧
  0 < result.countMass ∧ 0 < result.scale ∧ result.observed = result.mapped

instance (result : FossilProjection) (supports : SupportDigests) (channels : Uncertainties) :
    Decidable (result.agrees supports channels) := by
  unfold FossilProjection.agrees
  infer_instance

structure CheckedFossil {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} (dependencies : CheckedDependencies checked)
    (uncertainties : CheckedUncertainties checked) where
  projection : FossilProjection
  original : decodeBytes (fossilProjection? hash limits bits) source limits = some projection
  agrees : projection.agrees dependencies.measured uncertainties.rows

def CheckedDependencies.bindFossil {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} (dependencies : CheckedDependencies checked)
    (uncertainties : CheckedUncertainties checked) : Option (CheckedFossil dependencies uncertainties) := do
  let ⟨projection, original⟩ ← (decodeBytes (fossilProjection? hash limits bits) source limits).attach
  if agrees : projection.agrees dependencies.measured uncertainties.rows then
    some ⟨projection, original, agrees⟩
  else none

theorem CheckedFossil.source_meaning {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} (fossil : CheckedFossil dependencies uncertainties) :
    Pinned hash source checked.declared.source ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      fossilProjection? hash limits bits document = some fossil.projection) ∧
    fossil.projection.agrees dependencies.measured uncertainties.rows :=
  ⟨checked.sourcePinned, decodeBytes_sound fossil.original, fossil.agrees⟩

structure FossilStudyProjection where
  document : String
  report : FossilObservationSource.Report

def fossilStudyProjection? (hash : Hasher) (limits : Limits) (bits : Nat) (value : Value) :
    Option FossilStudyProjection := do
  let documents ← supportDocuments? (← sourceFields? value)
  some ⟨← canonicalDigest? hash limits documents.fossils, ← FossilObservationSource.replay? bits documents.fossils⟩

private def matchesFossilDiscriminator (fossil : FossilProjection) (row : FossilObservationSource.Observation) : Bool :=
  row.id == fossil.observation && row.source == fossil.measurement && row.likelihood == fossil.likelihood &&
    row.recovery.compatible == some true &&
    match row.recovery with
    | .missing => false
    | .recovered count _ mass _ => count.lower == fossil.count && count.upper == fossil.count && mass == fossil.countMass

def FossilStudyProjection.agrees (study : FossilStudyProjection) (fossil : FossilProjection) : Prop :=
  study.document = fossil.document ∧ study.report.observations.any (matchesFossilDiscriminator fossil) = true

instance (study : FossilStudyProjection) (fossil : FossilProjection) : Decidable (study.agrees fossil) := by
  unfold FossilStudyProjection.agrees
  infer_instance

structure CheckedFossilStudy {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} (fossil : CheckedFossil dependencies uncertainties) where
  projection : FossilStudyProjection
  original : decodeBytes (fossilStudyProjection? hash limits bits) source limits = some projection
  agrees : projection.agrees fossil.projection

def CheckedFossil.bindStudy {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} (fossil : CheckedFossil dependencies uncertainties) :
    Option (CheckedFossilStudy fossil) := do
  let ⟨projection, original⟩ ← (decodeBytes (fossilStudyProjection? hash limits bits) source limits).attach
  if agrees : projection.agrees fossil.projection then some ⟨projection, original, agrees⟩ else none

theorem CheckedFossilStudy.source_meaning {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} {fossil : CheckedFossil dependencies uncertainties}
    (study : CheckedFossilStudy fossil) :
    Pinned hash source checked.declared.source ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      fossilStudyProjection? hash limits bits document = some study.projection) ∧
    study.projection.agrees fossil.projection :=
  ⟨checked.sourcePinned, decodeBytes_sound study.original, study.agrees⟩

open GeoLean.UQ

structure StatePosterior where
  normalizer : ℚ
  weights : List (String × ℚ)
  mean : ℚ

private def normalizedState? (masses : List (ChronologyMode × ℚ)) : Option StatePosterior := do
  let normalizer := (masses.map Prod.snd).sum
  unless 0 < normalizer do none
  let weights := masses.map fun (mode, mass) => (mode.id, mass / normalizer)
  let numerator := (masses.map fun (mode, mass) => mass * mode.state).sum
  some ⟨normalizer, weights, numerator / normalizer⟩

structure PriorState where
  id : String
  premise : String
  posterior : StatePosterior

private def alternativeState? (bits : Nat) (modes : List ChronologyMode) (value : Value) :
    Option PriorState := do
  let fields ← object? ["alternative_id", "premise_digest", "prior_weights"] value
  let id ← text? (← field? fields "alternative_id")
  let premise ← digest? (← field? fields "premise_digest")
  let weights ← object? (modes.map ChronologyMode.id) (← field? fields "prior_weights")
  let masses ← modes.mapM fun mode => do
    let prior ← nonnegative? bits (← field? weights mode.id)
    some (mode, prior * mode.likelihood)
  some ⟨id, premise, ← normalizedState? masses⟩

structure HistoricalState where
  baseline : StatePosterior
  alternatives : List PriorState
  stateError : ℚ
  errorWitness : String
  retainedModes : List String

def HistoricalState.analysisInterval (state : HistoricalState) : HistoricalUQ.Interval :=
  let means := state.alternatives.map (fun entry => entry.posterior.mean)
  ⟨means.foldl min state.baseline.mean - state.stateError,
    means.foldl max state.baseline.mean + state.stateError⟩

private def historicalInterval? (bits : Nat) (value : Value) : Option HistoricalUQ.Interval := do
  let interval ← ageInterval? bits value
  some ⟨interval.lower, interval.upper⟩

private def historicalState? (bits : Nat) (value : Value) : Option HistoricalState := do
  let fields ← chronologyFields? value
  let (_, modes) ← chronologyModes? bits fields
  let baseline ← normalizedState? (modes.map fun mode => (mode, mode.mass))
  let errors ← chronologyErrors? fields
  let stateError ← nonnegative? bits (← field? errors "state")
  let witness ← digest? (← field? errors "error_witness")
  let claim ← chronologyClaim? fields
  let normalizer ← rational? bits (← field? claim "normalizer")
  let mean ← rational? bits (← field? claim "state_mean")
  let enclosure ← historicalInterval? bits (← field? claim "state_enclosure")
  unless baseline.normalizer == normalizer && baseline.mean == mean &&
      enclosure == HistoricalUQ.enclosure baseline.mean stateError do none
  let model ← lookup? value "model"
  let threshold ← rational? bits (← lookup? model "material_mass_threshold")
  unless 0 < threshold && threshold ≤ 1 / 2 do none
  let retained := ((baseline.weights.filter fun (_, weight) => threshold ≤ weight).map Prod.fst).mergeSort
  let declaredModes ← array? text? (← field? claim "retained_modes")
  unless retained.length ≥ 2 && retained == declaredModes do none
  let .array originals ← field? fields "prior_alternatives" | none
  unless 1 ≤ originals.length && originals.length ≤ 64 do none
  let alternatives ← originals.mapM (alternativeState? bits modes)
  unless (alternatives.map PriorState.id).Nodup do none
  some ⟨baseline, alternatives, stateError, witness, retained⟩

private def historicalHistory? (bits : Nat) (value : Value) : Option (HistoricalUQ.History × String) := do
  let fields ← object? ["history_id", "uplift", "forcing_gain", "preservation", "state_coefficient",
    "forward_approximation_error", "structural_discrepancy", "model_premise_digest"] value
  let history : HistoricalUQ.History := ⟨← text? (← field? fields "history_id"),
    ← rational? bits (← field? fields "uplift"), ← rational? bits (← field? fields "forcing_gain"),
    ← rational? bits (← field? fields "preservation"), ← rational? bits (← field? fields "state_coefficient"),
    ← nonnegative? bits (← field? fields "forward_approximation_error"),
    ← nonnegative? bits (← field? fields "structural_discrepancy")⟩
  some (history, ← digest? (← field? fields "model_premise_digest"))

private def historicalObservation? (bits : Nat) (keys : List String) (value : Value) :
    Option HistoricalUQ.Observation := do
  let fields ← object? (["observed_value", "observation_error", "forcing", "source_digest"] ++ keys) value
  some ⟨← rational? bits (← field? fields "observed_value"),
    ← nonnegative? bits (← field? fields "observation_error"),
    ← rational? bits (← field? fields "forcing"), ← digest? (← field? fields "source_digest")⟩

private def historicalResult (inverse heldOut : HistoricalUQ.Observation) (state : HistoricalUQ.Interval)
    (history : HistoricalUQ.History) : HistoricalUQ.HistoryResult :=
  let estimate := HistoricalUQ.inverseEnclosure history inverse state 0
  let prediction := HistoricalUQ.predictionEnclosure history heldOut state 0
  ⟨history.historyId, estimate, prediction, decide (HistoricalUQ.nominalEnclosed history estimate),
    decide (HistoricalUQ.overlaps prediction (HistoricalUQ.observationInterval heldOut))⟩

private def intervalHull (intervals : List HistoricalUQ.HistoryResult)
    (project : HistoricalUQ.HistoryResult → HistoricalUQ.Interval) (first : HistoricalUQ.HistoryResult) :
    HistoricalUQ.Interval :=
  intervals.foldl (fun hull row => ⟨min hull.lower (project row).lower, max hull.upper (project row).upper⟩)
    (project first)

structure HistoricalProjection where
  identification : String
  originalUQ : String
  state : HistoricalState
  inverseObservation : HistoricalUQ.Observation
  heldOutObservation : HistoricalUQ.Observation
  heldOutId : String
  heldOutProxy : String
  histories : List (HistoricalUQ.History × String)
  results : List HistoricalUQ.HistoryResult
  globalInverse : HistoricalUQ.Interval
  globalPrediction : HistoricalUQ.Interval
  continuous : Option ScientificChainContinuousAge.Replay

/-- Reconstruct a finite chronology state and all conditional inverse and
    held-out envelopes from the original bounded competing-history document. -/
def historicalProjection? (hash : Hasher) (limits : Limits) (bits : Nat) (value : Value) :
    Option HistoricalProjection := do
  let documents ← supportDocuments? (← sourceFields? value)
  let identification ← canonicalDigest? hash limits documents.identification
  let original ← lookup? documents.identification "historical_uq"
  let originalUQ ← canonicalDigest? hash limits original
  let keys := ["format", "model", "chronology", "histories", "inverse_observation", "held_out", "claim"]
  let fields ← (object? keys original).orElse fun _ => object? ("continuous_reference" :: "continuous_claim" :: keys) original
  literal? "scicert-historical-uq/0.1" (← field? fields "format")
  let model ← object? ["identity", "source_digest", "study_sampling", "inference_authority", "sampler_kind"]
    (← field? fields "model")
  let _ ← text? (← field? model "identity")
  let _ ← digest? (← field? model "source_digest")
  let _ ← sampling? (← field? model "study_sampling")
  literal? "robust-model-conditional-enclosure/v1" (← field? model "inference_authority")
  literal? "not-used" (← field? model "sampler_kind")
  let state ← historicalState? bits (← field? fields "chronology")
  let inverse ← historicalObservation? bits [] (← field? fields "inverse_observation")
  let heldOutOriginal ← field? fields "held_out"
  let heldOut ← historicalObservation? bits ["observation_id", "proxy_type"] heldOutOriginal
  let heldOutId ← text? (← lookup? heldOutOriginal "observation_id")
  let heldOutProxy ← text? (← lookup? heldOutOriginal "proxy_type")
  unless inverse.sourceDigest != heldOut.sourceDigest do none
  let .array originals ← field? fields "histories" | none
  unless 2 ≤ originals.length && originals.length ≤ 64 do none
  let histories ← originals.mapM (historicalHistory? bits)
  let ids := histories.map (fun (history, _) => history.historyId)
  unless ids.Nodup && (histories.map (fun (history, _) => { history with historyId := "" })).Nodup do none
  let results := histories.map (fun (history, _) => historicalResult inverse heldOut state.analysisInterval history)
  let first :: rest := results | none
  let globalInverse := intervalHull rest HistoricalUQ.HistoryResult.inverse first
  let globalPrediction := intervalHull rest HistoricalUQ.HistoryResult.prediction first
  let claim ← object? ["retained_histories", "selection", "inverse_enclosures", "prediction_enclosures",
    "global_inverse_enclosure", "global_prediction_enclosure"] (← field? fields "claim")
  literal? "none" (← field? claim "selection")
  let retained ← array? text? (← field? claim "retained_histories")
  let inverses ← object? ids (← field? claim "inverse_enclosures")
  let predictions ← object? ids (← field? claim "prediction_enclosures")
  for result in results do
    let declaredInverse ← historicalInterval? bits (← field? inverses result.historyId)
    let declaredPrediction ← historicalInterval? bits (← field? predictions result.historyId)
    unless declaredInverse == result.inverse && declaredPrediction == result.prediction do none
  let declaredInverse ← historicalInterval? bits (← field? claim "global_inverse_enclosure")
  let declaredPrediction ← historicalInterval? bits (← field? claim "global_prediction_enclosure")
  unless ids.mergeSort == retained && declaredInverse == globalInverse && declaredPrediction == globalPrediction do none
  let continuous ← (field? fields "continuous_reference").mapM fun _ =>
    ScientificChainContinuousAge.replay? bits original (histories.map Prod.fst) inverse heldOut
  some ⟨identification, originalUQ, state, inverse, heldOut, heldOutId, heldOutProxy, histories, results,
    globalInverse, globalPrediction, continuous⟩

def HistoricalProjection.agrees (result : HistoricalProjection) (forcing : ForcingProjection)
    (chronology : ChronologyProjection) : Prop :=
  result.identification = forcing.identification ∧ result.identification = chronology.identification ∧
  result.state.baseline.normalizer = chronology.normalizer ∧
  result.inverseObservation.forcing = forcing.inverse.observationForcing ∧
  result.inverseObservation.sourceDigest = forcing.inverse.observationSource ∧
  result.heldOutObservation.forcing = forcing.heldOut.observationForcing ∧
  result.heldOutObservation.sourceDigest = forcing.heldOut.observationSource

instance (result : HistoricalProjection) (forcing : ForcingProjection) (chronology : ChronologyProjection) :
    Decidable (result.agrees forcing chronology) := by
  unfold HistoricalProjection.agrees
  infer_instance

structure CheckedHistorical {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} (forcing : CheckedForcing dependencies)
    (chronology : CheckedChronology dependencies uncertainties) where
  projection : HistoricalProjection
  original : decodeBytes (historicalProjection? hash limits bits) source limits = some projection
  agrees : projection.agrees forcing.projection chronology.projection

def CheckedChronology.bindHistorical {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} (chronology : CheckedChronology dependencies uncertainties)
    (forcing : CheckedForcing dependencies) : Option (CheckedHistorical forcing chronology) := do
  let ⟨projection, original⟩ ← (decodeBytes (historicalProjection? hash limits bits) source limits).attach
  if agrees : projection.agrees forcing.projection chronology.projection then
    some ⟨projection, original, agrees⟩
  else none

theorem CheckedHistorical.source_meaning {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} {forcing : CheckedForcing dependencies}
    {chronology : CheckedChronology dependencies uncertainties} (historical : CheckedHistorical forcing chronology) :
    Pinned hash source checked.declared.source ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      historicalProjection? hash limits bits document = some historical.projection) ∧
    historical.projection.agrees forcing.projection chronology.projection :=
  ⟨checked.sourcePinned, decodeBytes_sound historical.original, historical.agrees⟩

open GeoLean.Historical.IdentificationSource (MechanismSelection TargetIdentification
  decodeMechanismSelection decodeTargetIdentification)

structure TargetUnits where
  id : String
  meaning : String
  displayUnit : String
  scale : ℚ
  offset : ℚ
  source : String
  dimension : Option (List Int)

def TargetUnits.canonical (units : TargetUnits) (value : ℚ) : ℚ :=
  units.scale * value + units.offset

def TargetUnits.canonicalInterval (units : TargetUnits) (interval : HistoricalUQ.Interval) : HistoricalUQ.Interval :=
  ⟨units.canonical interval.lower, units.canonical interval.upper⟩

private def targetDimension? (value : Value) : Option (List Int) := do
  let entries ← array? (fun wire => match wire with
    | .integer n => if -127 ≤ n ∧ n ≤ 127 then some n else none
    | _ => none) value
  guard (entries.length = 7)
  return entries

private def targetUnits? (bits : Nat) (value : Value) : Option TargetUnits := do
  let keys := ["target_id", "canonical_meaning", "display_unit", "unit_scale", "unit_offset", "source_digest"]
  let fields ← (object? keys value).orElse fun _ => object? ("dimension" :: keys) value
  let scale ← rational? bits (← field? fields "unit_scale")
  unless 0 < scale do none
  some ⟨← text? (← field? fields "target_id"), ← text? (← field? fields "canonical_meaning"),
    ← text? (← field? fields "display_unit"), scale, ← rational? bits (← field? fields "unit_offset"),
    ← digest? (← field? fields "source_digest"), ← (field? fields "dimension").mapM targetDimension?⟩

structure InverseTarget where
  scale : ℚ
  offset : ℚ

def inverseTarget? (bits : Nat) (units : TargetUnits) (value : Value) : Option (Option InverseTarget) := do
  let maps ← scaleMaps? value
  let raw ← (field? maps "inverse_target").mapM fun original => do
    let row ← object? ["target_id", "dimension", "scale", "offset"] original
    literal? units.id (← field? row "target_id")
    let dimension ← targetDimension? (← field? row "dimension")
    guard (units.dimension = some dimension)
    let scale ← rational? bits (← field? row "scale")
    let offset ← rational? bits (← field? row "offset")
    guard (scale ≠ 0)
    return ⟨scale, offset⟩
  return raw

structure WorldObservation where
  id : String
  source : String
  exclusionPremise : String
  originalInterval : HistoricalUQ.Interval

private def worldObservation? (bits : Nat) (baselineSources : List String) (value : Value) :
    Option WorldObservation := do
  let fields ← object? ["observation_id", "observed_value", "observation_error", "dependence", "source_digest",
    "exclusion_assumption_digest"] value
  literal? "independent-of-candidate/v1" (← field? fields "dependence")
  let source ← digest? (← field? fields "source_digest")
  unless !baselineSources.contains source do none
  let center ← rational? bits (← field? fields "observed_value")
  let radius ← nonnegative? bits (← field? fields "observation_error")
  some ⟨← text? (← field? fields "observation_id"), source,
    ← digest? (← field? fields "exclusion_assumption_digest"), HistoricalUQ.enclosure center radius⟩

structure Discrimination where
  observation : WorldObservation
  predictionSource : String
  prediction : HistoricalUQ.Interval
  observed : HistoricalUQ.Interval

def Discrimination.compatible (entry : Discrimination) : Bool :=
  decide (HistoricalUQ.overlaps entry.prediction entry.observed)

structure HistoricalWorld where
  id : String
  history : HistoricalUQ.HistoryResult
  mechanism : String
  target : ℚ
  baselineLikelihood : ℚ
  assumptions : List (String × String)
  comparisons : List Discrimination

def HistoricalWorld.retained (world : HistoricalWorld) : Bool :=
  world.history.heldOutCompatible && world.comparisons.all Discrimination.compatible

def HistoricalWorld.excludedBy (world : HistoricalWorld) : List String :=
  (world.comparisons.filter fun entry => !entry.compatible).map (fun entry => entry.observation.id)

private def historicalWorld? (bits : Nat) (units : TargetUnits) (historical : List HistoricalUQ.HistoryResult)
    (observations : List WorldObservation) (value : Value) : Option HistoricalWorld := do
  let fields ← object? ["world_id", "history_id", "mechanism_id", "target_value", "baseline_likelihood",
    "assumptions", "predictions"] value
  let id ← text? (← field? fields "world_id")
  let historyId ← text? (← field? fields "history_id")
  let history ← historical.find? (fun result => result.historyId == historyId)
  let mechanism ← text? (← field? fields "mechanism_id")
  let target ← rational? bits (← field? fields "target_value")
  let likelihood ← probability? bits (← field? fields "baseline_likelihood")
  unless 0 < likelihood do none
  let assumptions ← object? ["chronology_digest", "physics_digest", "observation_digest", "sampling_digest"]
    (← field? fields "assumptions")
  let premises ← assumptions.mapM fun (name, raw) => do some (name, ← digest? raw)
  let predictions ← object? (observations.map WorldObservation.id) (← field? fields "predictions")
  let comparisons ← observations.mapM fun observation => do
    let fields ← object? ["predicted_value", "prediction_error", "source_digest"] (← field? predictions observation.id)
    let center ← rational? bits (← field? fields "predicted_value")
    let radius ← nonnegative? bits (← field? fields "prediction_error")
    let source ← digest? (← field? fields "source_digest")
    some (Discrimination.mk observation source (units.canonicalInterval (HistoricalUQ.enclosure center radius))
      (units.canonicalInterval observation.originalInterval))
  some ⟨id, history, mechanism, units.canonical target, likelihood, premises, comparisons⟩

structure WorldDecision where
  baseline : List String
  retained : List String
  targetEnclosure : Option HistoricalUQ.Interval
  mechanism : MechanismSelection
  target : TargetIdentification
  deriving DecidableEq

private def worldDecision (baseline retained : List HistoricalWorld) : WorldDecision :=
  let mechanisms := (retained.map HistoricalWorld.mechanism).dedup
  let values := retained.map HistoricalWorld.target
  let enclosure := match values with
    | [] => none
    | first :: rest => some (HistoricalUQ.Interval.mk (rest.foldl min first) (rest.foldl max first))
  let mechanism := if mechanisms.isEmpty then MechanismSelection.emptyWorldClass
    else if mechanisms.length = 1 then .modelConditional else .abstain
  let target := match enclosure with
    | none => TargetIdentification.emptyWorldClass
    | some range => if range.lower = range.upper then .pointModelConditional else .setModelConditional
  ⟨(baseline.map HistoricalWorld.id).mergeSort, (retained.map HistoricalWorld.id).mergeSort, enclosure, mechanism, target⟩

private def declaredWorldDecision? (bits : Nat) (value : Value) : Option WorldDecision := do
  let fields ← object? ["baseline_compatible_worlds", "retained_worlds", "identified_target_enclosure",
    "mechanism_selection", "target_identification", "causal_authority"] value
  literal? "not-established" (← field? fields "causal_authority")
  let baseline ← array? text? (← field? fields "baseline_compatible_worlds")
  let retained ← array? text? (← field? fields "retained_worlds")
  let interval := (← field? fields "identified_target_enclosure")
  let enclosure ← match interval with
    | .null => some none
    | raw => do some (some (← historicalInterval? bits raw))
  let mechanism ← decodeMechanismSelection (← field? fields "mechanism_selection")
  let target ← decodeTargetIdentification (← field? fields "target_identification")
  some ⟨baseline, retained, enclosure, mechanism, target⟩

structure WorldProjection where
  identification : String
  originalUQ : String
  units : TargetUnits
  observations : List WorldObservation
  fossilObservation : WorldObservation
  worlds : List HistoricalWorld
  decision : WorldDecision

/-- Recompute model-conditional finite world retention. The registered chain
    profile admits the original target frame without a transport or intervention. -/
def worldProjection? (hash : Hasher) (limits : Limits) (bits : Nat) (historical : HistoricalProjection)
    (fossil : FossilProjection) (value : Value) : Option WorldProjection := do
  let documents ← supportDocuments? (← sourceFields? value)
  let identification ← canonicalDigest? hash limits documents.identification
  let fields ← object? ["format", "model", "historical_uq", "worlds", "discriminating_observations",
    "causal_identification", "claim"] documents.identification
  literal? "scicert-historical-identification/0.1" (← field? fields "format")
  let model ← object? ["identity", "source_digest", "study_sampling", "target"] (← field? fields "model")
  let _ ← text? (← field? model "identity")
  let _ ← digest? (← field? model "source_digest")
  let _ ← sampling? (← field? model "study_sampling")
  let units ← targetUnits? bits (← field? model "target")
  let uq ← field? fields "historical_uq"
  let originalUQ ← canonicalDigest? hash limits uq
  let chronology ← lookup? uq "chronology"
  let proxy ← lookup? chronology "withheld"
  let chronologySource ← digest? (← lookup? proxy "observation_digest")
  let baselineSources := [historical.inverseObservation.sourceDigest, historical.heldOutObservation.sourceDigest, chronologySource]
  let .array rawObservations ← field? fields "discriminating_observations" | none
  unless 1 ≤ rawObservations.length && rawObservations.length ≤ 64 do none
  let observations ← rawObservations.mapM (worldObservation? bits baselineSources)
  unless (observations.map WorldObservation.id).Nodup do none
  let fossilObservation ← observations.find? (fun row => row.id == fossil.targetObservation)
  let .array rawWorlds ← field? fields "worlds" | none
  unless 2 ≤ rawWorlds.length && rawWorlds.length ≤ 64 do none
  let worlds ← rawWorlds.mapM (historicalWorld? bits units historical.results observations)
  unless (worlds.map HistoricalWorld.id).Nodup && (worlds.map (fun world => world.history.historyId)).Nodup do none
  let baseline := worlds.filter (fun world => world.history.heldOutCompatible)
  unless (baseline.map HistoricalWorld.mechanism).dedup.length ≥ 2 &&
      (baseline.map HistoricalWorld.baselineLikelihood).dedup.length == 1 do none
  let retained := worlds.filter HistoricalWorld.retained
  let decision := worldDecision baseline retained
  let causal ← object? ["argument", "excluded_confounders", "source_digest"] (← field? fields "causal_identification")
  literal? "none/v1" (← field? causal "argument")
  let .array [] ← field? causal "excluded_confounders" | none
  let _ ← digest? (← field? causal "source_digest")
  let declared ← declaredWorldDecision? bits (← field? fields "claim")
  if decision = declared then some ⟨identification, originalUQ, units, observations, fossilObservation, worlds, decision⟩
  else none

def WorldProjection.agrees (result : WorldProjection) (historical : HistoricalProjection) (fossil : FossilProjection) : Prop :=
  result.identification = historical.identification ∧ result.identification = fossil.identification ∧
  result.originalUQ = historical.originalUQ ∧ result.fossilObservation.id = fossil.targetObservation ∧
  result.fossilObservation.source = fossil.inferenceSource ∧
  result.fossilObservation.originalInterval = ⟨fossil.observed.lower, fossil.observed.upper⟩

instance (result : WorldProjection) (historical : HistoricalProjection) (fossil : FossilProjection) :
    Decidable (result.agrees historical fossil) := by
  unfold WorldProjection.agrees
  infer_instance

structure CheckedWorlds {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} {forcing : CheckedForcing dependencies}
    {chronology : CheckedChronology dependencies uncertainties} (historical : CheckedHistorical forcing chronology)
    (fossil : CheckedFossil dependencies uncertainties) where
  projection : WorldProjection
  original : decodeBytes (worldProjection? hash limits bits historical.projection fossil.projection) source limits = some projection
  agrees : projection.agrees historical.projection fossil.projection

def CheckedHistorical.bindWorlds {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} {forcing : CheckedForcing dependencies}
    {chronology : CheckedChronology dependencies uncertainties} (historical : CheckedHistorical forcing chronology)
    (fossil : CheckedFossil dependencies uncertainties) : Option (CheckedWorlds historical fossil) := do
  let ⟨projection, original⟩ ←
    (decodeBytes (worldProjection? hash limits bits historical.projection fossil.projection) source limits).attach
  if agrees : projection.agrees historical.projection fossil.projection then
    some ⟨projection, original, agrees⟩ else none

theorem CheckedWorlds.source_meaning {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} {forcing : CheckedForcing dependencies}
    {chronology : CheckedChronology dependencies uncertainties} {historical : CheckedHistorical forcing chronology}
    {fossil : CheckedFossil dependencies uncertainties} (worlds : CheckedWorlds historical fossil) :
    Pinned hash source checked.declared.source ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      worldProjection? hash limits bits historical.projection fossil.projection document = some worlds.projection) ∧
    worlds.projection.agrees historical.projection fossil.projection :=
  ⟨checked.sourcePinned, decodeBytes_sound worlds.original, worlds.agrees⟩

inductive RewardScope where
  | conditionalFeedback | empiricalDiscovery | productionDecision | trainingReward
  deriving DecidableEq

private def rewardScope? : Value → Option RewardScope
  | .string "model-conditional-scientific-feedback/v1" => some .conditionalFeedback
  | .string "empirical-scientific-discovery/v1" => some .empiricalDiscovery
  | .string "production-decision/v1" => some .productionDecision
  | .string "training-reward/v1" => some .trainingReward
  | _ => none

structure RewardRequest where
  scope : RewardScope
  recordedContractAcceptance : Bool
  recordedKernelCheck : Bool

def rewardRequest? (value : Value) : Option RewardRequest := do
  let fields ← sourceFields? value
  let request ← object? ["requested_scope", "contract_accepted", "kernel_checked"] (← field? fields "reward")
  let scope ← rewardScope? (← field? request "requested_scope")
  let .bool contract ← field? request "contract_accepted" | none
  let .bool kernel ← field? request "kernel_checked" | none
  some ⟨scope, contract, kernel⟩

inductive Usefulness where
  | emptyWorldClass
  | tooWide (width : ℚ)
  | withinLimit (width : ℚ)
  deriving DecidableEq

def WorldDecision.usefulness (decision : WorldDecision) (maximum : ℚ) : Usefulness :=
  match decision.targetEnclosure with
  | none => .emptyWorldClass
  | some range =>
    let width := range.upper - range.lower
    if width ≤ maximum then .withinLimit width else .tooWide width

/-- Exact conditional feedback inputs. A useful set and its requested scope
    are recorded separately from later verified scientific reward premises. -/
structure CheckedUsefulness {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} {forcing : CheckedForcing dependencies}
    {chronology : CheckedChronology dependencies uncertainties} {historical : CheckedHistorical forcing chronology}
    {fossil : CheckedFossil dependencies uncertainties} (worlds : CheckedWorlds historical fossil) where
  requested : RewardRequest
  original : decodeBytes rewardRequest? source limits = some requested
  target : worlds.projection.units.id = checked.claim.target

def CheckedWorlds.bindUsefulness {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} {forcing : CheckedForcing dependencies}
    {chronology : CheckedChronology dependencies uncertainties} {historical : CheckedHistorical forcing chronology}
    {fossil : CheckedFossil dependencies uncertainties} (worlds : CheckedWorlds historical fossil) :
    Option (CheckedUsefulness worlds) := do
  let ⟨reward, original⟩ ← (decodeBytes rewardRequest? source limits).attach
  if target : worlds.projection.units.id = checked.claim.target then some ⟨reward, original, target⟩
  else none

def CheckedUsefulness.decision {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} {forcing : CheckedForcing dependencies}
    {chronology : CheckedChronology dependencies uncertainties} {historical : CheckedHistorical forcing chronology}
    {fossil : CheckedFossil dependencies uncertainties} {worlds : CheckedWorlds historical fossil}
    (_ : CheckedUsefulness worlds) : Usefulness :=
  worlds.projection.decision.usefulness checked.claim.maximumUsefulWidth

theorem CheckedUsefulness.source_meaning {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {uncertainties : CheckedUncertainties checked} {forcing : CheckedForcing dependencies}
    {chronology : CheckedChronology dependencies uncertainties} {historical : CheckedHistorical forcing chronology}
    {fossil : CheckedFossil dependencies uncertainties} {worlds : CheckedWorlds historical fossil}
    (result : CheckedUsefulness worlds) :
    Pinned hash source checked.declared.source ∧ Pinned hash request selected ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      rewardRequest? document = some result.requested) ∧
    worlds.projection.units.id = checked.claim.target ∧
    result.decision = worlds.projection.decision.usefulness checked.claim.maximumUsefulWidth :=
  ⟨checked.sourcePinned, checked.requestPinned, decodeBytes_sound result.original, result.target, rfl⟩

theorem WorldDecision.withinLimit_iff (decision : WorldDecision) (maximum width : ℚ) :
    decision.usefulness maximum = .withinLimit width ↔
    ∃ range, decision.targetEnclosure = some range ∧ width = range.upper - range.lower ∧ width ≤ maximum := by
  cases enclosure : decision.targetEnclosure with
  | none => simp [usefulness, enclosure]
  | some range =>
    by_cases limit : range.upper - range.lower ≤ maximum
    · simp [usefulness, enclosure, limit, eq_comm, and_left_comm] <;> grind
    · simp [usefulness, enclosure, limit] <;> grind

open GeoLean.Dynamics

private def affineEndpointAgrees (rows : List ForcedMultirateHistory.TraceStep) (endpoint : ForcingEndpoint) : Prop :=
  match rows[endpoint.coordinate.stage]? with
  | none => False
  | some row =>
    let stage := row.stage
    let index := endpoint.coordinate.microState
    stage.fastPoints[index]? = some endpoint.fastState ∧
      endpoint.time = stage.start + (stage.finish - stage.start) * (index : ℚ) / (stage.ratio : ℚ)

private instance (rows : List ForcedMultirateHistory.TraceStep) (endpoint : ForcingEndpoint) :
    Decidable (affineEndpointAgrees rows endpoint) := by
  unfold affineEndpointAgrees
  split <;> infer_instance

def affineForcingAgrees {hash limits bits original}
    (schedule : ScientificChainAffineSchedule.Checked hash limits bits original) (forcing : ForcingProjection) : Prop :=
  forcing.start = schedule.source.initial.time ∧ forcing.finish = schedule.last.next.time ∧
    forcing.initialError = schedule.source.initial.totalError ∧
    forcing.stageErrors = schedule.trace.map (fun row => ⟨row.stage.defect, row.stage.roundoff⟩) ∧
    affineEndpointAgrees schedule.trace forcing.inverse ∧ affineEndpointAgrees schedule.trace forcing.heldOut

instance {hash limits bits original} (schedule : ScientificChainAffineSchedule.Checked hash limits bits original)
    (forcing : ForcingProjection) : Decidable (affineForcingAgrees schedule forcing) := by
  unfold affineForcingAgrees
  infer_instance

/-- Stage accuracy from the separately retained branch bytes. The affine
    certificate verifies arithmetic and the defect recurrence on its model. -/
structure CheckedAffinePhysics {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    (forcing : CheckedForcing dependencies) (original : List UInt8) where
  pinned : Pinned hash original forcing.projection.physics
  schedule : ScientificChainAffineSchedule.Checked hash limits bits original
  forcingAgrees : affineForcingAgrees schedule forcing.projection

def CheckedForcing.bindAffinePhysics {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    (forcing : CheckedForcing dependencies) (original : List UInt8) : Option (CheckedAffinePhysics forcing original) := do
  let .isTrue pinned := inferInstanceAs (Decidable (Pinned hash original forcing.projection.physics)) | none
  let schedule ← ScientificChainAffineSchedule.check hash limits bits original
  if agrees : affineForcingAgrees schedule forcing.projection then
    some ⟨pinned, schedule, agrees⟩
  else none

theorem CheckedAffinePhysics.source_meaning {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} {dependencies : CheckedDependencies checked}
    {forcing : CheckedForcing dependencies} {original} (physics : CheckedAffinePhysics forcing original) :
    Pinned hash source checked.declared.source ∧ Pinned hash original forcing.projection.physics ∧
    (∃ value, Grammar.ByteDocument original value ∧ Grammar.Admissible limits original value ∧
      ScientificChainAffineSchedule.decodeOriginal hash limits bits value = some physics.schedule.source) ∧
    affineForcingAgrees physics.schedule forcing.projection :=
  ⟨checked.sourcePinned, physics.pinned, physics.schedule.original_meaning, physics.forcingAgrees⟩

structure StudyContext where
  dated : Sampling
  fossil : Sampling
  identification : Sampling
  inference : Sampling
  deriving DecidableEq

private def modelSampling? (value : Value) : Option Sampling := do
  sampling? (← lookup? (← lookup? value "model") "study_sampling")

def studyContext? (value : Value) : Option StudyContext := do
  let documents ← supportDocuments? (← sourceFields? value)
  let historical ← lookup? documents.identification "historical_uq"
  some ⟨← modelSampling? documents.chronology, ← modelSampling? documents.fossils,
    ← modelSampling? documents.identification, ← modelSampling? (← lookup? historical "chronology")⟩

structure CheckedStudyContext {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) where
  context : StudyContext
  original : decodeBytes studyContext? source limits = some context
  sameSampling : context = ⟨checked.claim.sampling, checked.claim.sampling, checked.claim.sampling, checked.claim.sampling⟩

def Checked.bindStudyContext {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) : Option (CheckedStudyContext checked) := do
  let ⟨context, original⟩ ← (decodeBytes studyContext? source limits).attach
  let declared := checked.claim.sampling
  if same : context = ⟨declared, declared, declared, declared⟩ then some ⟨context, original, same⟩
  else none

theorem CheckedStudyContext.source_meaning {hash selected source request limits bits}
    {checked : Checked hash selected source request limits bits} (bound : CheckedStudyContext checked) :
    Pinned hash source checked.declared.source ∧
    (∃ document, Grammar.ByteDocument source document ∧ Grammar.Admissible limits source document ∧
      studyContext? document = some ⟨checked.claim.sampling, checked.claim.sampling,
        checked.claim.sampling, checked.claim.sampling⟩) := by
  rw [← bound.sameSampling]
  exact ⟨checked.sourcePinned, decodeBytes_sound bound.original⟩

inductive ScientificObligation where
  | coupledPhysicsAccuracy
  | chronologyObservationContradiction
  | chronologyCalibrationPrediction
  | fossilObservationContradiction
  | emptyIdentifiedWorldClass
  | taskUsefulAccuracyThreshold
  | originalMeasurementBinding
  deriving DecidableEq

/-- Full local comparison on one selected original and request. Conditional
    feedback is separate from authenticated acquisition and qualification. -/
structure CheckedInvestigation {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) (physicsOriginal : List UInt8) where
  context : CheckedStudyContext checked
  dependencies : CheckedDependencies checked
  uncertainties : CheckedUncertainties checked
  forcing : CheckedForcing dependencies
  physics : Option (CheckedAffinePhysics forcing physicsOriginal)
  chronology : CheckedChronology dependencies uncertainties
  calibration : CheckedCalibration chronology
  fossil : CheckedFossil dependencies uncertainties
  fossilStudy : CheckedFossilStudy fossil
  history : CheckedHistorical forcing chronology
  worlds : CheckedWorlds history fossil
  useful : CheckedUsefulness worlds

def Checked.replayInvestigation {hash selected source request limits bits}
    (checked : Checked hash selected source request limits bits) (physicsOriginal : List UInt8) :
    Option (CheckedInvestigation checked physicsOriginal) := do
  let context ← checked.bindStudyContext
  let deps ← checked.bindDependencies
  let uncertainties ← checked.bindUncertainties
  let forcing ← deps.bindForcing
  let physics := forcing.bindAffinePhysics physicsOriginal
  let chronology ← deps.bindChronology uncertainties
  let calibration ← chronology.bindCalibration
  let fossil ← deps.bindFossil uncertainties
  let fossilStudy ← fossil.bindStudy
  let history ← chronology.bindHistorical forcing
  let worlds ← history.bindWorlds fossil
  let useful ← worlds.bindUsefulness
  some ⟨context, deps, uncertainties, forcing, physics, chronology, calibration, fossil, fossilStudy, history, worlds, useful⟩

def CheckedInvestigation.checks {hash selected source request limits bits physicsOriginal}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal) :
    List (ScientificObligation × Bool) :=
  let nonempty := match result.useful.decision with | .emptyWorldClass => false | _ => true
  let within := match result.useful.decision with | .tooWide _ => false | _ => true
  [(.coupledPhysicsAccuracy, result.physics.any (fun proof => proof.schedule.accuracyMet)),
    (.chronologyObservationContradiction, result.calibration.projection.compatible),
    (.chronologyCalibrationPrediction, result.calibration.supportsInference),
    (.fossilObservationContradiction, result.fossilStudy.projection.report.allCompatible),
    (.emptyIdentifiedWorldClass, nonempty), (.taskUsefulAccuracyThreshold, within),
    (.originalMeasurementBinding, !checked.requiresMeasurements)]

def CheckedInvestigation.obligations {hash selected source request limits bits physicsOriginal}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal) :
    List ScientificObligation :=
  result.checks.filterMap fun (name, satisfied) => if satisfied then none else some name

def CheckedInvestigation.eligible {hash selected source request limits bits physicsOriginal}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal)
    (purpose : RewardScope) : Bool :=
  purpose == .conditionalFeedback && result.checks.all Prod.snd

theorem CheckedInvestigation.eligible_iff {hash selected source request limits bits physicsOriginal}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal)
    (purpose : RewardScope) : result.eligible purpose = true ↔
    purpose = .conditionalFeedback ∧ (∀ check ∈ result.checks, check.2 = true) := by
  simp [eligible, List.all_eq_true]

theorem CheckedInvestigation.measurements_required {hash selected source request limits bits physicsOriginal}
    {checked : Checked hash selected source request limits bits} (result : CheckedInvestigation checked physicsOriginal)
    (required : checked.requiresMeasurements = true) (purpose : RewardScope) : result.eligible purpose = false := by
  have blocked : (ScientificObligation.originalMeasurementBinding, false) ∈ result.checks := by
    simp [checks, required]
  cases permitted : result.eligible purpose with
  | false => rfl
  | true =>
    have contradiction := ((result.eligible_iff purpose).mp permitted).2 _ blocked
    simp at contradiction

#print axioms Checked.source_meaning
#print axioms Checked.measurement_requirement
#print axioms Uncertainties.groups_preserve
#print axioms CheckedUncertainties.source_meaning
#print axioms CheckedDependencies.source_meaning
#print axioms CheckedForcing.source_meaning
#print axioms CheckedChronology.source_meaning
#print axioms calibrationOffset_congr
#print axioms CheckedCalibration.source_meaning
#print axioms CheckedFossil.source_meaning
#print axioms CheckedFossilStudy.source_meaning
#print axioms CheckedHistorical.source_meaning
#print axioms CheckedWorlds.source_meaning
#print axioms CheckedUsefulness.source_meaning
#print axioms WorldDecision.withinLimit_iff
#print axioms CheckedAffinePhysics.source_meaning
#print axioms CheckedStudyContext.source_meaning
#print axioms CheckedInvestigation.eligible_iff
#print axioms CheckedInvestigation.measurements_required

end GeoLean.Proof.ScientificChainSource
