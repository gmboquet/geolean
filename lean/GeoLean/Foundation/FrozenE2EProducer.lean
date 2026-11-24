import GeoLean.Statistics.SyntheticBernoulliSource
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Apply the existing base-arm Bernoulli certificate to one verifier-selected
W51 request and its exact measured artifacts. The host authenticates these
digests, builds, role assignments and precommitment. The kernel compares the
actual request and output documents and checks the finite likelihood. -/
namespace GeoLean.Foundation.FrozenE2EProducer

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Statistics.SyntheticBernoulli
open GeoLean.Statistics.SyntheticBernoulliSource
  (DigestBinding SourceData OriginalCertificate decodeSource decodeInput decodeSeedStream decodeSamples
    decodeProducer decodeReference booleanLiteral?)

structure Arm (α : Type) where
  source : α
  stream : α
  samples : α
  producer : α
  reference : α
  deriving DecidableEq

def Arm.list (arm : Arm α) : List α :=
  [arm.source, arm.stream, arm.samples, arm.producer, arm.reference]

def Arm.map (f : α → β) (arm : Arm α) : Arm β :=
  ⟨f arm.source, f arm.stream, f arm.samples, f arm.producer, f arm.reference⟩

structure Original where
  bytes : List UInt8
  measuredDigest : String

structure Documents where
  request : Original
  base : Arm Original

structure Method where
  callable : String
  algorithm : String
  version : String
  ancestry : List String
  outputFormat : String
  deriving DecidableEq

structure Runtime where
  implementation : String
  version : String
  major : Nat
  minor : Nat
  patch : Nat
  cacheTag : String
  deriving DecidableEq

structure Build where
  moduleName : String
  moduleDigest : String
  lineage : String
  build : String
  runtime : Runtime
  deriving DecidableEq

structure OutputSelection where
  method : Method
  build : Build
  commandDigest : String

structure Selection where
  request : String
  raw : Arm String
  semantic : DigestBinding
  caseIdentity : String
  seed : String
  producer : OutputSelection
  reference : OutputSelection
  protectedConfirmation : String

private abbrev Obj := List (String × Value)

private def text? : Value → Option String
  | .string value => if value.isEmpty then none else some value
  | _ => none

private def digest? (value : Value) : Option String := do
  let digest ← text? value
  guard (Graph.digestSyntax digest)
  return digest

private def method? (value : Value) : Option Method := do
  let fields ← object? ["id", "algorithm", "version", "ancestry", "output_format"] value
  return ⟨← field? fields "id" >>= text?, ← field? fields "algorithm" >>= text?,
    ← field? fields "version" >>= text?, ← field? fields "ancestry" >>= array? text?,
    ← field? fields "output_format" >>= text?⟩

private def runtime? (value : Value) : Option Runtime := do
  let fields ← object? ["implementation", "version", "version_info", "cache_tag"] value
  let [major, minor, patch] ← field? fields "version_info" >>= array? (natural? 65535) | none
  return ⟨← field? fields "implementation" >>= text?, ← field? fields "version" >>= text?,
    major, minor, patch, ← field? fields "cache_tag" >>= text?⟩

private def build? (value : Value) : Option Build := do
  let fields ← object? ["module", "module_sha256", "implementation_lineage", "build", "python_runtime"] value
  return ⟨← field? fields "module" >>= text?, ← field? fields "module_sha256" >>= digest?,
    ← field? fields "implementation_lineage" >>= text?, ← field? fields "build" >>= text?,
    ← field? fields "python_runtime" >>= runtime?⟩

private def rootNames (name : String) : Arm String :=
  ⟨name ++ "_source_sha256", name ++ "_seed_stream_sha256", name ++ "_samples_sha256",
    name ++ "_producer_output_sha256", name ++ "_reference_output_sha256"⟩

private def readRoots (fields : Obj) (name : String) : Option (Arm String) := do
  let names := rootNames name
  return ⟨← field? fields names.source >>= digest?, ← field? fields names.stream >>= digest?,
    ← field? fields names.samples >>= digest?, ← field? fields names.producer >>= digest?,
    ← field? fields names.reference >>= digest?⟩

structure Request where
  base : Arm String
  otherRoots : List String

def decodeRequest (selected : Selection) (value : Value) : Option Request := do
  let arms := ["base", "changed_probability", "changed_seed"]
  let fields ← object? (["format", "profile", "producer", "reference", "options", "scope"] ++
    arms.flatMap (fun arm => (rootNames arm).list)) value
  literal? "scicert-w51-statistical-producer-request/0.1" (← field? fields "format")
  literal? "original-byte-three-run-iid-bernoulli-producer-reference/v1" (← field? fields "profile")
  let producer ← field? fields "producer" >>= method?
  let reference ← field? fields "reference" >>= method?
  guard (producer = selected.producer.method ∧ reference = selected.reference.method)
  let base ← readRoots fields "base"
  let changedProbability ← readRoots fields "changed_probability"
  let changedSeed ← readRoots fields "changed_seed"
  return ⟨base, changedProbability.list ++ changedSeed.list⟩

inductive Role where
  | producer
  | reference

private def Role.tag : Role → String
  | .producer => "producer"
  | .reference => "reference"

private def Role.select (role : Role) (selected : Selection) : OutputSelection :=
  match role with
  | .producer => selected.producer
  | .reference => selected.reference

private def Role.output (role : Role) (digests : DigestBinding) : String :=
  match role with
  | .producer => digests.producerOutput
  | .reference => digests.referenceOutput

def commandArguments (role : Role) (digests : DigestBinding) : List String :=
  ["scicert-statistical-" ++ role.tag, "--source", digests.source, "--seed-stream", digests.seedStream,
    "--samples", digests.samples, "--output", role.output digests]

def decodeCommand (selected : Selection) (role : Role) (value : Value) : Option (List String) := do
  let .object root := value | none
  let expected := role.select selected
  let method ← field? root role.tag >>= method?
  let build ← field? root "code" >>= build?
  guard (method = expected.method ∧ build = expected.build)
  if let .producer := role then
    let execution ← field? root "execution" >>= object? ["producer_reported_status", "authoritative"]
    literal? "COMPLETED" (← field? execution "producer_reported_status")
    booleanLiteral? false (← field? execution "authoritative")
  let command ← object? ["kind", "external_process_executed", "argv", "source_digest", "seed_stream_digest",
    "samples_digest", "output_digest", "command_digest"] (← field? root "command")
  literal? "reproducible-in-process-command/v1" (← field? command "kind")
  booleanLiteral? false (← field? command "external_process_executed")
  literal? selected.semantic.source (← field? command "source_digest")
  literal? selected.semantic.seedStream (← field? command "seed_stream_digest")
  literal? selected.semantic.samples (← field? command "samples_digest")
  literal? (role.output selected.semantic) (← field? command "output_digest")
  literal? expected.commandDigest (← field? command "command_digest")
  let args ← field? command "argv" >>= array? text?
  guard (args = commandArguments role selected.semantic)
  return args

def protectedRoles (selected : Selection) (request : Request) : List String :=
  [selected.request, selected.semantic.source, selected.semantic.seedStream, selected.semantic.samples,
    selected.semantic.producerOutput, selected.semantic.referenceOutput,
    selected.producer.commandDigest, selected.reference.commandDigest,
    selected.producer.build.moduleDigest, selected.reference.build.moduleDigest] ++
  request.base.list ++ request.otherRoots

abbrev Decoded {α : Type} (decode : Value → Option α) (original : Original) (limits : Limits) :=
  {result : α // decodeBytes decode original.bytes limits = some result}

structure Checked (selected : Selection) (original : Documents) (limits : Limits) where
  request : Decoded (decodeRequest selected) original.request limits
  request_exact : original.request.measuredDigest = selected.request ∧ request.val.base = selected.raw
  original_exact : original.base.map Original.measuredDigest = selected.raw
  confirmation_excluded : selected.protectedConfirmation ∉ protectedRoles selected request.val
  producer_command : decodeBytes (decodeCommand selected .producer) original.base.producer.bytes limits =
    some (commandArguments .producer selected.semantic)
  reference_command : decodeBytes (decodeCommand selected .reference) original.base.reference.bytes limits =
    some (commandArguments .reference selected.semantic)
  source : SourceData
  claim : Claim
  numerical : OriginalCertificate original.base.source.bytes original.base.stream.bytes original.base.samples.bytes
    original.base.producer.bytes original.base.reference.bytes limits selected.caseIdentity selected.seed
    selected.semantic source claim

inductive Failure where
  | originalMismatch | requestRejected | requestMismatch | malformedIdentity | confirmationAlias | roleAliases
  | producerCommandMismatch | referenceCommandMismatch | sourceRejected | streamRejected | samplesRejected
  | producerOutputRejected | referenceOutputRejected | likelihoodMismatch
  deriving DecidableEq, Repr

private def require (p : Prop) [Decidable p] (failure : Failure) : Except Failure (PLift p) :=
  if proved : p then .ok ⟨proved⟩ else .error failure

private def read {α : Type} (decoder : Value → Option α) (original : Original) (limits : Limits)
    (failure : Failure) : Except Failure (Decoded decoder original limits) :=
  match proof : decodeBytes decoder original.bytes limits with
  | none => .error failure
  | some result => .ok ⟨result, proof⟩

private def expectedCommand (selected : Selection) (role : Role) (original : Original) (limits : Limits)
    (failure : Failure) : Except Failure
      (PLift (decodeBytes (decodeCommand selected role) original.bytes limits =
        some (commandArguments role selected.semantic))) := do
  let command ← read (decodeCommand selected role) original limits failure
  let expected ← require (command.val = commandArguments role selected.semantic) failure
  return ⟨command.property.trans (congrArg some expected.down)⟩

/-- Reopen the exact base originals. Confirmation is only an independently
selected identifier for exclusion and no confirmation input is accepted. -/
def check (selected : Selection) (original : Documents) (limits : Limits) :
    Except Failure (Checked selected original limits) := do
  let originals ← require (original.request.measuredDigest = selected.request ∧
    original.base.map Original.measuredDigest = selected.raw) .originalMismatch
  let request ← read (decodeRequest selected) original.request limits .requestRejected
  let base ← require (request.val.base = selected.raw) .requestMismatch
  let roles := protectedRoles selected request.val
  let _ ← require (Graph.digestSyntax selected.protectedConfirmation = true ∧
    roles.all Graph.digestSyntax = true) .malformedIdentity
  let registered ← require (selected.protectedConfirmation ∉ roles) .confirmationAlias
  let _ ← require ((request.val.base.list ++ request.val.otherRoots).Nodup ∧
    selected.producer.method.callable ≠ selected.reference.method.callable ∧
    selected.producer.build.lineage ≠ selected.reference.build.lineage) .roleAliases
  let producerCommand ← expectedCommand selected .producer original.base.producer limits .producerCommandMismatch
  let referenceCommand ← expectedCommand selected .reference original.base.reference limits .referenceCommandMismatch
  let source ← read (decodeSource selected.caseIdentity selected.seed) original.base.source limits .sourceRejected
  let stream ← read (decodeSeedStream selected.semantic selected.seed source.val) original.base.stream limits .streamRejected
  let samples ← read (decodeSamples selected.semantic source.val) original.base.samples limits .samplesRejected
  let producer ← read (decodeProducer selected.semantic selected.caseIdentity source.val samples.val)
    original.base.producer limits .producerOutputRejected
  let reference ← read (decodeReference selected.semantic selected.caseIdentity source.val samples.val)
    original.base.reference limits .referenceOutputRejected
  let claim : Claim := ⟨source.val.probability, samples.val, producer.val,
    successes samples.val, failures samples.val, reference.val⟩
  let valid ← require (Valid claim) .likelihoodMismatch
  let certificate : OriginalCertificate _ _ _ _ _ limits selected.caseIdentity selected.seed
      selected.semantic source.val claim :=
    ⟨source.property, by cases stream with | mk result proof => cases result; exact proof, samples.property,
      producer.property, reference.property, valid.down⟩
  return ⟨request, ⟨originals.down.1, base.down⟩, originals.down.2, registered.down,
    producerCommand.down, referenceCommand.down, source.val, claim, certificate⟩

theorem Checked.same_selected_likelihood {selected original limits} (checked : Checked selected original limits) :
    GeoLean.Statistics.SyntheticBernoulliSource.Meaning original.base.source.bytes original.base.stream.bytes
      original.base.samples.bytes original.base.producer.bytes original.base.reference.bytes limits
      selected.caseIdentity selected.seed selected.semantic checked.source checked.claim ∧
    checked.claim.sequentialLikelihood = checked.claim.sufficientLikelihood :=
  checked.numerical.sound

theorem Checked.protected_confirmation_excluded {selected original limits}
    (checked : Checked selected original limits) :
    selected.protectedConfirmation ∉ selected.raw.list ∧
    selected.protectedConfirmation ∉ checked.request.val.otherRoots := by
  rw [← checked.request_exact.2]
  exact ⟨fun member => checked.confirmation_excluded (by simp [protectedRoles, member]),
    fun member => checked.confirmation_excluded (by simp [protectedRoles, member])⟩

#print axioms Checked.same_selected_likelihood
#print axioms Checked.protected_confirmation_excluded

end GeoLean.Foundation.FrozenE2EProducer
