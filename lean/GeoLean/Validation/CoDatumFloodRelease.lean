import GeoLean.Validation.CoDatumFloodPartition

/-! The original release manifest is public metadata. It binds each
reserved observation key to one original reading or an explicit absence
before the verifier opens the released bodies. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)
open RegisteredAllowanceOriginals (groupsDisjoint groupsDisjoint_sound)

structure ReleasedReading where
  key : SourceIndex
  original : Option SourceIndex
  deriving DecidableEq

structure Release where
  scope : SurveyScope
  plan : SourceIndex
  run : SourceIndex
  partition : SourceIndex
  acquiredAt : ℕ
  publishedAt : ℕ
  readings : List ReleasedReading

def Release.readingSources (release : Release) : List SourceIndex := release.readings.filterMap ReleasedReading.original

private def optionalRef? : Value → Option (Option SourceIndex)
  | .null => some none
  | value => (decodeSourceReference value).map some

private def reading? (value : Value) : Option ReleasedReading := do
  let fields ← Fields.object? ["key", "original"] value
  return ⟨← ref? fields "key", ← Fields.field? fields "original" >>= optionalRef?⟩

def decodeRelease (value : Value) : Option Release := do
  let fields ← Fields.object? ["format", "scope", "plan", "run", "partition",
    "acquired_at", "published_at", "readings"] value
  Fields.literal? "geolean-codatum-flood-release/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← ref? fields "plan", ← ref? fields "run", ← ref? fields "partition",
    ← Fields.field? fields "acquired_at" >>= second?, ← Fields.field? fields "published_at" >>= second?,
    ← Fields.field? fields "readings" >>= Fields.array? reading?⟩

structure ReleaseSelection where
  original : SourceIndex
  acquiredAt : ℕ
  publishedAt : ℕ
  reviewedAt : ℕ
  publicEvidence : List SourceIndex

def ReleaseSelection.publicSources (selected : ReleaseSelection) (plan : PlanSelection)
    (patches : List Patch) (run : RunSelection) (partition : Partition) : List SourceIndex :=
  let scope := plan.scope
  let observed := run.identity
  [selected.original, plan.original, plan.method, plan.partition,
    scope.candidate, scope.model, scope.mesh, scope.targetMap, scope.frame, scope.datum, scope.clock,
    run.original, observed.implementation, observed.environment, observed.inputs, observed.workload,
    observed.observerReceipt, observed.output] ++
    patches.flatMap (fun patch => [patch.support, patch.calibration]) ++
    partition.heldOutKeys ++ partition.priorKeys ++ partition.priorReadingSources ++ selected.publicEvidence

structure CheckedRelease {selected : PlanSelection} {planBytes : Document} {limits : Limits}
    {plan : CheckedPlan selected planBytes limits} {partitionBytes : Document} {selectedRun : RunSelection}
    {runBytes : Document} (partition : CheckedPartition plan partitionBytes) (run : CheckedRun plan selectedRun runBytes)
    (publication : ReleaseSelection) (original : Document) where
  decoded : Decoded decodeRelease original limits
  exact_original : original.Binds publication.original
  exact_context : decoded.val.scope = selected.scope ∧ decoded.val.plan = selected.original ∧
    decoded.val.run = selectedRun.original ∧ decoded.val.partition = selected.partition
  exact_clock : decoded.val.acquiredAt = publication.acquiredAt ∧ decoded.val.publishedAt = publication.publishedAt
  prospective : selectedRun.finishedAt < publication.acquiredAt ∧
    publication.acquiredAt ≤ publication.publishedAt ∧ publication.publishedAt ≤ publication.reviewedAt
  exact_slots :
    List.Perm (decoded.val.readings.map ReleasedReading.key) partition.decoded.val.heldOutKeys.eraseDups
  separate_keys : (decoded.val.readings.map (fun row => row.key.digest)).Nodup
  unique_sources : (decoded.val.readingSources.map SourceIndex.digest).Nodup
  private_sources : groupsDisjoint decoded.val.readingSources
    (publication.publicSources selected plan.decoded.val.patches selectedRun partition.decoded.val) = true

inductive ReleaseFailure
  | originalMismatch
  | releaseRejected
  | contextMismatch
  | clockMismatch
  | custodyRejected
  | wrongRoster
  | readingAlias
  | previousExposure
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : ReleaseFailure) :
    Except ReleaseFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def admitRelease {selected planBytes limits} {plan : CheckedPlan selected planBytes limits}
    {partitionBytes selectedRun runBytes} (partition : CheckedPartition plan partitionBytes)
    (run : CheckedRun plan selectedRun runBytes) (publication : ReleaseSelection) (original : Document) :
    Except ReleaseFailure (CheckedRelease partition run publication original) := do
  let bound ← require (original.Binds publication.original) .originalMismatch
  let decoded ← (match exact : Fields.decodeBytes decodeRelease original.contents limits with
    | none => .error .releaseRejected
    | some found => .ok ⟨found, exact⟩ : Except ReleaseFailure (Decoded decodeRelease original limits))
  let context ← require (decoded.val.scope = selected.scope ∧ decoded.val.plan = selected.original ∧
    decoded.val.run = selectedRun.original ∧ decoded.val.partition = selected.partition) .contextMismatch
  let clock ← require (decoded.val.acquiredAt = publication.acquiredAt ∧ decoded.val.publishedAt = publication.publishedAt)
    .clockMismatch
  let chronology ← require (selectedRun.finishedAt < publication.acquiredAt ∧
    publication.acquiredAt ≤ publication.publishedAt ∧ publication.publishedAt ≤ publication.reviewedAt) .custodyRejected
  let roster ← require (List.Perm (decoded.val.readings.map ReleasedReading.key) partition.decoded.val.heldOutKeys.eraseDups)
    .wrongRoster
  let distinct ← require ((decoded.val.readings.map (fun row => row.key.digest)).Nodup ∧
    (decoded.val.readingSources.map SourceIndex.digest).Nodup) .readingAlias
  let heldOut ← require (groupsDisjoint decoded.val.readingSources
    (publication.publicSources selected plan.decoded.val.patches selectedRun partition.decoded.val) = true) .previousExposure
  return ⟨decoded, bound.down, context.down, clock.down, chronology.down, roster.down, distinct.down.1,
    distinct.down.2, heldOut.down⟩

theorem CheckedRelease.disjoint_public_originals {selected planBytes limits} {plan : CheckedPlan selected planBytes limits}
    {partitionBytes selectedRun runBytes} {partition : CheckedPartition plan partitionBytes}
    {run : CheckedRun plan selectedRun runBytes} {publication original}
    (checked : CheckedRelease partition run publication original) :
    List.Disjoint (checked.decoded.val.readingSources.map SourceIndex.digest)
      ((publication.publicSources selected plan.decoded.val.patches selectedRun partition.decoded.val).map SourceIndex.digest) :=
  groupsDisjoint_sound checked.private_sources

#print axioms CheckedRelease.disjoint_public_originals

end GeoLean.Validation.CoDatumFloodObservation
