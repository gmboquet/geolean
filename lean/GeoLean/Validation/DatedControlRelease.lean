import GeoLean.Validation.DatedControlStudy

/-! Admit the independently authenticated dated-control manifest before
opening observation bodies. The host supplies measured original identities,
authenticated availability metadata and the previously exposed public roots. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)
open RegisteredAllowanceOriginals (groupsDisjoint groupsDisjoint_sound)

structure DateReadingReference where
  original : SourceIndex
  availableAt : ℕ
  deriving DecidableEq

structure ReleasedDate where
  control : String
  specimen : SourceIndex
  role : DateRole
  reading : Option DateReadingReference

def Control.releaseIdentity (control : Control) : String × SourceIndex × DateRole :=
  (control.name, control.specimen, control.role)

def ReleasedDate.identity (entry : ReleasedDate) : String × SourceIndex × DateRole :=
  (entry.control, entry.specimen, entry.role)

def ReleasedDate.original (entry : ReleasedDate) : Option SourceIndex :=
  entry.reading.map DateReadingReference.original

def ReleasedDate.Chronological (entry : ReleasedDate) (adoptedAt publishedAt : ℕ) : Prop :=
  match entry.reading with
  | none => True
  | some reading =>
    reading.availableAt ≤ publishedAt ∧ (entry.role = .independent → adoptedAt < reading.availableAt)

instance (entry : ReleasedDate) (adoptedAt publishedAt : ℕ) :
    Decidable (entry.Chronological adoptedAt publishedAt) := by
  unfold ReleasedDate.Chronological
  split <;> infer_instance

structure Release where
  scope : StudyScope
  study : SourceIndex
  publishedAt : ℕ
  dates : List ReleasedDate

def Release.independentSources (release : Release) : List SourceIndex :=
  (release.dates.filter (fun entry => entry.role.reserved)).filterMap ReleasedDate.original

def Release.diagnosticSources (release : Release) : List SourceIndex :=
  (release.dates.filter (fun entry => !entry.role.reserved)).filterMap ReleasedDate.original

private def reading? : Value → Option (Option DateReadingReference)
  | .null => some none
  | value => do
    let fields ← Fields.object? ["original", "available_at"] value
    return some ⟨← ref? fields "original", ← Fields.field? fields "available_at" >>= time?⟩

private def date? (value : Value) : Option ReleasedDate := do
  let fields ← Fields.object? ["control", "specimen", "role", "reading"] value
  return ⟨← Fields.field? fields "control" >>= name?, ← ref? fields "specimen",
    ← Fields.field? fields "role" >>= dateRole?, ← Fields.field? fields "reading" >>= reading?⟩

def decodeRelease (value : Value) : Option Release := do
  let fields ← Fields.object? ["format", "scope", "study", "published_at", "dates"] value
  Fields.literal? "geolean-dated-control-release/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← ref? fields "study",
    ← Fields.field? fields "published_at" >>= time?, ← Fields.field? fields "dates" >>= Fields.array? date?⟩

structure ReleaseSelection where
  original : SourceIndex
  publishedAt : ℕ
  reviewedAt : ℕ
  publicEvidence : List SourceIndex

def ReleaseSelection.exposedSources (publication : ReleaseSelection) (selected : StudySelection)
    (study : Study) (release : Release) : List SourceIndex :=
  let scope := selected.scope
  [publication.original, selected.original, scope.hypothesis, scope.protocol, scope.archive, scope.epochAuthority] ++
    study.controls.flatMap (fun row => [row.specimen, row.location, row.calibration, row.mechanism, row.systematicGroup]) ++
    study.contacts.flatMap (fun row => [row.shallower, row.deeper]) ++
    study.priorSpecimens ++ study.priorReadings ++ publication.publicEvidence ++ release.diagnosticSources

structure CheckedRelease {selected : StudySelection} {studyBytes : Document} {limits : Limits}
    (study : CheckedStudy selected studyBytes limits) (publication : ReleaseSelection) (original : Document) where
  decoded : Decoded decodeRelease original limits
  exact_original : original.Binds publication.original
  exact_context : decoded.val.scope = selected.scope ∧ decoded.val.study = selected.original
  exact_clock : decoded.val.publishedAt = publication.publishedAt
  publication_order : selected.adoptedAt < publication.publishedAt ∧ publication.publishedAt ≤ publication.reviewedAt
  date_order : ∀ entry ∈ decoded.val.dates, entry.Chronological selected.adoptedAt publication.publishedAt
  exact_roster : List.Perm (decoded.val.dates.map ReleasedDate.identity) (study.decoded.val.controls.map Control.releaseIdentity)
  distinct_independent_sources : (decoded.val.independentSources.map SourceIndex.digest).Nodup
  fresh_independent_sources : groupsDisjoint decoded.val.independentSources
    (publication.exposedSources selected study.decoded.val decoded.val) = true

inductive ReleaseFailure
  | originalMismatch
  | releaseRejected
  | contextMismatch
  | clockMismatch
  | custodyRejected
  | rosterMismatch
  | independentAlias
  | previousExposure
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : ReleaseFailure) :
    Except ReleaseFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def admitRelease {selected studyBytes limits} (study : CheckedStudy selected studyBytes limits)
    (publication : ReleaseSelection) (original : Document) :
    Except ReleaseFailure (CheckedRelease study publication original) := do
  let bound ← require (original.Binds publication.original) .originalMismatch
  let decoded ← (match exact : Fields.decodeBytes decodeRelease original.contents limits with
    | none => .error .releaseRejected
    | some found => .ok ⟨found, exact⟩ : Except ReleaseFailure (Decoded decodeRelease original limits))
  let context ← require (decoded.val.scope = selected.scope ∧ decoded.val.study = selected.original) .contextMismatch
  let clock ← require (decoded.val.publishedAt = publication.publishedAt) .clockMismatch
  let order ← require (selected.adoptedAt < publication.publishedAt ∧ publication.publishedAt ≤ publication.reviewedAt)
    .custodyRejected
  let dates ← require (∀ entry ∈ decoded.val.dates, entry.Chronological selected.adoptedAt publication.publishedAt)
    .custodyRejected
  let roster ← require (List.Perm (decoded.val.dates.map ReleasedDate.identity)
    (study.decoded.val.controls.map Control.releaseIdentity)) .rosterMismatch
  let distinct ← require ((decoded.val.independentSources.map SourceIndex.digest).Nodup) .independentAlias
  let fresh ← require (groupsDisjoint decoded.val.independentSources
    (publication.exposedSources selected study.decoded.val decoded.val) = true) .previousExposure
  return ⟨decoded, bound.down, context.down, clock.down, order.down, dates.down, roster.down, distinct.down, fresh.down⟩

theorem CheckedRelease.registered_role {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication original} (checked : CheckedRelease study publication original) {entry : ReleasedDate}
    (enrolled : entry ∈ checked.decoded.val.dates) :
    ∃ control ∈ study.decoded.val.controls, control.releaseIdentity = entry.identity := by
  have registered := checked.exact_roster.mem_iff.mp (List.mem_map.mpr ⟨entry, enrolled, rfl⟩)
  exact List.mem_map.mp registered

theorem CheckedRelease.independent_after_adoption {selected studyBytes limits}
    {study : CheckedStudy selected studyBytes limits} {publication original}
    (checked : CheckedRelease study publication original) {entry : ReleasedDate} {reading : DateReadingReference}
    (enrolled : entry ∈ checked.decoded.val.dates) (role : entry.role = .independent)
    (present : entry.reading = some reading) :
    selected.adoptedAt < reading.availableAt ∧ reading.availableAt ≤ publication.publishedAt := by
  have order := checked.date_order entry enrolled
  rw [ReleasedDate.Chronological, present] at order
  exact ⟨order.2 role, order.1⟩

theorem CheckedRelease.independent_separation {selected studyBytes limits}
    {study : CheckedStudy selected studyBytes limits} {publication original}
    (checked : CheckedRelease study publication original) :
    List.Disjoint (checked.decoded.val.independentSources.map SourceIndex.digest)
      ((publication.exposedSources selected study.decoded.val checked.decoded.val).map SourceIndex.digest) :=
  groupsDisjoint_sound checked.fresh_independent_sources

#print axioms CheckedRelease.registered_role
#print axioms CheckedRelease.independent_after_adoption
#print axioms CheckedRelease.independent_separation

end GeoLean.Validation.DatedControls
