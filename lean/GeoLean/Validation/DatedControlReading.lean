import GeoLean.Validation.DatedControlCalibrationSource
import GeoLean.Validation.DatedControlRelease

/-! Select a date from an admitted release, then bind its original
calibrated observation to the registered control and checked basis. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General (SourceIndex)
open GeoLean.General.TemporalTargetSource (Axis Interval decodeAxis decodeInterval)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)

structure DatePermit {selected : StudySelection} {studyBytes : Document} {limits : Limits}
    {study : CheckedStudy selected studyBytes limits} {publication : ReleaseSelection} {manifest : Document}
    (release : CheckedRelease study publication manifest) (control : Control) where
  entry : ReleasedDate
  registered : control ∈ study.decoded.val.controls
  released : entry ∈ release.decoded.val.dates
  exact_control : entry.identity = control.releaseIdentity

inductive DateReadingFailure
  | unregisteredControl
  | missingReleaseEntry
  | unexpectedBody
  | releasedBodyAbsent
  | originalMismatch
  | readingRejected
  | roleMismatch
  | availabilityMismatch
  | axisMismatch
  | modeMismatch
  | intervalRejected
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : DateReadingFailure) :
    Except DateReadingFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

/-- Return the exact released reference or the explicitly registered absence
before observation bytes are requested. -/
def selectDate {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} (release : CheckedRelease study publication manifest) (control : Control) :
    Except DateReadingFailure (DatePermit release control) := do
  let registered ← require (control ∈ study.decoded.val.controls) .unregisteredControl
  match found : release.decoded.val.dates.find? (fun entry => decide (entry.identity = control.releaseIdentity)) with
  | none => .error .missingReleaseEntry
  | some entry =>
    have same := List.find?_some (p := fun (row : ReleasedDate) => decide (row.identity = control.releaseIdentity)) found
    return ⟨entry, registered.down, List.mem_of_find?_eq_some found,
      of_decide_eq_true same⟩

/-- Request only the original named by the selected release entry.
The caller supplies the body loader and verifies its result with `checkDate`. -/
def DatePermit.loadBody {m : Type → Type} [Monad m] {selected studyBytes limits}
    {study : CheckedStudy selected studyBytes limits} {publication manifest}
    {release : CheckedRelease study publication manifest} {control}
    (permit : DatePermit release control) (load : SourceIndex → m (Option Document)) :
    m (Option Document) :=
  match permit.entry.reading with
  | none => pure none
  | some reference => load reference.original

theorem DatePermit.independent_time {selected studyBytes limits}
    {study : CheckedStudy selected studyBytes limits} {publication manifest}
    {release : CheckedRelease study publication manifest} {control} (permit : DatePermit release control)
    {reference : DateReadingReference} (independent : control.role = .independent)
    (present : permit.entry.reading = some reference) :
    selected.adoptedAt < reference.availableAt ∧ reference.availableAt ≤ publication.publishedAt := by
  have sameRole : permit.entry.role = control.role := congrArg (fun identity => identity.2.2) permit.exact_control
  exact release.independent_after_adoption permit.released (sameRole.trans independent) present

structure ModeReading where
  name : String
  curve : SourceIndex
  calibrated : Interval
  deriving DecidableEq

def ModeReading.identity (mode : ModeReading) : String × SourceIndex := (mode.name, mode.curve)

def CalibrationMode.identity (mode : CalibrationMode) : String × SourceIndex := (mode.name, mode.curve)

structure DateReading where
  scope : StudyScope
  study : SourceIndex
  control : String
  specimen : SourceIndex
  role : DateRole
  location : SourceIndex
  calibration : SourceIndex
  mechanism : SourceIndex
  timeAxis : Axis
  availableAt : ℕ
  modes : List ModeReading

private def modeReading? (value : Value) : Option ModeReading := do
  let fields ← Fields.object? ["id", "curve", "calibrated"] value
  return ⟨← Fields.field? fields "id" >>= name?, ← ref? fields "curve",
    ← Fields.field? fields "calibrated" >>= decodeInterval⟩

def decodeDateReading (value : Value) : Option DateReading := do
  let fields ← Fields.object? ["format", "scope", "study", "control", "specimen", "role",
    "location", "calibration", "mechanism", "axis", "available_at", "modes"] value
  Fields.literal? "geolean-dated-control-reading/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← ref? fields "study",
    ← Fields.field? fields "control" >>= name?, ← ref? fields "specimen",
    ← Fields.field? fields "role" >>= dateRole?, ← ref? fields "location", ← ref? fields "calibration",
    ← ref? fields "mechanism", ← Fields.field? fields "axis" >>= decodeAxis,
    ← Fields.field? fields "available_at" >>= time?, ← Fields.field? fields "modes" >>= Fields.array? modeReading?⟩

def DateReading.Matches (reading : DateReading) (selected : StudySelection) (control : Control) : Prop :=
  reading.scope = selected.scope ∧ reading.study = selected.original ∧
    (reading.control, reading.specimen, reading.role) = control.releaseIdentity ∧
    reading.location = control.location ∧ reading.calibration = control.calibration ∧
    reading.mechanism = control.mechanism

instance (reading : DateReading) (selected : StudySelection) (control : Control) :
    Decidable (reading.Matches selected control) := by
  unfold DateReading.Matches
  infer_instance

structure VerifiedDate (selected : StudySelection) (control : Control) (basis : CalibrationBasis)
    (reference : DateReadingReference) (raw : Document) (limits : Limits) where
  decoded : Decoded decodeDateReading raw limits
  exact_original : raw.Binds reference.original
  exact_control : decoded.val.Matches selected control
  exact_availability : decoded.val.availableAt = reference.availableAt
  exact_axis : decoded.val.timeAxis = basis.timeAxis
  exact_modes : List.Perm (decoded.val.modes.map ModeReading.identity) (basis.modes.map CalibrationMode.identity)
  ordered_intervals : ∀ mode ∈ decoded.val.modes, mode.calibrated.lower ≤ mode.calibrated.upper
  valid_basis_modes : basis.ModesValid

inductive DateReadout (selected : StudySelection) (control : Control)
    (basis : CalibrationBasis) (limits : Limits) : Option DateReadingReference → Option Document → Type
  | missing : DateReadout selected control basis limits none none
  | original {reference raw} (checked : VerifiedDate selected control basis reference raw limits) :
      DateReadout selected control basis limits (some reference) (some raw)

def DateReadout.modes {selected control basis limits reference raw} :
    DateReadout selected control basis limits reference raw → Option (List ModeReading)
  | .missing => none
  | .original checked => some checked.decoded.val.modes

def checkDate {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} {release : CheckedRelease study publication manifest}
    {control : Control} (permit : DatePermit release control)
    {epochBytes basisBytes evidence} {epoch : EpochCertificate selected.scope epochBytes limits}
    (basis : CheckedBasis selected.scope control selected.adoptedAt epoch basisBytes evidence)
    (raw : Option Document) :
    Except DateReadingFailure (DateReadout selected control basis.decoded.val limits permit.entry.reading raw) :=
  match permit.entry.reading, raw with
  | none, none => .ok .missing
  | none, some _ => .error .unexpectedBody
  | some _, none => .error .releasedBodyAbsent
  | some reference, some original => do
    let bound ← require (original.Binds reference.original) .originalMismatch
    let observed ← (match exact : Fields.decodeBytes decodeDateReading original.contents limits with
      | none => .error .readingRejected
      | some found => .ok ⟨found, exact⟩ : Except DateReadingFailure (Decoded decodeDateReading original limits))
    let controlMatch ← require (observed.val.Matches selected control) .roleMismatch
    let time ← require (observed.val.availableAt = reference.availableAt) .availabilityMismatch
    let axis ← require (observed.val.timeAxis = basis.decoded.val.timeAxis) .axisMismatch
    let modes ← require (List.Perm (observed.val.modes.map ModeReading.identity)
      (basis.decoded.val.modes.map CalibrationMode.identity)) .modeMismatch
    let intervals ← require (∀ mode ∈ observed.val.modes, mode.calibrated.lower ≤ mode.calibrated.upper)
      .intervalRejected
    return .original ⟨observed, bound.down, controlMatch.down, time.down, axis.down, modes.down,
      intervals.down, basis.modes⟩

theorem VerifiedDate.registered_mode {selected control basis reference raw limits}
    (checked : VerifiedDate selected control basis reference raw limits) {mode : ModeReading}
    (retained : mode ∈ checked.decoded.val.modes) :
    ∃ registered ∈ basis.modes, registered.identity = mode.identity := by
  have enrolled := checked.exact_modes.mem_iff.mp (List.mem_map.mpr ⟨mode, retained, rfl⟩)
  exact List.mem_map.mp enrolled

#print axioms DatePermit.independent_time
#print axioms VerifiedDate.registered_mode

end GeoLean.Validation.DatedControls
