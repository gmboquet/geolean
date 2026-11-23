import GeoLean.Validation.DatedControlStudy

/-! Adopt the exact calendar axis and calibration alternatives before
release. The original source roster distinguishes the applied curve,
laboratory residual, reservoir and shared systematic warrants. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General (SourceIndex)
open GeoLean.General.TemporalTargetSource (Axis decodeAxis)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)
open SharedSystematicConsistency (Band)
open RegisteredAllowanceOriginals (originalsBind originalsBind_pairwise)

private def authorisedAxis? (original : SourceIndex) (value : Value) : Option Axis := do
  let fields ← Fields.object? ["convention_id", "canonical_meaning", "unit", "direction", "epoch_offset"] value
  decodeAxis (.object (("source_digest", .string original.digest) :: fields))

def decodeEpoch (original : SourceIndex) (value : Value) : Option (List Axis) := do
  let fields ← Fields.object? ["format", "axes"] value
  Fields.literal? "geolean-dated-control-epoch-authority/1" (← Fields.field? fields "format")
  let axes ← Fields.field? fields "axes" >>= Fields.array? (authorisedAxis? original)
  guard (axes ≠ [] ∧ (axes.map Axis.conventionId).Nodup)
  return axes

structure EpochCertificate (scope : StudyScope) (original : Document) (limits : Limits) where
  decoded : Decoded (decodeEpoch scope.epochAuthority) original limits
  exact_original : original.Binds scope.epochAuthority

structure CorrectionEvidence where
  band : Band
  original : SourceIndex

structure CalibrationMode where
  name : String
  curve : SourceIndex
  laboratory : CorrectionEvidence
  reservoir : CorrectionEvidence
  systematic : CorrectionEvidence

def CalibrationMode.terms (mode : CalibrationMode) : Corrections :=
  ⟨mode.laboratory.band, mode.reservoir.band, mode.systematic.band⟩

def CalibrationMode.sources (mode : CalibrationMode) : List SourceIndex :=
  [mode.curve, mode.laboratory.original, mode.reservoir.original, mode.systematic.original]

structure CalibrationBasis where
  scope : StudyScope
  control : String
  specimen : SourceIndex
  location : SourceIndex
  systematicGroup : SourceIndex
  timeAxis : Axis
  issuedAt : ℕ
  modes : List CalibrationMode

private def correction? (value : Value) : Option CorrectionEvidence := do
  let fields ← Fields.object? ["original", "band_years"] value
  return ⟨← Fields.field? fields "band_years" >>= SharedBiasOriginals.band? 256, ← ref? fields "original"⟩

private def mode? (value : Value) : Option CalibrationMode := do
  let fields ← Fields.object? ["id", "curve", "laboratory", "reservoir", "systematic"] value
  return ⟨← Fields.field? fields "id" >>= name?, ← ref? fields "curve",
    ← Fields.field? fields "laboratory" >>= correction?, ← Fields.field? fields "reservoir" >>= correction?,
    ← Fields.field? fields "systematic" >>= correction?⟩

def decodeBasis (value : Value) : Option CalibrationBasis := do
  let fields ← Fields.object? ["format", "scope", "control", "specimen", "location", "systematic_group",
    "axis", "issued_at", "modes"] value
  Fields.literal? "geolean-dated-control-calibration-basis/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← Fields.field? fields "control" >>= name?,
    ← ref? fields "specimen", ← ref? fields "location", ← ref? fields "systematic_group",
    ← Fields.field? fields "axis" >>= decodeAxis, ← Fields.field? fields "issued_at" >>= time?,
    ← Fields.field? fields "modes" >>= Fields.array? mode?⟩

def CalibrationBasis.ModesValid (basis : CalibrationBasis) : Prop :=
  basis.modes.length > 0 ∧ (basis.modes.map CalibrationMode.name).Nodup ∧
    ∀ mode ∈ basis.modes, mode.terms.Valid

instance (basis : CalibrationBasis) : Decidable basis.ModesValid := by
  unfold CalibrationBasis.ModesValid
  infer_instance

structure CheckedBasis (scope : StudyScope) (control : Control) (adoptedAt : ℕ)
    {epochOriginal : Document} {limits : Limits} (epoch : EpochCertificate scope epochOriginal limits)
    (original : Document) (evidence : List Document) where
  decoded : Decoded decodeBasis original limits
  exact_original : original.Binds control.calibration
  exact_role : decoded.val.scope = scope ∧ decoded.val.control = control.name ∧
    decoded.val.specimen = control.specimen ∧ decoded.val.location = control.location ∧
      decoded.val.systematicGroup = control.systematicGroup
  exact_axis : decoded.val.timeAxis ∈ epoch.decoded.val
  prospective : decoded.val.issuedAt ≤ adoptedAt
  modes : decoded.val.ModesValid
  exact_evidence : originalsBind evidence (decoded.val.modes.flatMap CalibrationMode.sources) = true

inductive CalibrationFailure
  | epochMismatch
  | epochRejected
  | originalMismatch
  | calibrationRejected
  | roleMismatch
  | unsupportedAxis
  | lateBasis
  | invalidAlternatives
  | evidenceMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : CalibrationFailure) :
    Except CalibrationFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def checkEpoch (scope : StudyScope) (original : Document) (limits : Limits) :
    Except CalibrationFailure (EpochCertificate scope original limits) := do
  let bound ← require (original.Binds scope.epochAuthority) .epochMismatch
  match exact : Fields.decodeBytes (decodeEpoch scope.epochAuthority) original.contents limits with
  | none => .error .epochRejected
  | some axes => return ⟨⟨axes, exact⟩, bound.down⟩

def checkBasis (scope : StudyScope) (control : Control) (adoptedAt : ℕ) {epochOriginal limits}
    (epoch : EpochCertificate scope epochOriginal limits) (original : Document) (evidence : List Document) :
    Except CalibrationFailure (CheckedBasis scope control adoptedAt epoch original evidence) := do
  let bound ← require (original.Binds control.calibration) .originalMismatch
  let basis ← (match exact : Fields.decodeBytes decodeBasis original.contents limits with
    | none => .error .calibrationRejected
    | some found => .ok ⟨found, exact⟩ : Except CalibrationFailure (Decoded decodeBasis original limits))
  let role ← require (basis.val.scope = scope ∧ basis.val.control = control.name ∧
    basis.val.specimen = control.specimen ∧ basis.val.location = control.location ∧
      basis.val.systematicGroup = control.systematicGroup) .roleMismatch
  let axis ← require (basis.val.timeAxis ∈ epoch.decoded.val) .unsupportedAxis
  let time ← require (basis.val.issuedAt ≤ adoptedAt) .lateBasis
  let modes ← require basis.val.ModesValid .invalidAlternatives
  let cited ← require (originalsBind evidence (basis.val.modes.flatMap CalibrationMode.sources) = true) .evidenceMismatch
  return ⟨basis, bound.down, role.down, axis.down, time.down, modes.down, cited.down⟩

theorem CheckedBasis.evidence_matches {scope control adoptedAt epochOriginal limits}
    {epoch : EpochCertificate scope epochOriginal limits} {original evidence}
    (checked : CheckedBasis scope control adoptedAt epoch original evidence) :
    List.Forall₂ Document.Binds evidence (checked.decoded.val.modes.flatMap CalibrationMode.sources) :=
  originalsBind_pairwise checked.exact_evidence

#print axioms CheckedBasis.evidence_matches

end GeoLean.Validation.DatedControls
