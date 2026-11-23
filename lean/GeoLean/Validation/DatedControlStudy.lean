import GeoLean.Validation.DatedControlSystematic
import GeoLean.Validation.RegisteredAllowanceEvaluation

/-! Original prospective roles for dated controls. Independent
confirmation requires an originally reserved specimen identity outside
the fitting, calibration, tuned and prior exposure rosters. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)
open RegisteredAllowanceOriginals (groupsDisjoint groupsDisjoint_sound)

structure StudyScope where
  hypothesis : SourceIndex
  protocol : SourceIndex
  archive : SourceIndex
  history : String
  epochAuthority : SourceIndex
  deriving DecidableEq

inductive DateRole where
  | fitting
  | calibration
  | independent
  | tuned
  deriving DecidableEq, Repr

def DateRole.reserved (role : DateRole) : Bool := decide (role = .independent)

structure Control where
  name : String
  specimen : SourceIndex
  location : SourceIndex
  calibration : SourceIndex
  mechanism : SourceIndex
  systematicGroup : SourceIndex
  role : DateRole
  deriving DecidableEq

inductive ContactKind where
  | continuous
  | hiatus
  deriving DecidableEq, Repr

structure RegisteredContact where
  name : String
  shallower : SourceIndex
  deeper : SourceIndex
  kind : ContactKind
  deriving DecidableEq

structure Study where
  scope : StudyScope
  adoptedAt : ℕ
  controls : List Control
  contacts : List RegisteredContact
  priorSpecimens : List SourceIndex
  priorReadings : List SourceIndex

def Study.independentSpecimens (study : Study) : List SourceIndex :=
  (study.controls.filter (fun row => row.role.reserved)).map Control.specimen

def Study.exposedSpecimens (study : Study) : List SourceIndex :=
  (study.controls.filter (fun row => !row.role.reserved)).map Control.specimen ++ study.priorSpecimens

def Study.Valid (study : Study) : Prop :=
  study.controls ≠ [] ∧ (study.controls.map Control.name).Nodup ∧
    (study.contacts.map RegisteredContact.name).Nodup ∧
      groupsDisjoint study.independentSpecimens study.exposedSpecimens = true

instance (study : Study) : Decidable study.Valid := by
  unfold Study.Valid
  infer_instance

abbrev time? := Fields.natural? (2 ^ 63 - 1)
abbrev number? := Fields.rational? 256

def name? (value : Value) : Option String := do
  let .string text := value | none
  guard (!text.isEmpty)
  return text

def scope? (value : Value) : Option StudyScope := do
  let fields ← Fields.object? ["hypothesis", "protocol", "archive", "history", "epoch_authority"] value
  return ⟨← ref? fields "hypothesis", ← ref? fields "protocol", ← ref? fields "archive",
    ← Fields.field? fields "history" >>= name?, ← ref? fields "epoch_authority"⟩

def dateRole? : Value → Option DateRole
  | .string "fitting" => some .fitting
  | .string "calibration" => some .calibration
  | .string "independent" => some .independent
  | .string "hypothesis-tuned" => some .tuned
  | _ => none

private def control? (value : Value) : Option Control := do
  let fields ← Fields.object? ["id", "specimen", "location", "calibration", "mechanism", "systematic_group", "role"] value
  return ⟨← Fields.field? fields "id" >>= name?, ← ref? fields "specimen", ← ref? fields "location",
    ← ref? fields "calibration", ← ref? fields "mechanism", ← ref? fields "systematic_group",
    ← Fields.field? fields "role" >>= dateRole?⟩

private def contactKind? : Value → Option ContactKind
  | .string "continuous" => some .continuous
  | .string "hiatus" => some .hiatus
  | _ => none

private def contact? (value : Value) : Option RegisteredContact := do
  let fields ← Fields.object? ["id", "shallower", "deeper", "kind"] value
  return ⟨← Fields.field? fields "id" >>= name?, ← ref? fields "shallower", ← ref? fields "deeper",
    ← Fields.field? fields "kind" >>= contactKind?⟩

def decodeStudy (value : Value) : Option Study := do
  let fields ← Fields.object? ["format", "scope", "adopted_at", "controls", "contacts", "prior_specimens",
    "prior_readings"] value
  Fields.literal? "geolean-source-bound-dated-controls/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← Fields.field? fields "adopted_at" >>= time?,
    ← Fields.field? fields "controls" >>= Fields.array? control?,
    ← Fields.field? fields "contacts" >>= Fields.array? contact?,
    ← Fields.field? fields "prior_specimens" >>= Fields.array? decodeSourceReference,
    ← Fields.field? fields "prior_readings" >>= Fields.array? decodeSourceReference⟩

structure StudySelection where
  original : SourceIndex
  scope : StudyScope
  adoptedAt : ℕ

structure CheckedStudy (selected : StudySelection) (original : Document) (limits : Limits) where
  decoded : Decoded decodeStudy original limits
  exact_original : original.Binds selected.original
  selection : decoded.val.scope = selected.scope ∧ decoded.val.adoptedAt = selected.adoptedAt
  roles : decoded.val.Valid

inductive StudyFailure
  | originalMismatch
  | studyRejected
  | selectionMismatch
  | partitionRejected
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : StudyFailure) :
    Except StudyFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def preflightStudy (selected : StudySelection) (original : Document) (limits : Limits) :
    Except StudyFailure (CheckedStudy selected original limits) := do
  let bound ← require (original.Binds selected.original) .originalMismatch
  let study ← (match exact : Fields.decodeBytes decodeStudy original.contents limits with
    | none => .error .studyRejected
    | some found => .ok ⟨found, exact⟩ : Except StudyFailure (Decoded decodeStudy original limits))
  let context ← require (study.val.scope = selected.scope ∧ study.val.adoptedAt = selected.adoptedAt) .selectionMismatch
  let roles ← require study.val.Valid .partitionRejected
  return ⟨study, bound.down, context.down, roles.down⟩

theorem CheckedStudy.independent_separation {selected original limits} (checked : CheckedStudy selected original limits) :
    List.Disjoint (checked.decoded.val.independentSpecimens.map SourceIndex.digest)
      (checked.decoded.val.exposedSpecimens.map SourceIndex.digest) :=
  groupsDisjoint_sound checked.roles.2.2.2

#print axioms CheckedStudy.independent_separation

end GeoLean.Validation.DatedControls
