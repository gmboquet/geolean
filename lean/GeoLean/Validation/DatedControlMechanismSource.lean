import GeoLean.Validation.DatedControlCalibrationSource

/-! The selected physical mechanism has original, horizon-specific
evidence. A mixed source preserves the labelled original components. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)
open SharedSystematicConsistency (Band)
open RegisteredAllowanceOriginals (originalsBind originalsBind_pairwise)

inductive MechanismBasis where
  | inSitu (warrant : SourceIndex)
  | reworked (warrant : SourceIndex) (lead : Option Band)
  | mixed (warrant : SourceIndex) (components : List SourceComponent)

def MechanismBasis.mechanism : MechanismBasis → Mechanism
  | .inSitu _ => .inSitu
  | .reworked _ lead => .reworked lead
  | .mixed _ _ => .mixed

def MechanismBasis.sources : MechanismBasis → List SourceIndex
  | .inSitu warrant | .reworked warrant _ => [warrant]
  | .mixed warrant components => warrant :: components.map SourceComponent.origin

def MechanismBasis.Valid : MechanismBasis → Prop
  | .inSitu _ => True
  | .reworked _ lead => (Mechanism.reworked lead).Valid
  | .mixed _ components => mixtureValid components

instance (basis : MechanismBasis) : Decidable basis.Valid := by
  cases basis <;> unfold MechanismBasis.Valid <;> infer_instance

structure MechanismRecord where
  scope : StudyScope
  control : String
  specimen : SourceIndex
  location : SourceIndex
  issuedAt : ℕ
  basis : MechanismBasis

private def component? (value : Value) : Option SourceComponent := do
  let fields ← Fields.object? ["original", "material_age_years", "mass"] value
  return ⟨← ref? fields "original", ← Fields.field? fields "material_age_years" >>= SharedBiasOriginals.band? 256,
    ← Fields.field? fields "mass" >>= number?⟩

private def nullableBand? : Value → Option (Option Band)
  | .null => some none
  | v => (SharedBiasOriginals.band? 256 v).map some

private def mechanism? (value : Value) : Option MechanismBasis := do
  let .object members := value | none
  let .string kind ← Fields.field? members "kind" | none
  match kind with
  | "in-situ" => do
    let fields ← Fields.object? ["kind", "warrant"] value
    return .inSitu (← ref? fields "warrant")
  | "reworked" => do
    let fields ← Fields.object? ["kind", "warrant", "lead_years"] value
    return .reworked (← ref? fields "warrant") (← Fields.field? fields "lead_years" >>= nullableBand?)
  | "mixed" => do
    let fields ← Fields.object? ["kind", "warrant", "components"] value
    return .mixed (← ref? fields "warrant") (← Fields.field? fields "components" >>= Fields.array? component?)
  | _ => none

def decodeMechanism (value : Value) : Option MechanismRecord := do
  let fields ← Fields.object? ["format", "scope", "control", "specimen", "location", "issued_at", "age_basis", "mechanism"] value
  Fields.literal? "geolean-dated-control-mechanism/1" (← Fields.field? fields "format")
  Fields.literal? "calendar-year-BP1950" (← Fields.field? fields "age_basis")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← Fields.field? fields "control" >>= name?,
    ← ref? fields "specimen", ← ref? fields "location", ← Fields.field? fields "issued_at" >>= time?,
    ← Fields.field? fields "mechanism" >>= mechanism?⟩

structure CheckedMechanism (scope : StudyScope) (control : Control) (adoptedAt : ℕ)
    (original : Document) (evidence : List Document) (limits : Limits) where
  decoded : Decoded decodeMechanism original limits
  exact_original : original.Binds control.mechanism
  exact_role : decoded.val.scope = scope ∧ decoded.val.control = control.name ∧
    decoded.val.specimen = control.specimen ∧ decoded.val.location = control.location
  prospective : decoded.val.issuedAt ≤ adoptedAt
  valid : decoded.val.basis.Valid
  exact_evidence : originalsBind evidence decoded.val.basis.sources = true

inductive MechanismFailure
  | originalMismatch
  | mechanismRejected
  | roleMismatch
  | lateMechanism
  | physicalBoundsRejected
  | evidenceMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : MechanismFailure) :
    Except MechanismFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def checkMechanism (scope : StudyScope) (control : Control) (adoptedAt : ℕ)
    (original : Document) (evidence : List Document) (limits : Limits) :
    Except MechanismFailure (CheckedMechanism scope control adoptedAt original evidence limits) := do
  let bound ← require (original.Binds control.mechanism) .originalMismatch
  let mechanism ← (match exact : Fields.decodeBytes decodeMechanism original.contents limits with
    | none => .error .mechanismRejected
    | some found => .ok ⟨found, exact⟩ : Except MechanismFailure (Decoded decodeMechanism original limits))
  let role ← require (mechanism.val.scope = scope ∧ mechanism.val.control = control.name ∧
    mechanism.val.specimen = control.specimen ∧ mechanism.val.location = control.location) .roleMismatch
  let time ← require (mechanism.val.issuedAt ≤ adoptedAt) .lateMechanism
  let valid ← require mechanism.val.basis.Valid .physicalBoundsRejected
  let origins ← require (originalsBind evidence mechanism.val.basis.sources = true) .evidenceMismatch
  return ⟨mechanism, bound.down, role.down, time.down, valid.down, origins.down⟩

theorem CheckedMechanism.original_components {scope control adoptedAt original evidence limits}
    (checked : CheckedMechanism scope control adoptedAt original evidence limits) :
    List.Forall₂ Document.Binds evidence checked.decoded.val.basis.sources :=
  originalsBind_pairwise checked.exact_evidence

#print axioms CheckedMechanism.original_components

end GeoLean.Validation.DatedControls
