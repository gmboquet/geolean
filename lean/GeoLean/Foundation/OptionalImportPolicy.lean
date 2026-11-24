import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Check the host-selected identity and review of a narrow optional import.
The host measures the actual closure and authenticates both review originals
before offering them here. This policy does not load modules. -/
namespace GeoLean.Foundation.OptionalImportPolicy

open GeoLean.Wire
open GeoLean.Wire.Graph (Attachment digestSyntax lowerHex)

inductive Library
  | physlib
  | sciLean
  deriving DecidableEq, Repr

private def Library.matches (library : Library) (root : String) : Bool :=
  let normalized := String.mk (root.toList.map Char.toLower)
  match library with
  | .physlib => normalized == "physlib" || normalized == "physlean"
  | .sciLean => normalized == "scilean"

def Library.containsModule (library : Library) (name : String) : Bool :=
  library.matches (String.mk (name.toList.takeWhile (· != '.')))

structure Environment where
  compiler : Attachment
  importInventory : Attachment
  mandatoryPackages : List String
  loadedModules : List String

def Environment.optionalModules (environment : Environment) (library : Library) : List String :=
  environment.loadedModules.filter library.containsModule

def Environment.unlocked (environment : Environment) (library : Library) : Prop :=
  environment.mandatoryPackages.any library.matches = false

instance (environment : Environment) (library : Library) : Decidable (environment.unlocked library) := by
  unfold Environment.unlocked
  infer_instance

structure ModuleIdentity where
  name : String
  revision : String
  source : Attachment
  object : Attachment
  license : Attachment
  axiomAudit : Attachment
  compiler : Attachment
  importInventory : Attachment
  axioms : List String
  deriving DecidableEq, Repr

structure ApprovedReview where
  identity : ModuleIdentity
  licenseReview : Attachment
  axiomReview : Attachment

private def populatedPin (attachment : Attachment) : Bool :=
  digestSyntax attachment.digest && decide (0 < attachment.bytes)

def ReviewedReuse (environment : Environment) (library : Library)
    (observed : ModuleIdentity) (review : ApprovedReview) : Prop :=
  environment.unlocked library ∧
  environment.optionalModules library = [observed.name] ∧
  observed.compiler = environment.compiler ∧ observed.importInventory = environment.importInventory ∧
  review.identity = observed ∧
  observed.revision.toList.length = 40 ∧ observed.revision.toList.all lowerHex = true ∧
  [observed.source, observed.object, observed.license, observed.axiomAudit, observed.compiler,
    observed.importInventory, review.licenseReview, review.axiomReview].all populatedPin = true ∧
  observed.axioms.all (fun axiomName => ["Classical.choice", "Quot.sound", "propext"].contains axiomName) = true

instance (environment : Environment) (library : Library) (observed : ModuleIdentity)
    (review : ApprovedReview) : Decidable (ReviewedReuse environment library observed review) := by
  unfold ReviewedReuse
  infer_instance

def checkReuse (environment : Environment) (library : Library) (observed : ModuleIdentity) :
    Option ApprovedReview → Bool
  | none => false
  | some review => decide (ReviewedReuse environment library observed review)

/-- A successful reuse decision preserves the exact named module, its
whole measured identity and its separately approved license and axiom review. -/
theorem review_accepts_exact_module {environment library observed selected} :
    checkReuse environment library observed (some selected) = true ↔
      ReviewedReuse environment library observed selected := by
  simp [checkReuse]

def decodeOmission (value : Value) : Option Library := do
  let keys ← Fields.object? ["format", "library", "disposition", "reason"] value
  Fields.literal? "geolean-optional-import-omission/1" (← Fields.field? keys "format")
  Fields.literal? "omitted" (← Fields.field? keys "disposition")
  Fields.literal? "no-qualified-module-selected" (← Fields.field? keys "reason")
  match ← Fields.field? keys "library" with
  | .string "Physlib" => some .physlib
  | .string "SciLean" => some .sciLean
  | _ => none

def Absent (environment : Environment) (library : Library) : Prop :=
  environment.unlocked library ∧ environment.optionalModules library = []

instance (environment : Environment) (library : Library) : Decidable (Absent environment library) := by
  unfold Absent
  infer_instance

structure CheckedOmission (environment : Environment) (original : List UInt8) (limits : Limits) where
  library : Library
  read : Fields.decodeBytes decodeOmission original limits = some library
  absent : Absent environment library

def checkOmission (environment : Environment) (original : List UInt8) (limits : Limits) :
    Option (CheckedOmission environment original limits) := do
  let ⟨library, decoded⟩ ← (Fields.decodeBytes decodeOmission original limits).attach
  let .isTrue absent := inferInstanceAs (Decidable (Absent environment library)) | none
  return ⟨library, decoded, absent⟩

theorem CheckedOmission.original_and_absent {environment original limits}
    (checked : CheckedOmission environment original limits) :
    (∃ value, Grammar.ByteDocument original value ∧ Grammar.Admissible limits original value ∧
      decodeOmission value = some checked.library) ∧
    environment.unlocked checked.library ∧ environment.optionalModules checked.library = [] :=
  ⟨Fields.decodeBytes_sound checked.read, checked.absent⟩

#print axioms review_accepts_exact_module
#print axioms CheckedOmission.original_and_absent

end GeoLean.Foundation.OptionalImportPolicy
