import GeoLean.Validation.RegisteredAllowanceReplay

/-! Verify the custodian's original acquisition-family inventory before
admitting a released scalar evaluation under the frozen allowance criterion. -/
namespace GeoLean.Validation.RegisteredAllowanceOriginals

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)

structure AcquisitionFamily where
  group : SourceIndex
  observation : SourceIndex
  siblings : List SourceIndex

structure AcquisitionInventory where
  adoption : SourceIndex
  evaluation : SourceIndex
  release : SourceIndex
  families : List AcquisitionFamily

private def acquisitionFamily? (value : Value) : Option AcquisitionFamily := do
  let fields ← Fields.object? ["group", "observation", "siblings"] value
  let group ← ref? fields "group"
  let observation ← ref? fields "observation"
  let siblings ← Fields.field? fields "siblings" >>= Fields.array? decodeSourceReference
  guard (((observation :: siblings).map SourceIndex.digest).Nodup)
  return ⟨group, observation, siblings⟩

def decodeAcquisitionInventory (value : Value) : Option AcquisitionInventory := do
  let fields ← Fields.object? ["format", "adoption", "evaluation", "release", "families"] value
  Fields.literal? "geolean-registered-validation-acquisition-families/1" (← Fields.field? fields "format")
  return ⟨← ref? fields "adoption", ← ref? fields "evaluation", ← ref? fields "release",
    ← Fields.field? fields "families" >>= Fields.array? acquisitionFamily?⟩

def AcquisitionInventory.protectedSources (inventory : AcquisitionInventory) : List SourceIndex :=
  inventory.release :: inventory.families.flatMap (fun family => family.group :: family.observation :: family.siblings)

def Prepared.criterionSources (attempt : Prepared) : List SourceIndex :=
  attempt.adoption.decoded.val.basis :: attempt.supported.decoded.val.sources

structure FamilyPermit (attempt : Prepared) (past : List Prepared) (selected : Selection)
    (inventoryPin : SourceIndex) (inventory : Document) where
  outcome : Permit attempt past selected
  exactInventory : inventory.Binds inventoryPin
  decoded : Decoded decodeAcquisitionInventory inventory attempt.limits
  exactSelection : decoded.val.adoption = selected.adoption ∧
    decoded.val.evaluation = selected.evaluation ∧ decoded.val.release = selected.release.original
  exactGroups : decoded.val.families.map AcquisitionFamily.group = attempt.planned.decoded.val.heldOutGroups
  separateWarrants : groupsDisjoint attempt.criterionSources decoded.val.protectedSources = true

inductive FamilyFailure
  | outcome (reason : OutcomeFailure)
  | inventoryMismatch
  | inventoryRejected
  | selectionMismatch
  | groupMismatch
  | retainedWarrant
  deriving DecidableEq, Repr

private def requireFamily (condition : Prop) [Decidable condition] (failure : FamilyFailure) :
    Except FamilyFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

/-- The host authenticates and measures the custodial inventory and attests
    its family membership. Admission uses its metadata before reading either
    the forecast or the held-out observation body. -/
def admitFamilyOutcome {attempt past} (lineage : Lineage attempt past) (selected : Selection)
    (inventoryPin : SourceIndex) (inventory : Document) :
    Except FamilyFailure (FamilyPermit attempt past selected inventoryPin inventory) := do
  let outcome ← (admitOutcome lineage selected).mapError .outcome
  let exactInventory ← requireFamily (inventory.Binds inventoryPin) .inventoryMismatch
  let decoded ← (match exact : Fields.decodeBytes decodeAcquisitionInventory inventory.contents attempt.limits with
    | none => .error .inventoryRejected
    | some value => .ok ⟨value, exact⟩ : Except FamilyFailure (Decoded decodeAcquisitionInventory inventory attempt.limits))
  let selection ← requireFamily (decoded.val.adoption = selected.adoption ∧
    decoded.val.evaluation = selected.evaluation ∧ decoded.val.release = selected.release.original) .selectionMismatch
  let groups ← requireFamily
    (decoded.val.families.map AcquisitionFamily.group = attempt.planned.decoded.val.heldOutGroups) .groupMismatch
  let disjoint ← requireFamily
    (groupsDisjoint attempt.criterionSources decoded.val.protectedSources = true) .retainedWarrant
  return ⟨outcome, exactInventory.down, decoded, selection.down, groups.down, disjoint.down⟩

def scoreFamilyOutcome {attempt past selected inventoryPin inventory}
    (permit : FamilyPermit attempt past selected inventoryPin inventory) (forecast release : Document) :
    Except OutcomeFailure (Scored permit.outcome forecast release) :=
  score permit.outcome forecast release

theorem FamilyPermit.original_warrants_separate {attempt past selected inventoryPin inventory}
    (checked : FamilyPermit attempt past selected inventoryPin inventory) :
    inventory.Binds inventoryPin ∧
    (∃ value, Grammar.ByteDocument inventory.contents value ∧ Grammar.Admissible attempt.limits inventory.contents value ∧
       decodeAcquisitionInventory value = some checked.decoded.val) ∧
    List.Disjoint (attempt.criterionSources.map SourceIndex.digest)
      (checked.decoded.val.protectedSources.map SourceIndex.digest) :=
  ⟨checked.exactInventory, Fields.decodeBytes_sound checked.decoded.property,
    groupsDisjoint_sound checked.separateWarrants⟩

#print axioms FamilyPermit.original_warrants_separate

end GeoLean.Validation.RegisteredAllowanceOriginals
