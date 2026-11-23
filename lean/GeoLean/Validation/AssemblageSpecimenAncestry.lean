import GeoLean.Validation.AssemblageObservationLineage

/-! Bind the selected specimen-ancestry warrant to the exact registered
acquisitions. Its authenticated root identities support a holdout check
across specimen, crop-parent and site roles. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General (SourceIndex)
open GeoLean.General.AssemblageLikelihoodSource (identifier?)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)
open RegisteredAllowanceOriginals (groupsDisjoint groupsDisjoint_sound)

structure SpecimenAncestry where
  acquisition : SourceIndex
  genealogy : SourceIndex
  sample : String
  family : String
  specimen : SourceIndex
  imageParent : Option SourceIndex
  site : SourceIndex

def SpecimenAncestry.roots (entry : SpecimenAncestry) : List SourceIndex :=
  [entry.specimen, entry.site] ++ entry.imageParent.toList

def SpecimenAncestry.Matches {assayPin assay limits} (entry : SpecimenAncestry)
    (row : CheckedLineageRow assayPin assay limits) : Prop :=
  entry.acquisition = row.originals.acquisition.measured ∧ entry.genealogy = row.originals.genealogy.measured ∧
    entry.sample = row.record.sample ∧ entry.family = row.record.family

instance {assayPin assay limits} (entry : SpecimenAncestry) (row : CheckedLineageRow assayPin assay limits) :
    Decidable (entry.Matches row) := by
  unfold SpecimenAncestry.Matches
  infer_instance

private def optionalRoot? : Value → Option (Option SourceIndex)
  | .null => some none
  | value => (decodeSourceReference value).map some

def decodeSpecimenAncestry (value : Value) : Option SpecimenAncestry := do
  let fields ← Fields.object? ["acquisition", "genealogy", "sample", "family", "specimen", "image_parent", "site"] value
  return ⟨← ref? fields "acquisition", ← ref? fields "genealogy",
    ← Fields.field? fields "sample" >>= identifier?, ← Fields.field? fields "family" >>= identifier?,
    ← ref? fields "specimen", ← Fields.field? fields "image_parent" >>= optionalRoot?, ← ref? fields "site"⟩

structure SpecimenAncestryWarrant where
  register : SourceIndex
  entries : List SpecimenAncestry
  exposed : List SourceIndex

def decodeAncestryWarrant (value : Value) : Option SpecimenAncestryWarrant := do
  let fields ← Fields.object? ["format", "register", "entries", "exposed_roots"] value
  Fields.literal? "geolean-assemblage-specimen-ancestry/1" (← Fields.field? fields "format")
  return ⟨← ref? fields "register", ← Fields.field? fields "entries" >>= Fields.array? decodeSpecimenAncestry,
    ← Fields.field? fields "exposed_roots" >>= Fields.array? decodeSourceReference⟩

inductive AncestryFailure
  | originalMismatch
  | warrantRejected
  | registerMismatch
  | rosterMismatch
  | lineageMismatch (sample : String)
  | sharedRoot
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : AncestryFailure) :
    Except AncestryFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def checkAncestryRoster {assayPin assay limits} :
    (entries : List SpecimenAncestry) → (rows : List (CheckedLineageRow assayPin assay limits)) →
      Except AncestryFailure (PLift (List.Forall₂ SpecimenAncestry.Matches entries rows))
  | [], [] => .ok ⟨.nil⟩
  | entry :: entries, row :: rows => do
    let exact ← require (entry.Matches row) (.lineageMismatch row.record.sample)
    let tail ← checkAncestryRoster entries rows
    return ⟨.cons exact.down tail.down⟩
  | _, _ => .error .rosterMismatch

def ancestryRoots {assayPin assay limits} (role : Bool) (entries : List SpecimenAncestry)
    (rows : List (CheckedLineageRow assayPin assay limits)) : List SourceIndex :=
  ((entries.zip rows).filter (fun pair => pair.2.withheld == role)).flatMap (fun pair => pair.1.roots)

/-- The selected warrant is an authenticated host input. The checker
binds its asserted ancestry to the measured original scope. -/
structure CheckedSpecimenAncestry {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    (lineage : CheckedObservationLineage register registered originals exposure)
    (selected : SourceIndex) (original : Document) where
  exact_original : original.Binds selected
  decoded : Decoded decodeAncestryWarrant original limits
  exact_register : decoded.val.register = registerSelection.register
  exact_roster : List.Forall₂ SpecimenAncestry.Matches decoded.val.entries lineage.checked.rows
  separated : groupsDisjoint (ancestryRoots true decoded.val.entries lineage.checked.rows)
    (ancestryRoots false decoded.val.entries lineage.checked.rows ++ decoded.val.exposed ++ exposure.sources) = true

def checkSpecimenAncestry {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    (lineage : CheckedObservationLineage register registered originals exposure)
    (selected : SourceIndex) (original : Document) :
    Except AncestryFailure (CheckedSpecimenAncestry lineage selected original) := do
  let bound ← require (original.Binds selected) .originalMismatch
  match parsed : Fields.decodeBytes decodeAncestryWarrant original.contents limits with
  | none => .error .warrantRejected
  | some warrant =>
    let scope ← require (warrant.register = registerSelection.register) .registerMismatch
    let roster ← checkAncestryRoster warrant.entries lineage.checked.rows
    let distinct ← require (groupsDisjoint (ancestryRoots true warrant.entries lineage.checked.rows)
      (ancestryRoots false warrant.entries lineage.checked.rows ++ warrant.exposed ++ exposure.sources) = true)
      .sharedRoot
    return ⟨bound.down, ⟨warrant, parsed⟩, scope.down, roster.down, distinct.down⟩

theorem CheckedSpecimenAncestry.withheld_roots_disjoint {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {selected original}
    (checked : CheckedSpecimenAncestry lineage selected original) :
    List.Disjoint ((ancestryRoots true checked.decoded.val.entries lineage.checked.rows).map SourceIndex.digest)
      ((ancestryRoots false checked.decoded.val.entries lineage.checked.rows ++ checked.decoded.val.exposed ++
        exposure.sources).map SourceIndex.digest) :=
  groupsDisjoint_sound checked.separated

theorem CheckedSpecimenAncestry.original_roster {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {selected original}
    (checked : CheckedSpecimenAncestry lineage selected original) :
    checked.decoded.val.entries.length = register.decoded.val.observations.length := by
  calc
    _ = lineage.checked.rows.length := checked.exact_roster.length_eq
    _ = _ := by simpa only [List.length_map] using congrArg List.length lineage.checked.exact_records

#print axioms CheckedSpecimenAncestry.withheld_roots_disjoint
#print axioms CheckedSpecimenAncestry.original_roster

end GeoLean.Validation.AssemblageObservation
