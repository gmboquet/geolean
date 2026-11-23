import GeoLean.Validation.AssemblageOriginalStudyReplay

/-! Bind one separately selected original manifest to all measurement
roles of the owned study. Digest measurement and approval are host
premises. The ordered decoded roster must agree in full. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General (SourceIndex)
open GeoLean.General.AssemblageLikelihoodSource (identifier?)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)

structure StudyAcquisitionPins where
  acquisition : SourceIndex
  genealogy : SourceIndex
  deriving DecidableEq

structure StudyReferenceStreamPins where
  stream : SourceIndex
  upstream : List SourceIndex
  deriving DecidableEq

structure OriginalStudySelection where
  packet : SourceIndex
  evidence : List SourceIndex
  register : SourceIndex
  chronology : SourceIndex
  assay : SourceIndex
  acquisitions : List StudyAcquisitionPins
  ancestry : SourceIndex
  exposedSources : List SourceIndex
  exposedFamilies : List String
  reference : StudyReferenceStreamPins
  taphonomy : StudyReferenceStreamPins
  classification : StudyReferenceStreamPins
  referenceGenealogies : List SourceIndex
  deriving DecidableEq

private def decodeAcquisitionPins (value : Value) : Option StudyAcquisitionPins := do
  let fields ← Fields.object? ["acquisition", "genealogy"] value
  return ⟨← ref? fields "acquisition", ← ref? fields "genealogy"⟩

private def decodeReferenceStreamPins (value : Value) : Option StudyReferenceStreamPins := do
  let fields ← Fields.object? ["stream", "upstream"] value
  return ⟨← ref? fields "stream", ← Fields.field? fields "upstream" >>= Fields.array? decodeSourceReference⟩

def decodeOriginalStudySelection (value : Value) : Option OriginalStudySelection := do
  let fields ← Fields.object? ["format", "packet", "evidence", "observation_register", "chronology", "assay",
    "acquisitions", "ancestry", "exposure", "references"] value
  Fields.literal? "geolean-original-assemblage-study/1" (← Fields.field? fields "format")
  let exposure ← Fields.field? fields "exposure" >>= Fields.object? ["sources", "families"]
  let references ← Fields.field? fields "references" >>=
    Fields.object? ["reference", "taphonomy", "classification", "genealogies"]
  return {
    packet := ← ref? fields "packet"
    evidence := ← Fields.field? fields "evidence" >>= Fields.array? decodeSourceReference
    register := ← ref? fields "observation_register"
    chronology := ← ref? fields "chronology"
    assay := ← ref? fields "assay"
    acquisitions := ← Fields.field? fields "acquisitions" >>= Fields.array? decodeAcquisitionPins
    ancestry := ← ref? fields "ancestry"
    exposedSources := ← Fields.field? exposure "sources" >>= Fields.array? decodeSourceReference
    exposedFamilies := ← Fields.field? exposure "families" >>= Fields.array? identifier?
    reference := ← Fields.field? references "reference" >>= decodeReferenceStreamPins
    taphonomy := ← Fields.field? references "taphonomy" >>= decodeReferenceStreamPins
    classification := ← Fields.field? references "classification" >>= decodeReferenceStreamPins
    referenceGenealogies := ← Fields.field? references "genealogies" >>= Fields.array? decodeSourceReference }

private def ReferenceStreamOriginals.selection (originals : ReferenceStreamOriginals) : StudyReferenceStreamPins :=
  ⟨originals.stream.measured, originals.upstream.map Document.measured⟩

def OriginalStudyInputs.sourceSelection (inputs : OriginalStudyInputs) : OriginalStudySelection where
  packet := inputs.selection.packet
  evidence := inputs.selection.evidence
  register := inputs.registerSelection.register
  chronology := inputs.registerSelection.chronology
  assay := inputs.registerSelection.assay
  acquisitions := inputs.acquisitions.map fun row => ⟨row.acquisition.measured, row.genealogy.measured⟩
  ancestry := inputs.ancestryPin
  exposedSources := inputs.exposure.sources
  exposedFamilies := inputs.exposure.families
  reference := inputs.references.reference.selection
  taphonomy := inputs.references.taphonomy.selection
  classification := inputs.references.classification.selection
  referenceGenealogies := inputs.references.genealogies.map Document.measured

inductive OriginalStudySelectionFailure
  | originalMismatch
  | manifestRejected
  | selectionMismatch
  deriving DecidableEq

structure CheckedOriginalStudySelection (inputs : OriginalStudyInputs) (pin : SourceIndex)
    (manifest : Document) (limits : Limits) where
  exact_original : manifest.Binds pin
  decoded : Decoded decodeOriginalStudySelection manifest limits
  exact_selection : decoded.val = inputs.sourceSelection

def checkOriginalStudySelection (inputs : OriginalStudyInputs) (pin : SourceIndex)
    (manifest : Document) (limits : Limits) :
    Except OriginalStudySelectionFailure (CheckedOriginalStudySelection inputs pin manifest limits) :=
  if bound : manifest.Binds pin then
    match read : Fields.decodeBytes decodeOriginalStudySelection manifest.contents limits with
    | none => .error .manifestRejected
    | some selected =>
      if agrees : selected = inputs.sourceSelection then .ok ⟨bound, ⟨selected, read⟩, agrees⟩
      else .error .selectionMismatch
  else .error .originalMismatch

theorem CheckedOriginalStudySelection.decoded_exact {inputs pin manifest limits}
    (checked : CheckedOriginalStudySelection inputs pin manifest limits) :
    manifest.Binds pin ∧ Fields.decodeBytes decodeOriginalStudySelection manifest.contents limits =
      some inputs.sourceSelection :=
  ⟨checked.exact_original, by simpa only [checked.exact_selection] using checked.decoded.property⟩

#print axioms checkOriginalStudySelection
#print axioms CheckedOriginalStudySelection.decoded_exact

end GeoLean.Validation.AssemblageObservation
