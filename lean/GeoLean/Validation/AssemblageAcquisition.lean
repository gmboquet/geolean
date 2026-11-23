import GeoLean.Validation.AssemblageObservationOriginals
import GeoLean.Wire.CanonicalRuntime

/-! Reopen the measured acquisition underlying the joint fossil
observation. Check its exact registered assay, opportunity, classifier
and sampling support before accepting its terminal calls. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General (SourceIndex)
open GeoLean.General.AssemblageLikelihoodSource
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded)

structure Acquisition where
  assay : String
  method : String
  opportunity : String
  association : String
  sample : String
  family : String
  event : String
  effort : ℕ
  calls : List Call
  genealogy : String

def decodeAcquisition (taxa : List String) (value : Value) : Option Acquisition := do
  let fields ← Fields.object? ["format", "assay", "method", "opportunity", "association", "sample", "family",
    "event", "effort", "calls", "genealogy"] value
  Fields.literal? "scicert-historical-fossil-assemblage-acquisition/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "assay" >>= digest?, ← Fields.field? fields "method" >>= digest?,
    ← Fields.field? fields "opportunity" >>= digest?, ← Fields.field? fields "association" >>= identifier?,
    ← Fields.field? fields "sample" >>= identifier?, ← Fields.field? fields "family" >>= identifier?,
    ← Fields.field? fields "event" >>= identifier?, ← Fields.field? fields "effort" >>= Fields.natural? (2 ^ 63 - 1),
    ← Fields.field? fields "calls" >>= decodeCalls taxa true, ← Fields.field? fields "genealogy" >>= digest?⟩

def Acquisition.AtAssay (reading : Acquisition) (response : Assay) (assay : SourceIndex) : Prop :=
  reading.assay = assay.digest ∧
    response.sources[0]? = some reading.opportunity ∧ response.sources[3]? = some reading.method ∧
    reading.association = "in-situ-at-deposition" ∧ reading.effort = 1

instance (reading : Acquisition) (response : Assay) (assay : SourceIndex) :
    Decidable (reading.AtAssay response assay) := by
  unfold Acquisition.AtAssay
  infer_instance

def Acquisition.Supports (reading : Acquisition) (packet : Packet) (assay : SourceIndex) : Prop :=
  reading.AtAssay packet.assay assay ∧
    reading.sample = packet.observation.sample ∧ reading.family = packet.observation.family ∧
    reading.event = packet.observation.event ∧ reading.calls = packet.observation.calls ∧
    reading.genealogy = packet.observation.genealogy

instance (reading : Acquisition) (packet : Packet) (assay : SourceIndex) :
    Decidable (reading.Supports packet assay) := by
  unfold Acquisition.Supports
  infer_instance

def inlineAssay? : Value → Option Value
  | .object fields => Fields.field? fields "assay"
  | _ => none

structure CheckedAcquisition {selection packetOriginal evidence limits}
    (replay : CheckedOriginalReplay selection packetOriginal evidence limits)
    (assayPin : SourceIndex) (assayOriginal : Document) where
  exact_assay : assayOriginal.Binds assayPin
  separate_assay : assayPin.digest ∉ selection.packet.digest :: selection.evidence.map SourceIndex.digest
  assay : Decoded some assayOriginal limits
  inline_assay : Decoded inlineAssay? packetOriginal limits
  same_assay : Canonical.normalize assay.val = Canonical.normalize inline_assay.val
  original : Document
  role_member : original ∈ evidence
  exact_source : original.measured.digest = replay.decoded.val.observation.source
  reading : Decoded (decodeAcquisition replay.decoded.val.assay.taxa) original limits
  supports : reading.val.Supports replay.decoded.val assayPin

inductive AcquisitionFailure
  | assayMismatch
  | assayAlias
  | assayRejected
  | embeddedAssayMissing
  | embeddedAssayMismatch
  | acquisitionMissing
  | acquisitionRejected
  | supportMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : AcquisitionFailure) :
    Except AcquisitionFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def decodeOriginal {α : Type} (decode : Value → Option α) (original : Document) (limits : Limits)
    (failure : AcquisitionFailure) : Except AcquisitionFailure (Decoded decode original limits) :=
  match exact : Fields.decodeBytes decode original.contents limits with
  | none => .error failure
  | some found => .ok ⟨found, exact⟩

def checkAcquisition {selection packetOriginal evidence limits}
    (replay : CheckedOriginalReplay selection packetOriginal evidence limits)
    (assayPin : SourceIndex) (assayOriginal : Document) :
    Except AcquisitionFailure (CheckedAcquisition replay assayPin assayOriginal) := do
  let bound ← require (assayOriginal.Binds assayPin) .assayMismatch
  let distinct ← require (assayPin.digest ∉ selection.packet.digest :: selection.evidence.map SourceIndex.digest)
    .assayAlias
  let response ← decodeOriginal some assayOriginal limits .assayRejected
  let embedded ← decodeOriginal inlineAssay? packetOriginal limits .embeddedAssayMissing
  let same ← require (Canonical.valueEq (Canonical.normalizeFast response.val)
    (Canonical.normalizeFast embedded.val) = true) .embeddedAssayMismatch
  have normalized : Canonical.normalize response.val = Canonical.normalize embedded.val := by
    simpa only [Canonical.normalizeFast_eq] using (Canonical.valueEq_iff _ _).mp same.down
  match found : evidence.find? (fun input => input.measured.digest == replay.decoded.val.observation.source) with
  | none => .error .acquisitionMissing
  | some original =>
    let reading ← decodeOriginal (decodeAcquisition replay.decoded.val.assay.taxa) original limits .acquisitionRejected
    let supported ← require (reading.val.Supports replay.decoded.val assayPin) .supportMismatch
    have exactSource : original.measured.digest = replay.decoded.val.observation.source :=
      beq_iff_eq.mp (List.find?_some (p := fun (input : Document) =>
        input.measured.digest == replay.decoded.val.observation.source) found)
    return ⟨bound.down, distinct.down, response, embedded, normalized, original,
      List.mem_of_find?_eq_some found, exactSource, reading, supported.down⟩

theorem CheckedAcquisition.original_support {selection packetOriginal evidence limits}
    {replay : CheckedOriginalReplay selection packetOriginal evidence limits} {assayPin assayOriginal}
    (checked : CheckedAcquisition replay assayPin assayOriginal) :
    checked.reading.val.association = "in-situ-at-deposition" ∧ checked.reading.val.effort = 1 ∧
      checked.reading.val.calls = replay.decoded.val.observation.calls ∧
      checked.reading.val.genealogy = replay.decoded.val.observation.genealogy :=
  ⟨checked.supports.1.2.2.2.1, checked.supports.1.2.2.2.2, checked.supports.2.2.2.2⟩

theorem CheckedAcquisition.original_assay {selection packetOriginal evidence limits}
    {replay : CheckedOriginalReplay selection packetOriginal evidence limits} {assayPin assayOriginal}
    (checked : CheckedAcquisition replay assayPin assayOriginal) :
    assayOriginal.Binds assayPin ∧ checked.reading.val.assay = assayPin.digest ∧
      Canonical.normalize checked.assay.val = Canonical.normalize checked.inline_assay.val :=
  ⟨checked.exact_assay, checked.supports.1.1, checked.same_assay⟩

#print axioms CheckedAcquisition.original_support
#print axioms CheckedAcquisition.original_assay

end GeoLean.Validation.AssemblageObservation
