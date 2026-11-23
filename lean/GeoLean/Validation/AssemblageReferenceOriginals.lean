import GeoLean.Validation.AssemblageReferenceStreams

/-! Reopen the complete reference acquisition closure, including trial
genealogy originals and the original upstream sources for every role. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General (SourceIndex)
open SharedBiasOriginals (Document)
open RegisteredAllowanceOriginals (originalsBind originalsBind_pairwise groupsDisjoint groupsDisjoint_sound)

structure ReferenceStreamOriginals where
  stream : Document
  upstream : List Document

structure ReferenceOriginals where
  reference : ReferenceStreamOriginals
  taphonomy : ReferenceStreamOriginals
  classification : ReferenceStreamOriginals
  genealogies : List Document

def ReferenceStreamOriginals.sources (originals : ReferenceStreamOriginals) : List SourceIndex :=
  originals.stream.measured :: originals.upstream.map Document.measured

def ReferenceOriginals.sources (originals : ReferenceOriginals) : List SourceIndex :=
  originals.reference.sources ++ originals.taphonomy.sources ++ originals.classification.sources ++
    originals.genealogies.map Document.measured

def originalDigests (originals : List Document) : List String :=
  originals.map (fun item => item.measured.digest)

structure CheckedDigestRoster (originals : List Document) (digests : List String) : Type where
  exact_digests : originalDigests originals = digests
  exact_sizes : originalsBind originals (originals.map Document.measured) = true

theorem CheckedDigestRoster.bound {originals digests} (roster : CheckedDigestRoster originals digests) :
    List.Forall₂ Document.Binds originals (originals.map Document.measured) :=
  originalsBind_pairwise roster.exact_sizes

private def checkDigestRoster (originals : List Document) (digests : List String) :
    Option (CheckedDigestRoster originals digests) :=
  if exact : originalDigests originals = digests then
    if sizes : originalsBind originals (originals.map Document.measured) = true then some ⟨exact, sizes⟩
    else none
  else none

inductive ReferenceOriginalsFailure
  | stream (stage : ReferenceStage) (failure : ReferenceStreamFailure)
  | upstream (stage : ReferenceStage)
  | genealogy
  | repeatedAcquisition
  | repeatedSource
  | exposedSource
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : ReferenceOriginalsFailure) :
    Except ReferenceOriginalsFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def requireRoster (originals : List Document) (digests : List String) (failure : ReferenceOriginalsFailure) :
    Except ReferenceOriginalsFailure (CheckedDigestRoster originals digests) :=
  match checkDigestRoster originals digests with
  | none => .error failure
  | some roster => .ok roster

structure CheckedReferenceOriginals {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    (registration : CheckedReferenceRegistration ancestry) (sources : ReferenceOriginals) where
  reference : CheckedReferenceStream registration .reference sources.reference.stream.measured sources.reference.stream
  taphonomy : CheckedReferenceStream registration .taphonomy sources.taphonomy.stream.measured sources.taphonomy.stream
  classification : CheckedReferenceStream registration .classification sources.classification.stream.measured
    sources.classification.stream
  reference_upstream : CheckedDigestRoster sources.reference.upstream reference.decoded.val.upstream
  taphonomy_upstream : CheckedDigestRoster sources.taphonomy.upstream taphonomy.decoded.val.upstream
  classification_upstream : CheckedDigestRoster sources.classification.upstream classification.decoded.val.upstream
  genealogies : CheckedDigestRoster sources.genealogies (registration.plan.val.trials.map ReferenceTrial.genealogy)
  distinct_acquisitions :
    [reference.decoded.val.acquisition, taphonomy.decoded.val.acquisition, classification.decoded.val.acquisition].Nodup
  distinct_sources : (sources.sources.map SourceIndex.digest).Nodup
  separated : groupsDisjoint sources.sources (referenceExcludedSources ancestry) = true

def checkReferenceOriginals {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    (registration : CheckedReferenceRegistration ancestry) (sources : ReferenceOriginals) :
    Except ReferenceOriginalsFailure (CheckedReferenceOriginals registration sources) := do
  let reference ← (checkReferenceStream registration .reference sources.reference.stream.measured
    sources.reference.stream).mapError (.stream .reference)
  let taphonomy ← (checkReferenceStream registration .taphonomy sources.taphonomy.stream.measured
    sources.taphonomy.stream).mapError (.stream .taphonomy)
  let classification ← (checkReferenceStream registration .classification sources.classification.stream.measured
    sources.classification.stream).mapError (.stream .classification)
  let referenceUp ← requireRoster sources.reference.upstream reference.decoded.val.upstream (.upstream .reference)
  let taphonomyUp ← requireRoster sources.taphonomy.upstream taphonomy.decoded.val.upstream (.upstream .taphonomy)
  let classificationUp ← requireRoster sources.classification.upstream classification.decoded.val.upstream
    (.upstream .classification)
  let genealogies ← requireRoster sources.genealogies (registration.plan.val.trials.map ReferenceTrial.genealogy) .genealogy
  let acquisitions ← require
    [reference.decoded.val.acquisition, taphonomy.decoded.val.acquisition, classification.decoded.val.acquisition].Nodup
    .repeatedAcquisition
  let distinct ← require (sources.sources.map SourceIndex.digest).Nodup .repeatedSource
  let separated ← require (groupsDisjoint sources.sources (referenceExcludedSources ancestry) = true) .exposedSource
  return ⟨reference, taphonomy, classification, referenceUp, taphonomyUp, classificationUp, genealogies,
    acquisitions.down, distinct.down, separated.down⟩

theorem CheckedReferenceOriginals.source_separation {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {sources}
    (checked : CheckedReferenceOriginals registration sources) :
    List.Disjoint (sources.sources.map SourceIndex.digest) ((referenceExcludedSources ancestry).map SourceIndex.digest) :=
  groupsDisjoint_sound checked.separated

#print axioms CheckedDigestRoster.bound
#print axioms CheckedReferenceOriginals.source_separation

end GeoLean.Validation.AssemblageObservation
