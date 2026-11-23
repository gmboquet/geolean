import GeoLean.Validation.AssemblageObservationRegister
import GeoLean.Validation.RegisteredAllowanceEvaluation

/-! Reopen the complete registered observation inventory. Acquisition
and genealogy originals retain their measured digests and registered
roles. Withheld sources and deposit families are checked separately. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General (SourceIndex)
open GeoLean.General.AssemblageLikelihoodSource (Assay Observation)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded)
open RegisteredAllowanceOriginals (groupsDisjoint groupsDisjoint_sound)

structure AcquisitionOriginals where
  acquisition : Document
  genealogy : Document

structure CheckedLineageRow (assayPin : SourceIndex) (assay : Assay) (limits : Limits) where
  record : RegisteredObservation
  originals : AcquisitionOriginals
  acquisition_bound : originals.acquisition.Binds originals.acquisition.measured
  reading : Decoded (decodeAcquisition assay.taxa) originals.acquisition limits
  exact_record : record.Matches originals.acquisition.measured reading.val
  exact_assay : reading.val.AtAssay assay assayPin
  genealogy_bound : originals.genealogy.Binds originals.genealogy.measured
  exact_genealogy : reading.val.genealogy = originals.genealogy.measured.digest

def CheckedLineageRow.sources {assayPin assay limits} (row : CheckedLineageRow assayPin assay limits) :
    List SourceIndex :=
  [row.originals.acquisition.measured, row.originals.genealogy.measured]

def CheckedLineageRow.withheld {assayPin assay limits} (row : CheckedLineageRow assayPin assay limits) : Bool :=
  decide (row.record.role = .withheld)

structure CheckedLineageRoster (assayPin : SourceIndex) (assay : Assay) (limits : Limits)
    (records : List RegisteredObservation) (originals : List AcquisitionOriginals) where
  rows : List (CheckedLineageRow assayPin assay limits)
  exact_records : rows.map CheckedLineageRow.record = records
  exact_originals : rows.map CheckedLineageRow.originals = originals

inductive LineageFailure
  | rosterMismatch
  | acquisitionMismatch (sample : String)
  | acquisitionRejected (sample : String)
  | supportMismatch (sample : String)
  | genealogyMismatch (sample : String)
  | activeAcquisitionMismatch
  | reusedOriginal
  | withheldSourceExposure
  | withheldFamilyExposure
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : LineageFailure) :
    Except LineageFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def checkLineageRow (assayPin : SourceIndex) (assay : Assay) (limits : Limits)
    (record : RegisteredObservation) (originals : AcquisitionOriginals) :
    Except LineageFailure {row : CheckedLineageRow assayPin assay limits //
      row.record = record ∧ row.originals = originals} := do
  let bound ← require (originals.acquisition.Binds originals.acquisition.measured ∧
    record.source = originals.acquisition.measured.digest) (.acquisitionMismatch record.sample)
  match extracted : Fields.decodeBytes (decodeAcquisition assay.taxa) originals.acquisition.contents limits with
  | none => .error (.acquisitionRejected record.sample)
  | some reading =>
    let identity ← require (record.Matches originals.acquisition.measured reading ∧ reading.AtAssay assay assayPin)
      (.supportMismatch record.sample)
    let genealogy ← require (originals.genealogy.Binds originals.genealogy.measured ∧
      reading.genealogy = originals.genealogy.measured.digest) (.genealogyMismatch record.sample)
    return ⟨⟨record, originals, bound.down.1, ⟨reading, extracted⟩, identity.down.1, identity.down.2,
      genealogy.down.1, genealogy.down.2⟩, rfl, rfl⟩

def checkLineageRoster (assayPin : SourceIndex) (assay : Assay) (limits : Limits) :
    (records : List RegisteredObservation) → (originals : List AcquisitionOriginals) →
      Except LineageFailure (CheckedLineageRoster assayPin assay limits records originals)
  | [], [] => .ok ⟨[], rfl, rfl⟩
  | record :: records, original :: originals => do
    let row ← checkLineageRow assayPin assay limits record original
    let rest ← checkLineageRoster assayPin assay limits records originals
    return ⟨row.val :: rest.rows,
      by simp only [List.map_cons, row.property.1, rest.exact_records],
      by simp only [List.map_cons, row.property.2, rest.exact_originals]⟩
  | _, _ => .error .rosterMismatch

structure ObservationExposure where
  sources : List SourceIndex
  families : List String

def familyDisjoint (withheld exposed : List String) : Bool :=
  withheld.all (fun family => !exposed.contains family)

theorem familyDisjoint_sound {withheld exposed} (separated : familyDisjoint withheld exposed = true) :
    List.Disjoint withheld exposed := by
  apply List.disjoint_left.mpr
  intro family reserved known
  have excluded := List.all_eq_true.mp separated family reserved
  simp at excluded
  exact excluded known

def withheldSources {assayPin assay limits} (rows : List (CheckedLineageRow assayPin assay limits)) :
    List SourceIndex :=
  (rows.filter CheckedLineageRow.withheld).flatMap CheckedLineageRow.sources

def priorSources {assayPin assay limits} (rows : List (CheckedLineageRow assayPin assay limits)) :
    List SourceIndex :=
  (rows.filter (fun row => !row.withheld)).flatMap CheckedLineageRow.sources

def withheldFamilies {assayPin assay limits} (rows : List (CheckedLineageRow assayPin assay limits)) : List String :=
  (rows.filter CheckedLineageRow.withheld).map (fun row => row.record.family)

def priorFamilies {assayPin assay limits} (rows : List (CheckedLineageRow assayPin assay limits)) : List String :=
  (rows.filter (fun row => !row.withheld)).map (fun row => row.record.family)

def otherPacketSources (selection : OriginalSelection) (observation : Observation) : List SourceIndex :=
  selection.packet :: selection.evidence.filter (fun pin =>
    decide (pin.digest ≠ observation.source ∧ pin.digest ≠ observation.genealogy))

structure CheckedObservationLineage {registerSelection registerOriginal limits}
    (register : CheckedObservationRegister registerSelection registerOriginal limits)
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    (registered : RegisteredAcquisition register acquisition) (originals : List AcquisitionOriginals)
    (exposure : ObservationExposure) where
  checked : CheckedLineageRoster assayPin replay.decoded.val.assay limits register.decoded.val.observations originals
  active : ∃ row ∈ checked.rows, row.record = registered.record ∧
    row.originals.acquisition.measured = acquisition.original.measured ∧
    row.originals.acquisition.contents = acquisition.original.contents
  distinct : ((checked.rows.flatMap CheckedLineageRow.sources).map SourceIndex.digest).Nodup
  source_split : groupsDisjoint (withheldSources checked.rows)
    (priorSources checked.rows ++ [registerSelection.register, registerSelection.chronology, assayPin] ++
      otherPacketSources selection replay.decoded.val.observation ++ exposure.sources) = true
  family_split : familyDisjoint (withheldFamilies checked.rows)
    (priorFamilies checked.rows ++ replay.decoded.val.calibration.referenceFamilies ++ exposure.families) = true

def checkObservationLineage {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    (registered : RegisteredAcquisition register acquisition) (originals : List AcquisitionOriginals)
    (exposure : ObservationExposure) :
    Except LineageFailure (CheckedObservationLineage register registered originals exposure) := do
  let checked ← checkLineageRoster assayPin replay.decoded.val.assay limits register.decoded.val.observations originals
  let selected ← require (checked.rows.any (fun row => decide (row.record = registered.record ∧
    row.originals.acquisition.measured = acquisition.original.measured ∧
    row.originals.acquisition.contents = acquisition.original.contents)) = true) .activeAcquisitionMismatch
  have active := List.any_eq_true.mp selected.down
  have exactActive : ∃ row ∈ checked.rows, row.record = registered.record ∧
      row.originals.acquisition.measured = acquisition.original.measured ∧
      row.originals.acquisition.contents = acquisition.original.contents := by
    obtain ⟨row, present, exact⟩ := active
    exact ⟨row, present, of_decide_eq_true exact⟩
  let distinct ← require ((checked.rows.flatMap CheckedLineageRow.sources).map SourceIndex.digest).Nodup .reusedOriginal
  let sources ← require
    (groupsDisjoint (withheldSources checked.rows)
      (priorSources checked.rows ++ [registerSelection.register, registerSelection.chronology, assayPin] ++
        otherPacketSources selection replay.decoded.val.observation ++ exposure.sources) = true)
    .withheldSourceExposure
  let families ← require (familyDisjoint (withheldFamilies checked.rows)
    (priorFamilies checked.rows ++ replay.decoded.val.calibration.referenceFamilies ++ exposure.families) = true)
    .withheldFamilyExposure
  return ⟨checked, exactActive, distinct.down, sources.down, families.down⟩

theorem CheckedObservationLineage.withheld_disjoint {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    (lineage : CheckedObservationLineage register registered originals exposure) :
    List.Disjoint ((withheldSources lineage.checked.rows).map SourceIndex.digest)
      ((priorSources lineage.checked.rows ++ [registerSelection.register, registerSelection.chronology, assayPin] ++
        otherPacketSources selection replay.decoded.val.observation ++ exposure.sources).map SourceIndex.digest) ∧
    List.Disjoint (withheldFamilies lineage.checked.rows)
      (priorFamilies lineage.checked.rows ++ replay.decoded.val.calibration.referenceFamilies ++ exposure.families) :=
  ⟨groupsDisjoint_sound lineage.source_split, familyDisjoint_sound lineage.family_split⟩

theorem CheckedObservationLineage.active_enrolled {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    (lineage : CheckedObservationLineage register registered originals exposure) :
    ∃ row ∈ lineage.checked.rows, row.record = registered.record ∧
      row.originals.acquisition.measured = acquisition.original.measured ∧
      row.originals.acquisition.contents = acquisition.original.contents :=
  lineage.active

#print axioms CheckedObservationLineage.withheld_disjoint
#print axioms CheckedObservationLineage.active_enrolled

end GeoLean.Validation.AssemblageObservation
