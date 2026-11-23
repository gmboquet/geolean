import GeoLean.Validation.AssemblageAcquisition

/-! The adopted original observation register assigns an exact role to
each acquisition at its selected assay and chronology. The registered
role preserves the distinction between fit, tuned and withheld material. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General (SourceIndex)
open GeoLean.General.AssemblageLikelihoodSource (digest? identifier?)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded)

inductive ObservationRole
  | fit
  | withheld
  | tuned
  deriving DecidableEq, Repr

def decodeRole : Value → Option ObservationRole
  | .string "fit" => some .fit
  | .string "withheld" => some .withheld
  | .string "tuned" => some .tuned
  | _ => none

structure RegisteredObservation where
  source : String
  sample : String
  family : String
  event : String
  role : ObservationRole
  deriving DecidableEq

def decodeRegisteredObservation (value : Value) : Option RegisteredObservation := do
  let fields ← Fields.object? ["source", "sample", "family", "event", "role"] value
  return ⟨← Fields.field? fields "source" >>= digest?, ← Fields.field? fields "sample" >>= identifier?,
    ← Fields.field? fields "family" >>= identifier?, ← Fields.field? fields "event" >>= identifier?,
    ← Fields.field? fields "role" >>= decodeRole⟩

structure ObservationRegister where
  chronology : String
  assay : String
  observations : List RegisteredObservation

def decodeObservationRegister (value : Value) : Option ObservationRegister := do
  let fields ← Fields.object? ["format", "chronology", "assay", "records"] value
  Fields.literal? "scicert-fossil-assemblage-opportunities/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "chronology" >>= digest?, ← Fields.field? fields "assay" >>= digest?,
    ← Fields.field? fields "records" >>= Fields.array? decodeRegisteredObservation⟩

def ObservationRegister.Valid (register : ObservationRegister) : Prop :=
  register.observations.length ≤ 64 ∧ (register.observations.map RegisteredObservation.source).Nodup ∧
    (register.observations.map RegisteredObservation.sample).Nodup ∧
    (register.observations.map RegisteredObservation.family).Nodup ∧
    register.observations.any (fun row => decide (row.role = .fit)) = true

instance (register : ObservationRegister) : Decidable register.Valid := by
  unfold ObservationRegister.Valid
  infer_instance

/-- The selected register, chronology and assay are authenticated host inputs. -/
structure ObservationRegisterSelection where
  register : SourceIndex
  chronology : SourceIndex
  assay : SourceIndex

structure CheckedObservationRegister (selected : ObservationRegisterSelection) (original : Document) (limits : Limits) where
  exact_original : original.Binds selected.register
  decoded : Decoded decodeObservationRegister original limits
  scope : decoded.val.chronology = selected.chronology.digest ∧ decoded.val.assay = selected.assay.digest
  admitted : decoded.val.Valid

inductive ObservationRegisterFailure
  | originalMismatch
  | registerRejected
  | registerScopeMismatch
  | invalidRoster
  | acquisitionAssayMismatch
  | unregisteredAcquisition
  | registeredIdentityMismatch
  deriving DecidableEq, Repr

def checkObservationRegister (selected : ObservationRegisterSelection) (original : Document) (limits : Limits) :
    Except ObservationRegisterFailure (CheckedObservationRegister selected original limits) :=
  if bound : original.Binds selected.register then
    match extracted : Fields.decodeBytes decodeObservationRegister original.contents limits with
    | none => .error .registerRejected
    | some register =>
      if scope : register.chronology = selected.chronology.digest ∧ register.assay = selected.assay.digest then
        if admitted : register.Valid then .ok ⟨bound, ⟨register, extracted⟩, scope, admitted⟩
        else .error .invalidRoster
      else .error .registerScopeMismatch
  else .error .originalMismatch

def RegisteredObservation.Matches (row : RegisteredObservation) (source : SourceIndex) (reading : Acquisition) : Prop :=
  row.source = source.digest ∧ row.sample = reading.sample ∧ row.family = reading.family ∧ row.event = reading.event

instance (row : RegisteredObservation) (source : SourceIndex) (reading : Acquisition) :
    Decidable (row.Matches source reading) := by
  unfold RegisteredObservation.Matches
  infer_instance

structure RegisteredAcquisition {registerSelection registerOriginal limits}
    (register : CheckedObservationRegister registerSelection registerOriginal limits)
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} (acquisition : CheckedAcquisition replay assayPin assayOriginal) where
  same_assay : registerSelection.assay = assayPin
  record : RegisteredObservation
  enrolled : record ∈ register.decoded.val.observations
  exact_identity : record.Matches acquisition.original.measured acquisition.reading.val

def registerAcquisition {registerSelection registerOriginal limits}
    (register : CheckedObservationRegister registerSelection registerOriginal limits)
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} (acquisition : CheckedAcquisition replay assayPin assayOriginal) :
    Except ObservationRegisterFailure (RegisteredAcquisition register acquisition) :=
  if sameAssay : registerSelection.assay = assayPin then
    match found : register.decoded.val.observations.find? (fun row => row.sample == acquisition.reading.val.sample) with
    | none => .error .unregisteredAcquisition
    | some row =>
      if exact : row.Matches acquisition.original.measured acquisition.reading.val then
        .ok ⟨sameAssay, row, List.mem_of_find?_eq_some found, exact⟩
      else .error .registeredIdentityMismatch
  else .error .acquisitionAssayMismatch

theorem CheckedObservationRegister.fit_enrolled {selected original limits}
    (register : CheckedObservationRegister selected original limits) :
    ∃ row ∈ register.decoded.val.observations, row.role = .fit := by
  obtain ⟨row, enrolled, fit⟩ := List.any_eq_true.mp register.admitted.2.2.2.2
  exact ⟨row, enrolled, of_decide_eq_true fit⟩

theorem RegisteredAcquisition.exact_source {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    (registered : RegisteredAcquisition register acquisition) :
    registered.record.source = replay.decoded.val.observation.source ∧
      registered.record.sample = replay.decoded.val.observation.sample ∧
      registered.record.family = replay.decoded.val.observation.family ∧
      registered.record.event = replay.decoded.val.observation.event := by
  obtain ⟨source, sample, family, event⟩ := registered.exact_identity
  obtain ⟨_, _, _, _, _, exactSample, exactFamily, exactEvent, _, _⟩ := acquisition.supports
  exact ⟨source.trans acquisition.exact_source, sample.trans exactSample, family.trans exactFamily, event.trans exactEvent⟩

#print axioms CheckedObservationRegister.fit_enrolled
#print axioms RegisteredAcquisition.exact_source

end GeoLean.Validation.AssemblageObservation
