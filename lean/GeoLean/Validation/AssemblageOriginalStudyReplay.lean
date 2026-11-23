import GeoLean.Validation.AssemblageCalibratedPreference

/-! Compose the original observation and reference custody checks before
projecting a calibrated two-history fossil likelihood. Document
measurements and host selections are inputs to the owned check. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General (SourceIndex)
open GeoLean.General.AssemblageLikelihoodSource (ReplayResult)
open GeoLean.Wire (Limits)
open SharedBiasOriginals (Document)
open SharedSystematicConsistency (Band)

structure OriginalStudyInputs where
  selection : OriginalSelection
  packet : Document
  evidence : List Document
  registerSelection : ObservationRegisterSelection
  registerOriginal : Document
  assayOriginal : Document
  acquisitions : List AcquisitionOriginals
  exposure : ObservationExposure
  ancestryPin : SourceIndex
  ancestryOriginal : Document
  references : ReferenceOriginals

inductive OriginalStudyFailure
  | packet (reason : OriginalReplayFailure)
  | register (reason : ObservationRegisterFailure)
  | acquisition (reason : AcquisitionFailure)
  | enrollment (reason : ObservationRegisterFailure)
  | lineage (reason : LineageFailure)
  | ancestry (reason : AncestryFailure)
  | referenceRegistration (reason : ReferenceRegistrationFailure)
  | referenceOriginals (reason : ReferenceOriginalsFailure)
  | calibration (reason : CalibratedOriginalFailure)
  deriving DecidableEq

structure CheckedOriginalStudy (inputs : OriginalStudyInputs) (limits : Limits) where
  packet : CheckedOriginalReplay inputs.selection inputs.packet inputs.evidence limits
  register : CheckedObservationRegister inputs.registerSelection inputs.registerOriginal limits
  acquisition : CheckedAcquisition packet inputs.registerSelection.assay inputs.assayOriginal
  enrollment : RegisteredAcquisition register acquisition
  lineage : CheckedObservationLineage register enrollment inputs.acquisitions inputs.exposure
  ancestry : CheckedSpecimenAncestry lineage inputs.ancestryPin inputs.ancestryOriginal
  registration : CheckedReferenceRegistration ancestry
  references : CheckedReferenceOriginals registration inputs.references
  calibration : CheckedCalibratedOriginal references

def checkOriginalStudy (inputs : OriginalStudyInputs) (limits : Limits) :
    Except OriginalStudyFailure (CheckedOriginalStudy inputs limits) := do
  let packet ← (checkOriginalReplay inputs.selection inputs.packet inputs.evidence limits).mapError .packet
  let register ← (checkObservationRegister inputs.registerSelection inputs.registerOriginal limits).mapError .register
  let acquisition ← (checkAcquisition packet inputs.registerSelection.assay inputs.assayOriginal).mapError .acquisition
  let enrollment ← (registerAcquisition register acquisition).mapError .enrollment
  let lineage ← (checkObservationLineage enrollment inputs.acquisitions inputs.exposure).mapError .lineage
  let ancestry ← (checkSpecimenAncestry lineage inputs.ancestryPin inputs.ancestryOriginal).mapError .ancestry
  let registration ← (checkReferenceRegistration ancestry).mapError .referenceRegistration
  let references ← (checkReferenceOriginals registration inputs.references).mapError .referenceOriginals
  let calibration ← (checkCalibratedOriginal references).mapError .calibration
  return ⟨packet, register, acquisition, enrollment, lineage, ancestry, registration, references, calibration⟩

structure OriginalStudyResult where
  observationRole : ObservationRole
  registered : ReplayResult
  mixture : Band
  endpoints : LikelihoodPoint × LikelihoodPoint
  target : Band
  alternative : Band
  conditioning : ConditioningScope
  preference : PreferenceStatus
  deriving DecidableEq

def CheckedOriginalStudy.result {inputs limits} (checked : CheckedOriginalStudy inputs limits) : OriginalStudyResult :=
  let endpoints := checked.calibration.likelihoodEndpoints
  let posterior := checked.calibration.posteriorBand
  ⟨checked.enrollment.record.role, checked.packet.result, checked.calibration.batch.mixtureSupport,
    endpoints, posterior.target, posterior.alternative, conditioningScope endpoints.1 endpoints.2,
    targetPreference posterior.target⟩

def replayOriginalStudy (inputs : OriginalStudyInputs) (limits : Limits) :
    Except OriginalStudyFailure OriginalStudyResult :=
  (checkOriginalStudy inputs limits).map CheckedOriginalStudy.result

theorem CheckedOriginalStudy.selected_originals {inputs limits} (checked : CheckedOriginalStudy inputs limits) :
    inputs.packet.Binds inputs.selection.packet ∧ List.Forall₂ Document.Binds inputs.evidence inputs.selection.evidence ∧
      inputs.registerOriginal.Binds inputs.registerSelection.register ∧
      inputs.assayOriginal.Binds inputs.registerSelection.assay ∧ inputs.ancestryOriginal.Binds inputs.ancestryPin :=
  ⟨checked.packet.exact_packet, checked.packet.evidence_binds, checked.register.exact_original,
    checked.acquisition.exact_assay, checked.ancestry.exact_original⟩

theorem CheckedOriginalStudy.result_sound {inputs limits} (checked : CheckedOriginalStudy inputs limits) :
    NormalizedReplay checked.result.registered ∧
      checked.result.conditioning ≠ .absent ∧ checked.result.preference.MatchesBand checked.result.target :=
  ⟨checked.packet.normalized, checked.calibration.conditioning_scope_nonempty, targetPreference_matches _⟩

#print axioms checkOriginalStudy
#print axioms CheckedOriginalStudy.selected_originals
#print axioms CheckedOriginalStudy.result_sound

end GeoLean.Validation.AssemblageObservation
