import GeoLean.Validation.AssemblageCalibrationAssessment

/-! Bind the observation packet and its original chosen mixture fraction
to the interval recomputed from the exact original reference closure. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General.AssemblageLikelihoodSource (decodeBytes_valid)
open SharedSystematicConsistency (Band realBand)

inductive CalibratedOriginalFailure where
  | trialsRejected (reason : ReferenceTrialFailure)
  | incompatibleTrials (originalIds : List String)
  | emptySupport (computed : Band)
  | staleSupport (declared computed : Band)
  deriving DecidableEq

structure CheckedCalibratedOriginal {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {sources}
    (closure : CheckedReferenceOriginals registration sources) where
  batch : CalibrationBatch replay.decoded.val.assay closure.reference.decoded.val
    closure.taphonomy.decoded.val closure.classification.decoded.val registration.plan.val
  batch_replayed : replayOriginalCalibrationBatch closure = .ok batch
  exact_support : batch.assess.band? = some (replay.decoded.val.calibration.lower,
    replay.decoded.val.calibration.upper)

def checkCalibratedOriginal {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {sources}
    (closure : CheckedReferenceOriginals registration sources) :
    Except CalibratedOriginalFailure (CheckedCalibratedOriginal closure) :=
  match replayed : replayOriginalCalibrationBatch closure with
  | .error reason => .error (.trialsRejected reason)
  | .ok batch =>
    match assessed : batch.assess with
    | .incompatible _ => .error (.incompatibleTrials batch.incompatibleIds)
    | .emptyBand _ _ => .error (.emptySupport batch.mixtureSupport)
    | .supported _ _ =>
      let declared := (replay.decoded.val.calibration.lower, replay.decoded.val.calibration.upper)
      if agrees : batch.mixtureSupport = declared then
        .ok ⟨batch, replayed, by rw [assessed]; exact congrArg some agrees⟩
      else .error (.staleSupport declared batch.mixtureSupport)

theorem CheckedCalibratedOriginal.normalized_at_registered_fraction {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {sources}
    {closure : CheckedReferenceOriginals registration sources} (checked : CheckedCalibratedOriginal closure) :
    NormalizedReplay replay.result ∧
      (replay.decoded.val.sharedFraction : ℝ) ∈ realBand checked.batch.mixtureSupport := by
  have valid := decodeBytes_valid replay.decoded.property
  have exactSupport := ((checked.batch.assess.band_exact _).mp checked.exact_support).2.2
  refine ⟨replay.normalized, ?_⟩
  rw [← exactSupport]
  exact ⟨by exact_mod_cast valid.2.2.2.2.1, by exact_mod_cast valid.2.2.2.2.2.1⟩

#print axioms checkCalibratedOriginal
#print axioms CheckedCalibratedOriginal.normalized_at_registered_fraction

end GeoLean.Validation.AssemblageObservation
