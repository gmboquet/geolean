import GeoLean.Validation.AssemblageCalibrationEventReplay

/-! Replay every enrolled calibration event with the original plan's
precision and its allocation over the complete assay roster. -/
namespace GeoLean.Validation.AssemblageObservation

structure CalibrationBatch (assay : GeoLean.General.AssemblageLikelihoodSource.Assay)
    (reference : ReferenceStream .reference) (taphonomy : ReferenceStream .taphonomy)
    (classification : ReferenceStream .classification) (plan : ReferencePlan) where
  trials : CheckedReferenceTrials assay reference taphonomy classification plan.trials
  events : List (CalibrationEventReplay trials plan.dyadicBits
    (calibrationPerBoundRisk plan.risk (calibrationEventRoster assay).length))
  exact_roster : events.map CalibrationEventReplay.event = calibrationEventRoster assay

def replayCalibrationBatch {assay reference taphonomy classification} (plan : ReferencePlan)
    (valid : plan.Valid) (trials : CheckedReferenceTrials assay reference taphonomy classification plan.trials) :
    CalibrationBatch assay reference taphonomy classification plan := by
  let roster := calibrationEventRoster assay
  have riskValid := calibrationPerBoundRisk_valid roster.length valid.1.1 valid.1.2
  refine ⟨trials, roster.attach.map (fun event =>
    replayCalibrationEvent trials event.val event.property riskValid.1 riskValid.2), ?_⟩
  rw [List.map_map]
  exact List.attach_map_subtype_val roster

def replayOriginalCalibrationBatch {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {sources}
    (closure : CheckedReferenceOriginals registration sources) :
    Except ReferenceTrialFailure (CalibrationBatch replay.decoded.val.assay closure.reference.decoded.val
      closure.taphonomy.decoded.val closure.classification.decoded.val registration.plan.val) :=
  (checkReferenceTrials closure).map (replayCalibrationBatch registration.plan.val registration.valid)

def CalibrationBatch.incompatibleIds {assay reference taphonomy classification plan}
    (batch : CalibrationBatch assay reference taphonomy classification plan) : List String :=
  batch.trials.incompatible.map fun trial => trial.declared.trial

theorem CalibrationBatch.incompatible_exact {assay reference taphonomy classification plan}
    (batch : CalibrationBatch assay reference taphonomy classification plan) {id : String} :
    id ∈ batch.incompatibleIds ↔
      ∃ trial ∈ batch.trials.rows, trial.declared.trial = id ∧
        ¬ ∃ response ∈ assay.assemblages, ∃ path, path ∈ trial.compatiblePaths response := by
  simp only [CalibrationBatch.incompatibleIds, List.mem_map, CheckedReferenceTrials.incompatible_exact]
  constructor
  · rintro ⟨trial, ⟨enrolled, unsupported⟩, identity⟩
    exact ⟨trial, enrolled, identity, unsupported⟩
  · rintro ⟨trial, enrolled, identity, unsupported⟩
    exact ⟨trial, ⟨enrolled, unsupported⟩, identity⟩

theorem CalibrationBatch.event_count_exact {assay reference taphonomy classification plan}
    (batch : CalibrationBatch assay reference taphonomy classification plan) :
    batch.events.length = (calibrationEventRoster assay).length := by
  simpa only [List.length_map] using congrArg List.length batch.exact_roster

theorem CalibrationBatch.risk_budget {assay reference taphonomy classification plan}
    (batch : CalibrationBatch assay reference taphonomy classification plan) (valid : plan.Valid) :
    ((2 * batch.events.length : ℕ) : ℚ) * calibrationPerBoundRisk plan.risk
      (calibrationEventRoster assay).length ≤ plan.risk := by
  rw [batch.event_count_exact]
  exact calibrationPerBoundRisk_budget _ valid.1.1.le

#print axioms replayOriginalCalibrationBatch
#print axioms CalibrationBatch.incompatible_exact
#print axioms CalibrationBatch.event_count_exact
#print axioms CalibrationBatch.risk_budget

end GeoLean.Validation.AssemblageObservation
