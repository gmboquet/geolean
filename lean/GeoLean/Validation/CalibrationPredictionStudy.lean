import GeoLean.Validation.CalibrationPredictionOriginals

/-! Reopen a selected calibration and held-out study. Check payload
identities across partitions as well as original metadata and chronology. -/
namespace GeoLean.Validation.CalibrationPredictionStudy

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded OriginalDocument)
open CalibrationPredictionPartition (HeldOut Identity)
open CalibrationPredictionOriginals (Study ReleaseDocument TrialOriginals TrialCertificate decodeStudy decodeRelease)

structure Context where
  candidate : Document
  protocol : Document
  selectionRule : Document
  jointLaw : Document

def Context.Binds (context : Context) (identity : Identity) : Prop :=
  context.candidate.Binds identity.candidate ∧ context.protocol.Binds identity.protocol ∧
    context.selectionRule.Binds identity.selectionRule ∧ context.jointLaw.Binds identity.jointLaw

instance (context : Context) (identity : Identity) : Decidable (context.Binds identity) := by
  unfold Context.Binds
  infer_instance

structure Originals where
  study : Document
  release : Document
  context : Context
  calibration : List Document
  trials : List TrialOriginals

structure Pins where
  study : SourceIndex
  release : SourceIndex
  deriving DecidableEq

structure OpenedTrial (study : Study) (limits : Limits) where
  selected : HeldOut
  originals : TrialOriginals
  checked : TrialCertificate study selected originals limits

def OpenedTrial.forecastDigest (trial : OpenedTrial study limits) : String := trial.checked.forecast.val.source.digest

def OpenedTrial.observationDigest (trial : OpenedTrial study limits) : String := trial.checked.observation.val.source.digest

abbrev OpenedTrials (study : Study) (selected : List HeldOut) (limits : Limits) :=
  {trials : List (OpenedTrial study limits) // trials.map OpenedTrial.selected = selected}

def OriginalCalibration (originals : List Document) (study : Study) : Prop :=
  originals.map Document.measured = study.selection.calibration.map CalibrationPredictionPartition.Calibration.measurement ∧
    (∀ original ∈ originals, original.Binds original.measured)

instance (originals : List Document) (study : Study) : Decidable (OriginalCalibration originals study) := by
  unfold OriginalCalibration
  infer_instance

def DisjointPayloads (study : Study) (release : ReleaseDocument) (trials : List (OpenedTrial study limits)) : Prop :=
  let forecasts := trials.map OpenedTrial.forecastDigest
  let observations := trials.map OpenedTrial.observationDigest
  let metadata := release.release.trials.flatMap fun trial => [trial.selected.forecast.digest, trial.observation.digest]
  (∀ identity ∈ study.selection.calibrationKeys, identity ∉ forecasts ++ observations) ∧
    observations.Nodup ∧ (∀ identity ∈ observations, identity ∉ forecasts ++ metadata)

instance (study : Study) (release : ReleaseDocument) (trials : List (OpenedTrial study limits)) :
    Decidable (DisjointPayloads study release trials) := by
  unfold DisjointPayloads
  infer_instance

structure Certificate (originals : Originals) (pins : Pins) (approved : Study) (limits : Limits) where
  study : Decoded decodeStudy originals.study limits
  release : Decoded decodeRelease originals.release limits
  exact_originals : originals.study.Binds pins.study ∧ originals.release.Binds pins.release
  exact_selection : study.val = approved
  release_selection : release.val.study = pins.study
  context : originals.context.Binds approved.selection.identity
  calibration : OriginalCalibration originals.calibration approved
  partition : CalibrationPredictionPartition.Certificate approved.selection release.val.release
  trials : OpenedTrials approved release.val.release.trials limits
  payloads : DisjointPayloads approved release.val trials.val

inductive Failure
  | originalMismatch
  | studyRejected
  | releaseRejected
  | selectionMismatch
  | releaseSelectionMismatch
  | contextMismatch
  | calibrationMismatch
  | partitionRejected (reason : CalibrationPredictionPartition.Failure)
  | trialCountMismatch
  | trialRejected (reason : CalibrationPredictionOriginals.Failure)
  | payloadLeakage
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : Failure) :
    Except Failure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def decode {α : Type} (failure : Failure) (decoder : Value → Option α) (original : Document)
    (limits : Limits) : Except Failure (Decoded decoder original limits) :=
  match exact : Fields.decodeBytes decoder original.contents limits with
  | none => .error failure
  | some doc => .ok ⟨doc, exact⟩

private def reopenTrials (study : Study) (limits : Limits) :
    (selected : List HeldOut) → List TrialOriginals → Except Failure (OpenedTrials study selected limits)
  | [], [] => pure ⟨[], rfl⟩
  | first :: rest, original :: next => do
    let opened ← (CalibrationPredictionOriginals.replayTrial study first original limits).mapError .trialRejected
    let tail ← reopenTrials study limits rest next
    return ⟨⟨first, original, opened⟩ :: tail.val, by simp [tail.property]⟩
  | _, _ => throw .trialCountMismatch

def replay (originals : Originals) (pins : Pins) (approved : Study) (limits : Limits) :
    Except Failure (Certificate originals pins approved limits) := do
  let identities ← require (originals.study.Binds pins.study ∧ originals.release.Binds pins.release) .originalMismatch
  let study ← decode .studyRejected decodeStudy originals.study limits
  let release ← decode .releaseRejected decodeRelease originals.release limits
  let selected ← require (study.val = approved) .selectionMismatch
  let linked ← require (release.val.study = pins.study) .releaseSelectionMismatch
  let context ← require (originals.context.Binds approved.selection.identity) .contextMismatch
  let calibration ← require (OriginalCalibration originals.calibration approved) .calibrationMismatch
  let partition ← (CalibrationPredictionPartition.check approved.selection release.val.release).mapError .partitionRejected
  let trials ← reopenTrials approved limits release.val.release.trials originals.trials
  let disjoint ← require (DisjointPayloads approved release.val trials.val) .payloadLeakage
  return ⟨study, release, identities.down, selected.down, linked.down, context.down, calibration.down,
    partition, trials, disjoint.down⟩

theorem Certificate.original_documents {originals pins approved limits}
    (checked : Certificate originals pins approved limits) :
    OriginalDocument decodeStudy originals.study limits approved ∧
      OriginalDocument decodeRelease originals.release limits checked.release.val :=
  ⟨checked.exact_selection ▸ Fields.decodeBytes_sound checked.study.property,
    Fields.decodeBytes_sound checked.release.property⟩

theorem Certificate.retains_trial {originals pins approved limits}
    (checked : Certificate originals pins approved limits) {trial} (selected : trial ∈ approved.selection.trials) :
    ∃ original ∈ checked.trials.val, original.selected.selected = trial ∧
      approved.frozenAt < original.checked.observation.val.availableAt ∧
      original.checked.forecast.val.availableAt < original.checked.observation.val.availableAt := by
  obtain ⟨outcome, retained, exact⟩ := checked.partition.every_trial selected
  obtain ⟨original, consumed, source⟩ := List.mem_map.mp (checked.trials.property.symm ▸ retained)
  exact ⟨original, consumed, (congrArg HeldOut.selected source).trans exact,
    original.checked.chronology.1, original.checked.chronology.2⟩

theorem Certificate.no_calibration_payload_reuse {originals pins approved limits}
    (checked : Certificate originals pins approved limits) {identity : String}
    (selected : identity ∈ approved.selection.calibrationKeys) {trial : OpenedTrial approved limits}
    (retained : trial ∈ checked.trials.val) : trial.forecastDigest ≠ identity ∧ trial.observationDigest ≠ identity := by
  have separated := checked.payloads.1 identity selected
  constructor
  · intro same
    exact separated (List.mem_append_left _ (List.mem_map.mpr ⟨trial, retained, same⟩))
  · intro same
    exact separated (List.mem_append_right _ (List.mem_map.mpr ⟨trial, retained, same⟩))

#print axioms Certificate.original_documents
#print axioms Certificate.retains_trial
#print axioms Certificate.no_calibration_payload_reuse

end GeoLean.Validation.CalibrationPredictionStudy
