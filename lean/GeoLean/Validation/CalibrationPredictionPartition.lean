import GeoLean.General.ScientificTypes

/-! Match the complete prospective selection and original held-out
release. Original data, physical support and systematic group identities
stay separate from calibration. -/
namespace GeoLean.Validation.CalibrationPredictionPartition

open GeoLean.General (SourceIndex)

structure Block where
  physical : SourceIndex
  support : SourceIndex
  biasGroup : SourceIndex
  dependence : List SourceIndex
  deriving DecidableEq

def Block.keys (block : Block) : List String :=
  (block.physical :: block.support :: block.biasGroup :: block.dependence).map SourceIndex.digest

structure Calibration where
  block : Block
  measurement : SourceIndex
  deriving DecidableEq

def Calibration.keys (original : Calibration) : List String :=
  original.measurement.digest :: original.block.keys

structure Trial where
  block : Block
  forecast : SourceIndex
  deriving DecidableEq

structure HeldOut where
  selected : Trial
  observation : SourceIndex
  deriving DecidableEq

def HeldOut.keys (released : HeldOut) : List String :=
  released.observation.digest :: released.selected.forecast.digest :: released.selected.block.keys

structure Identity where
  candidate : SourceIndex
  protocol : SourceIndex
  selectionRule : SourceIndex
  jointLaw : SourceIndex
  deriving DecidableEq

structure Selection where
  identity : Identity
  calibration : List Calibration
  trials : List Trial
  deriving DecidableEq

structure Release where
  identity : Identity
  trials : List HeldOut
  deriving DecidableEq

def Selection.calibrationKeys (approved : Selection) : List String :=
  approved.calibration.flatMap Calibration.keys

def Release.heldOutKeys (released : Release) : List String :=
  released.trials.flatMap HeldOut.keys

def Selection.Valid (approved : Selection) : Prop :=
  approved.calibration ≠ [] ∧ approved.trials ≠ [] ∧
    (approved.calibration.map (fun original => original.block.physical.digest)).Nodup ∧
    (approved.trials.map (fun original => original.block.physical.digest)).Nodup

instance (approved : Selection) : Decidable approved.Valid := by
  unfold Selection.Valid
  infer_instance

def Selection.DisjointEvidence (approved : Selection) (released : Release) : Prop :=
  ∀ identity ∈ approved.calibrationKeys, identity ∉ released.heldOutKeys

instance (approved : Selection) (released : Release) : Decidable (approved.DisjointEvidence released) := by
  unfold Selection.DisjointEvidence
  infer_instance

structure Certificate (approved : Selection) (released : Release) : Type where
  valid : approved.Valid
  exact_study : released.identity = approved.identity
  exact_trials : released.trials.map HeldOut.selected = approved.trials
  unique_releases : (released.trials.map (SourceIndex.digest ∘ HeldOut.observation)).Nodup
  evidence_disjoint : approved.DisjointEvidence released

inductive Failure
  | invalidSelection
  | studyMismatch
  | trialRosterMismatch
  | reusedObservation
  | calibrationLeakage
  deriving DecidableEq, Repr

def check (approved : Selection) (released : Release) : Except Failure (Certificate approved released) := do
  if valid : approved.Valid then
    if study : released.identity = approved.identity then
      if trials : released.trials.map HeldOut.selected = approved.trials then
        if unique : (released.trials.map (SourceIndex.digest ∘ HeldOut.observation)).Nodup then
          if isolated : approved.DisjointEvidence released then pure ⟨valid, study, trials, unique, isolated⟩
          else throw .calibrationLeakage
        else throw .reusedObservation
      else throw .trialRosterMismatch
    else throw .studyMismatch
  else throw .invalidSelection

theorem Certificate.every_trial {approved released} (checked : Certificate approved released)
    {trial : Trial} (selected : trial ∈ approved.trials) :
    ∃ outcome ∈ released.trials, outcome.selected = trial := by
  exact List.mem_map.mp (checked.exact_trials.symm ▸ selected)

theorem Certificate.separated_originals {approved released} (checked : Certificate approved released)
    {calibration : Calibration} (fitted : calibration ∈ approved.calibration)
    {outcome : HeldOut} (heldOut : outcome ∈ released.trials) :
    List.Disjoint calibration.keys outcome.keys := by
  intro source fittedKey heldOutKey
  exact checked.evidence_disjoint source (List.mem_flatMap.mpr ⟨calibration, fitted, fittedKey⟩)
    (List.mem_flatMap.mpr ⟨outcome, heldOut, heldOutKey⟩)

#print axioms Certificate.every_trial
#print axioms Certificate.separated_originals

end GeoLean.Validation.CalibrationPredictionPartition
