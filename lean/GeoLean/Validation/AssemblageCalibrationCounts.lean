import GeoLean.Validation.AssemblageCalibrationEvents

/-! Partial reference measurements constrain a fixed calibration event.
Count an unresolved truth as a possible opportunity without assigning a
certain hit or exclusion. Retain trials with incompatible path support. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General.AssemblageLikelihoodSource (Assemblage TaphonomicPath)

inductive EventTrialStatus
  | outsideTruth
  | unresolvedTruth
  | incompatible
  | certainHit
  | certainExclusion
  | ambiguous
  deriving DecidableEq, Repr

def statusForPaths (paths event : List TaphonomicPath) : EventTrialStatus :=
  if paths.isEmpty then .incompatible
  else if paths.all (fun path => decide (path ∈ event)) then .certainHit
  else if paths.all (fun path => decide (path ∉ event)) then .certainExclusion
  else .ambiguous

def JointReferenceTrial.eventStatus {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification)
    (response : Assemblage) (event : List TaphonomicPath) : EventTrialStatus :=
  match trial.truth.row.reading.truthMask with
  | none => .unresolvedTruth
  | some mask =>
    if mask = response.truth then statusForPaths (trial.compatiblePaths response) event
    else .outsideTruth

theorem JointReferenceTrial.unresolved_truth_status {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification)
    (missing : trial.truth.row.reading.truthMask = none) (response : Assemblage) (event : List TaphonomicPath) :
    trial.eventStatus response event = .unresolvedTruth := by
  simp only [JointReferenceTrial.eventStatus, missing]

theorem statusForPaths_certain_hit {paths event} (result : statusForPaths paths event = .certainHit) :
    paths ≠ [] ∧ ∀ path ∈ paths, path ∈ event := by
  unfold statusForPaths at result
  split at result
  · contradiction
  · rename_i supported
    split at result
    · rename_i allHits
      refine ⟨fun empty => ?_, fun path compatible => ?_⟩
      · exact supported (by simp [empty])
      · exact of_decide_eq_true (List.all_eq_true.mp allHits path compatible)
    · split at result <;> contradiction

theorem statusForPaths_certain_exclusion {paths event}
    (result : statusForPaths paths event = .certainExclusion) :
    paths ≠ [] ∧ ∀ path ∈ paths, path ∉ event := by
  unfold statusForPaths at result
  split at result
  · contradiction
  · rename_i supported
    split at result
    · contradiction
    · split at result
      · rename_i allExcluded
        refine ⟨fun empty => ?_, fun path compatible => ?_⟩
        · exact supported (by simp [empty])
        · exact of_decide_eq_true (List.all_eq_true.mp allExcluded path compatible)
      · contradiction

theorem JointReferenceTrial.certain_hit {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification)
    {response : Assemblage} {event : List TaphonomicPath}
    (hit : trial.eventStatus response event = .certainHit) :
    trial.truth.row.reading.truthMask = some response.truth ∧ trial.compatiblePaths response ≠ [] ∧
      ∀ path ∈ trial.compatiblePaths response, path ∈ event := by
  unfold JointReferenceTrial.eventStatus at hit
  split at hit
  · contradiction
  · rename_i mask known
    split at hit
    · rename_i expected
      exact ⟨by simpa only [expected] using known, statusForPaths_certain_hit hit⟩
    · contradiction

theorem JointReferenceTrial.certain_exclusion {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification)
    {response : Assemblage} {event : List TaphonomicPath}
    (excluded : trial.eventStatus response event = .certainExclusion) :
    trial.truth.row.reading.truthMask = some response.truth ∧ trial.compatiblePaths response ≠ [] ∧
      ∀ path ∈ trial.compatiblePaths response, path ∉ event := by
  unfold JointReferenceTrial.eventStatus at excluded
  split at excluded
  · contradiction
  · rename_i mask known
    split at excluded
    · rename_i expected
      exact ⟨by simpa only [expected] using known, statusForPaths_certain_exclusion excluded⟩
    · contradiction

def EventTrialStatus.opportunity : EventTrialStatus → ℕ
  | .outsideTruth => 0
  | _ => 1

def EventTrialStatus.hit : EventTrialStatus → ℕ
  | .certainHit => 1
  | _ => 0

def EventTrialStatus.exclusion : EventTrialStatus → ℕ
  | .certainExclusion => 1
  | _ => 0

structure CalibrationCounts where
  opportunities : ℕ
  hits : ℕ
  exclusions : ℕ
  deriving DecidableEq, Repr

def countStatuses (statuses : List EventTrialStatus) : CalibrationCounts :=
  ⟨(statuses.map EventTrialStatus.opportunity).sum,
    (statuses.map EventTrialStatus.hit).sum, (statuses.map EventTrialStatus.exclusion).sum⟩

theorem countStatuses_sound (statuses : List EventTrialStatus) :
    (countStatuses statuses).hits + (countStatuses statuses).exclusions ≤ (countStatuses statuses).opportunities := by
  induction statuses with
  | nil => decide
  | cons head rest ih =>
    simp only [countStatuses, List.map_cons, List.sum_cons] at ih ⊢
    cases head <;> simp only [EventTrialStatus.opportunity, EventTrialStatus.hit, EventTrialStatus.exclusion] <;> omega

def CheckedReferenceTrials.eventStatuses {assay reference taphonomy classification declared}
    (checked : CheckedReferenceTrials assay reference taphonomy classification declared)
    (response : Assemblage) (event : List TaphonomicPath) : List EventTrialStatus :=
  checked.rows.map (fun trial => trial.eventStatus response event)

def CheckedReferenceTrials.eventCounts {assay reference taphonomy classification declared}
    (checked : CheckedReferenceTrials assay reference taphonomy classification declared)
    (response : Assemblage) (event : List TaphonomicPath) : CalibrationCounts :=
  countStatuses (checked.eventStatuses response event)

#print axioms JointReferenceTrial.unresolved_truth_status
#print axioms JointReferenceTrial.certain_hit
#print axioms JointReferenceTrial.certain_exclusion
#print axioms countStatuses_sound

end GeoLean.Validation.AssemblageObservation
