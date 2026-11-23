import GeoLean.Validation.AssemblageReferenceOriginals

/-! Join the exact registered reference, taphonomy and classification
measurements without replacing missing physical masks by observed zero. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General.AssemblageLikelihoodSource (Assay Call)

def ReferenceReading.truthMask : ReferenceReading .reference → Option ℕ
  | .truth mask => mask

def ReferenceReading.preservedMask : ReferenceReading .taphonomy → Option ℕ
  | .physical mask _ => mask

def ReferenceReading.recoveredMask : ReferenceReading .taphonomy → Option ℕ
  | .physical _ mask => mask

def ReferenceReading.calls : ReferenceReading .classification → List Call
  | .classified result => result

structure SelectedStreamTrial {stage : ReferenceStage} (declared : ReferenceTrial) (rows : List (StreamTrial stage)) where
  row : StreamTrial stage
  members : row ∈ rows
  exact_key : row.key = declared.key

def selectStreamTrial {stage : ReferenceStage} (declared : ReferenceTrial) (rows : List (StreamTrial stage)) :
    Option (SelectedStreamTrial declared rows) :=
  match found : rows.find? (fun row => row.key == declared.key) with
  | none => none
  | some row => some ⟨row, List.mem_of_find?_eq_some found,
      beq_iff_eq.mp (List.find?_some (p := fun (trial : StreamTrial stage) => trial.key == declared.key) found)⟩

def truthSupported (assay : Assay) : Option ℕ → Bool
  | none => true
  | some mask => assay.assemblages.any (fun row => row.truth == mask)

def observedSubset : Option ℕ → Option ℕ → Bool
  | some mask, some parent => (mask &&& parent) == mask
  | _, _ => true

def blankConsistent (trial : ReferenceTrial) : Option ℕ → Bool
  | none => true
  | some mask => decide (trial.kind ≠ .processBlank ∨ mask = 0)

structure JointReferenceTrial (assay : Assay) (reference : ReferenceStream .reference)
    (taphonomy : ReferenceStream .taphonomy) (classification : ReferenceStream .classification) where
  declared : ReferenceTrial
  truth : SelectedStreamTrial declared reference.trials
  physical : SelectedStreamTrial declared taphonomy.trials
  classified : SelectedStreamTrial declared classification.trials
  truth_valid : truthSupported assay truth.row.reading.truthMask = true
  blank_valid : blankConsistent declared truth.row.reading.truthMask = true
  recovery_preservation : observedSubset physical.row.reading.recoveredMask physical.row.reading.preservedMask = true
  preservation_truth : observedSubset physical.row.reading.preservedMask truth.row.reading.truthMask = true
  recovery_truth : observedSubset physical.row.reading.recoveredMask truth.row.reading.truthMask = true

def JointReferenceTrial.knownBlank {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification) : Bool :=
  decide (trial.declared.kind = .processBlank ∧ trial.truth.row.reading.truthMask = some 0)

def JointReferenceTrial.knownNonzero {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification) : Bool :=
  match trial.truth.row.reading.truthMask with
  | none => false
  | some mask => decide (0 < mask)

inductive ReferenceTrialFailure
  | missingTrial (stage : ReferenceStage) (trial : String)
  | unknownTruth (trial : String)
  | blankConflict (trial : String)
  | physicalConflict (trial : String)
  | missingKnownBlank
  | missingNonzeroReference
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : ReferenceTrialFailure) :
    Except ReferenceTrialFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def requiredTrial {stage : ReferenceStage} (declared : ReferenceTrial) (rows : List (StreamTrial stage)) :
    Except ReferenceTrialFailure (SelectedStreamTrial declared rows) :=
  match selectStreamTrial declared rows with
  | none => .error (.missingTrial stage declared.trial)
  | some trial => .ok trial

def joinReferenceTrial (assay : Assay) (reference : ReferenceStream .reference)
    (taphonomy : ReferenceStream .taphonomy) (classification : ReferenceStream .classification)
    (declared : ReferenceTrial) :
    Except ReferenceTrialFailure {row : JointReferenceTrial assay reference taphonomy classification //
      row.declared = declared} := do
  let truth ← requiredTrial declared reference.trials
  let physical ← requiredTrial declared taphonomy.trials
  let classified ← requiredTrial declared classification.trials
  let known := truth.row.reading.truthMask
  let preserved := physical.row.reading.preservedMask
  let recovered := physical.row.reading.recoveredMask
  let truthValid ← require (truthSupported assay known = true) (.unknownTruth declared.trial)
  let blankValid ← require (blankConsistent declared known = true) (.blankConflict declared.trial)
  let nesting ← require (observedSubset recovered preserved = true ∧ observedSubset preserved known = true ∧
    observedSubset recovered known = true) (.physicalConflict declared.trial)
  return ⟨⟨declared, truth, physical, classified, truthValid.down, blankValid.down,
    nesting.down.1, nesting.down.2.1, nesting.down.2.2⟩, rfl⟩

private def joinRegisteredTrials (assay : Assay) (reference : ReferenceStream .reference)
    (taphonomy : ReferenceStream .taphonomy) (classification : ReferenceStream .classification) :
    (declared : List ReferenceTrial) →
      Except ReferenceTrialFailure {rows : List (JointReferenceTrial assay reference taphonomy classification) //
        rows.map JointReferenceTrial.declared = declared}
  | [] => .ok ⟨[], rfl⟩
  | first :: rest => do
    let trial ← joinReferenceTrial assay reference taphonomy classification first
    let tail ← joinRegisteredTrials assay reference taphonomy classification rest
    return ⟨trial.val :: tail.val, by simp only [List.map_cons, trial.property, tail.property]⟩

structure CheckedReferenceTrials (assay : Assay) (reference : ReferenceStream .reference)
    (taphonomy : ReferenceStream .taphonomy) (classification : ReferenceStream .classification)
    (declared : List ReferenceTrial) where
  rows : List (JointReferenceTrial assay reference taphonomy classification)
  exact_roster : rows.map JointReferenceTrial.declared = declared
  known_blank : rows.any JointReferenceTrial.knownBlank = true
  nonzero_reference : rows.any JointReferenceTrial.knownNonzero = true

def checkReferenceTrials {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {sources}
    (checked : CheckedReferenceOriginals registration sources) :
    Except ReferenceTrialFailure (CheckedReferenceTrials replay.decoded.val.assay checked.reference.decoded.val
      checked.taphonomy.decoded.val checked.classification.decoded.val registration.plan.val.trials) := do
  let joined ← joinRegisteredTrials replay.decoded.val.assay checked.reference.decoded.val checked.taphonomy.decoded.val
    checked.classification.decoded.val registration.plan.val.trials
  let blank ← require (joined.val.any JointReferenceTrial.knownBlank = true) .missingKnownBlank
  let nonzero ← require (joined.val.any JointReferenceTrial.knownNonzero = true) .missingNonzeroReference
  return ⟨joined.val, joined.property, blank.down, nonzero.down⟩

theorem JointReferenceTrial.blank_truth {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification)
    (blank : trial.declared.kind = .processBlank) {mask : ℕ}
    (known : trial.truth.row.reading.truthMask = some mask) : mask = 0 := by
  have valid := trial.blank_valid
  rw [known, blankConsistent] at valid
  exact (of_decide_eq_true valid).resolve_left (fun different => different blank)

theorem JointReferenceTrial.known_truth_supported {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification) {mask : ℕ}
    (known : trial.truth.row.reading.truthMask = some mask) :
    ∃ row ∈ assay.assemblages, row.truth = mask := by
  have admitted := trial.truth_valid
  rw [known, truthSupported] at admitted
  obtain ⟨row, present, exact⟩ := List.any_eq_true.mp admitted
  exact ⟨row, present, beq_iff_eq.mp exact⟩

theorem JointReferenceTrial.recovery_within_preservation {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification) {recovered preserved : ℕ}
    (measuredRecovery : trial.physical.row.reading.recoveredMask = some recovered)
    (measuredPreservation : trial.physical.row.reading.preservedMask = some preserved) :
    recovered &&& preserved = recovered := by
  have admitted := trial.recovery_preservation
  rw [measuredRecovery, measuredPreservation, observedSubset] at admitted
  exact beq_iff_eq.mp admitted

theorem CheckedReferenceTrials.blank_present {assay reference taphonomy classification declared}
    (checked : CheckedReferenceTrials assay reference taphonomy classification declared) :
    ∃ row ∈ checked.rows, row.declared.kind = .processBlank ∧ row.truth.row.reading.truthMask = some 0 := by
  obtain ⟨row, present, blank⟩ := List.any_eq_true.mp checked.known_blank
  exact ⟨row, present, of_decide_eq_true blank⟩

#print axioms JointReferenceTrial.blank_truth
#print axioms JointReferenceTrial.known_truth_supported
#print axioms JointReferenceTrial.recovery_within_preservation
#print axioms CheckedReferenceTrials.blank_present

end GeoLean.Validation.AssemblageObservation
