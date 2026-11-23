import GeoLean.General.ScientificTypes

/-! Matched access and resources for an original baseline/candidate comparison. -/
namespace GeoLean.Statistics.MeasuredGain

open GeoLean.General (SourceIndex)

structure Resources where
  wallTicks : ℕ
  cpuTicks : ℕ
  peakBytes : ℕ
  bytesRead : ℕ
  attempts : ℕ
  deriving DecidableEq

def Resources.Fits (used ceiling : Resources) : Prop :=
  used.wallTicks ≤ ceiling.wallTicks ∧ used.cpuTicks ≤ ceiling.cpuTicks ∧ used.peakBytes ≤ ceiling.peakBytes ∧
    used.bytesRead ≤ ceiling.bytesRead ∧ used.attempts ≤ ceiling.attempts

instance (used ceiling : Resources) : Decidable (used.Fits ceiling) := by
  unfold Resources.Fits
  infer_instance

structure Conditions where
  protocol : SourceIndex
  evaluator : SourceIndex
  metric : SourceIndex
  taskFamily : SourceIndex
  cases : List SourceIndex
  accessPolicy : SourceIndex
  eligibleInputs : List SourceIndex
  platform : SourceIndex
  resourceMethod : SourceIndex
  ceiling : Resources
  deriving DecidableEq

def Conditions.Valid (conditions : Conditions) : Prop :=
  conditions.cases ≠ [] ∧ conditions.cases.Nodup ∧ conditions.eligibleInputs.Nodup ∧
    0 < conditions.ceiling.wallTicks ∧ 0 < conditions.ceiling.peakBytes ∧ 0 < conditions.ceiling.attempts

instance (conditions : Conditions) : Decidable conditions.Valid := by
  unfold Conditions.Valid
  infer_instance

structure Registration where
  original : SourceIndex
  campaign : SourceIndex
  comparison : SourceIndex
  baseline : SourceIndex
  candidate : SourceIndex
  conditions : Conditions
  frozenAt : ℕ
  deriving DecidableEq

inductive Arm where
  | baseline
  | candidate
  deriving DecidableEq, Repr

def Registration.checkpoint (registration : Registration) : Arm → SourceIndex
  | .baseline => registration.baseline
  | .candidate => registration.candidate

inductive Disposition where
  | completed (result : SourceIndex)
  | failed (reason : SourceIndex)
  | interrupted (record : SourceIndex)
  deriving DecidableEq

structure Observation where
  original : SourceIndex
  observer : SourceIndex
  selected : SourceIndex
  arm : Arm
  checkpoint : SourceIndex
  conditions : Conditions
  readInputs : List SourceIndex
  started : ℕ
  finished : ℕ
  recorded : ℕ
  usageOriginal : SourceIndex
  used : Resources
  disposition : Disposition
  deriving DecidableEq

def Observation.Valid (observation : Observation) (registered : Registration) (arm : Arm) : Prop :=
  observation.selected = registered.original ∧ observation.arm = arm ∧
    observation.checkpoint = registered.checkpoint arm ∧ observation.conditions = registered.conditions ∧
    registered.frozenAt < observation.started ∧ observation.started ≤ observation.finished ∧
    observation.finished ≤ observation.recorded ∧
    observation.used.Fits registered.conditions.ceiling ∧
    ∀ original ∈ observation.readInputs, original ∈ registered.conditions.eligibleInputs

instance (observation : Observation) (registered : Registration) (arm : Arm) :
    Decidable (observation.Valid registered arm) := by
  unfold Observation.Valid
  infer_instance

structure Pair where
  baseline : Observation
  candidate : Observation
  deriving DecidableEq

def Pair.Valid (pair : Pair) (registered : Registration) : Prop :=
  registered.conditions.Valid ∧ pair.baseline.Valid registered .baseline ∧
    pair.candidate.Valid registered .candidate ∧ pair.baseline.original ≠ pair.candidate.original

instance (pair : Pair) (registered : Registration) : Decidable (pair.Valid registered) := by
  unfold Pair.Valid
  infer_instance

theorem Pair.exact_same_evaluation {pair : Pair} {registered : Registration} (valid : pair.Valid registered) :
    pair.baseline.conditions = registered.conditions ∧ pair.candidate.conditions = registered.conditions ∧
    pair.baseline.conditions = pair.candidate.conditions := by
  rcases valid.2.1 with ⟨_, _, _, baselineConditions, _⟩
  rcases valid.2.2.1 with ⟨_, _, _, candidateConditions, _⟩
  exact ⟨baselineConditions, candidateConditions, baselineConditions.trans candidateConditions.symm⟩

theorem Pair.same_evaluator_and_access {pair : Pair} {registered : Registration} (valid : pair.Valid registered) :
    pair.baseline.conditions.evaluator = pair.candidate.conditions.evaluator ∧
    pair.baseline.conditions.accessPolicy = pair.candidate.conditions.accessPolicy ∧
    pair.baseline.conditions.eligibleInputs = pair.candidate.conditions.eligibleInputs ∧
    pair.baseline.conditions.platform = pair.candidate.conditions.platform := by
  have conditions := (Pair.exact_same_evaluation valid).2.2
  exact ⟨congrArg Conditions.evaluator conditions, congrArg Conditions.accessPolicy conditions,
    congrArg Conditions.eligibleInputs conditions, congrArg Conditions.platform conditions⟩

theorem Pair.both_runs_within_one_budget {pair : Pair} {registered : Registration} (valid : pair.Valid registered) :
    pair.baseline.used.Fits registered.conditions.ceiling ∧ pair.candidate.used.Fits registered.conditions.ceiling := by
  rcases valid.2.1 with ⟨_, _, _, _, _, _, _, baselineUsage, _⟩
  rcases valid.2.2.1 with ⟨_, _, _, _, _, _, _, candidateUsage, _⟩
  exact ⟨baselineUsage, candidateUsage⟩

theorem Pair.only_selected_inputs_were_read {pair : Pair} {registered : Registration} (valid : pair.Valid registered) :
    (∀ original ∈ pair.baseline.readInputs, original ∈ registered.conditions.eligibleInputs) ∧
    (∀ original ∈ pair.candidate.readInputs, original ∈ registered.conditions.eligibleInputs) := by
  rcases valid.2.1 with ⟨_, _, _, _, _, _, _, _, baselineReads⟩
  rcases valid.2.2.1 with ⟨_, _, _, _, _, _, _, _, candidateReads⟩
  exact ⟨baselineReads, candidateReads⟩

theorem Pair.exact_checkpoint_arms {pair : Pair} {registered : Registration} (valid : pair.Valid registered) :
    pair.baseline.checkpoint = registered.baseline ∧ pair.candidate.checkpoint = registered.candidate :=
  ⟨valid.2.1.2.2.1, valid.2.2.1.2.2.1⟩

#print axioms Pair.exact_same_evaluation
#print axioms Pair.same_evaluator_and_access
#print axioms Pair.both_runs_within_one_budget
#print axioms Pair.only_selected_inputs_were_read
#print axioms Pair.exact_checkpoint_arms

end GeoLean.Statistics.MeasuredGain
