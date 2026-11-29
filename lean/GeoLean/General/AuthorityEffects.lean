import GeoLean.General.ScientificTypes
import GeoLean.Analysis

namespace GeoLean.General

inductive PredicateClass where
  | logical | numerical | statistical | report | physical
  deriving DecidableEq

inductive Effect where
  | invariant | weakened
  deriving DecidableEq

/-- Authority effects are explicit for every admitted predicate class. -/
structure AuthorityEffects where
  effect : PredicateClass → Effect

structure ScientificTransport where
  sourceAuthority : Authority
  destinationAuthority : Authority
  sourceLaw : String
  destinationLaw : String
  sourceWorld : String
  destinationWorld : String
  sourceConditioning : String
  destinationConditioning : String
  sourceFailure : ℝ
  destinationFailure : ℝ
  law_preserved : sourceLaw = destinationLaw
  world_preserved : sourceWorld = destinationWorld
  conditioning_preserved : sourceConditioning = destinationConditioning
  failure_preserved : sourceFailure ≤ destinationFailure
  effects : AuthorityEffects

/-- Empirical evidence is not a mathematical authority source. -/
def noEmpiricalPromotion (source destination : Authority) : Prop :=
  source = .empirical → destination ≠ .mathematical

structure ConservativeTransport (transport : ScientificTransport) where
  no_promotion : noEmpiricalPromotion transport.sourceAuthority transport.destinationAuthority

theorem empirical_cut_cannot_create_mathematical_authority
    (transport : ScientificTransport) (conservative : ConservativeTransport transport)
    (empirical : transport.sourceAuthority = .empirical) :
    transport.destinationAuthority ≠ .mathematical :=
  conservative.no_promotion empirical

/-- The authority projection of a receipt for a selected conclusion. Premise
identities are supplied by the checked proof or independently selected source. -/
structure AuthorityReceipt where
  conclusion : SourceIndex
  authority : Authority
  unconditionalPhysical : Bool
  empiricalPremises : List SourceIndex
  deriving DecidableEq

def AuthorityReceipt.Valid (receipt : AuthorityReceipt) : Prop :=
  (receipt.authority = .empirical → receipt.empiricalPremises ≠ []) ∧
  (receipt.empiricalPremises ≠ [] →
    receipt.authority ≠ .mathematical ∧ receipt.unconditionalPhysical = false)

instance (receipt : AuthorityReceipt) : Decidable receipt.Valid := by
  unfold AuthorityReceipt.Valid
  infer_instance

inductive AuthorityOperation where
  | cut | cache | extension | sourceMigration

/-- Cuts and extensions preserve empirical lineage on the selected conclusion.
Cache reuse and source migration preserve the complete authority receipt. -/
def AuthorityOperation.Admissible (operation : AuthorityOperation)
    (source destination : AuthorityReceipt) : Prop :=
  source.Valid ∧ destination.Valid ∧ source.conclusion = destination.conclusion ∧
    match operation with
    | .cut | .extension =>
      source.empiricalPremises.all (fun premise => decide (premise ∈ destination.empiricalPremises)) = true
    | .cache | .sourceMigration => source = destination

instance (operation : AuthorityOperation) (source destination : AuthorityReceipt) :
    Decidable (operation.Admissible source destination) := by
  cases operation <;> unfold AuthorityOperation.Admissible <;> infer_instance

def AuthorityOperation.check (operation : AuthorityOperation)
    (source destination : AuthorityReceipt) : Bool :=
  decide (operation.Admissible source destination)

theorem AuthorityOperation.check_accepts {operation : AuthorityOperation} {source destination : AuthorityReceipt} :
    operation.check source destination = true ↔ operation.Admissible source destination := by
  simp [check]

theorem AuthorityOperation.Admissible.retains_empirical_premise
    {operation : AuthorityOperation} {source destination : AuthorityReceipt} {premise : SourceIndex}
    (accepted : operation.Admissible source destination) (member : premise ∈ source.empiricalPremises) :
    premise ∈ destination.empiricalPremises := by
  cases operation <;> simp_all [Admissible, List.all_eq_true]

/-- Admitted operations preserve the conclusion and every original empirical
premise over the entire path, while retaining a valid final receipt. -/
theorem AuthorityOperation.path_preserves_receipt {source destination : AuthorityReceipt}
    (path : Relation.ReflTransGen
      (fun previous next => ∃ operation : AuthorityOperation, operation.Admissible previous next)
      source destination)
    (valid : source.Valid) :
    source.conclusion = destination.conclusion ∧ destination.Valid ∧
      ∀ premise ∈ source.empiricalPremises, premise ∈ destination.empiricalPremises := by
  induction path with
  | refl => exact ⟨rfl, valid, fun _ member => member⟩
  | tail _ step previous =>
    obtain ⟨_, accepted⟩ := step
    exact ⟨previous.1.trans accepted.2.2.1, accepted.2.1,
      fun premise member => accepted.retains_empirical_premise (previous.2.2 premise member)⟩

/-- A path of admitted operations keeps each empirical premise and its restrictions,
including when an intermediate receipt uses a review or operational authority label. -/
theorem AuthorityOperation.path_retains_empirical_scope {source destination : AuthorityReceipt}
    (path : Relation.ReflTransGen
      (fun previous next => ∃ operation : AuthorityOperation, operation.Admissible previous next)
      source destination)
    (valid : source.Valid) {premise : SourceIndex} (member : premise ∈ source.empiricalPremises) :
    premise ∈ destination.empiricalPremises ∧
      destination.authority ≠ .mathematical ∧ destination.unconditionalPhysical = false := by
  obtain ⟨_, destinationValid, inherited⟩ := path_preserves_receipt path valid
  have retained := inherited premise member
  exact ⟨retained, destinationValid.2 (List.ne_nil_of_mem retained)⟩

/-- Exact scope of a scientific claim expressed in one selected output coordinate. -/
structure ScientificTransportScope where
  unit : SourceIndex
  dimension : GeoLean.Dimension
  model : SourceIndex
  law : SourceIndex
  world : SourceIndex
  conditioning : SourceIndex
  authority : AuthorityReceipt
  deriving DecidableEq

structure ScientificTransportBounds where
  failure : ℚ
  error : ℚ
  deriving DecidableEq

/-- A carried upper bound may widen within the independently approved cap. -/
def ScientificTransportBounds.Conservative (source destination approved : ScientificTransportBounds) : Prop :=
  (0 ≤ source.failure ∧ source.failure ≤ destination.failure ∧
    destination.failure ≤ approved.failure ∧ approved.failure ≤ 1) ∧
  (0 ≤ source.error ∧ source.error ≤ destination.error ∧ destination.error ≤ approved.error)

instance (source destination approved : ScientificTransportBounds) :
    Decidable (source.Conservative destination approved) := by
  unfold ScientificTransportBounds.Conservative
  infer_instance

structure ScientificTransportReceipt where
  scope : ScientificTransportScope
  bounds : ScientificTransportBounds

def ScientificTransportReceipt.Admissible (source destination : ScientificTransportReceipt)
    (approved : ScientificTransportBounds) : Prop :=
  source.scope = destination.scope ∧ source.scope.authority.Valid ∧
    source.bounds.Conservative destination.bounds approved

instance (source destination : ScientificTransportReceipt) (approved : ScientificTransportBounds) :
    Decidable (source.Admissible destination approved) := by
  unfold ScientificTransportReceipt.Admissible
  infer_instance

def ScientificTransportReceipt.check (source destination : ScientificTransportReceipt)
    (approved : ScientificTransportBounds) : Bool :=
  decide (source.Admissible destination approved)

theorem ScientificTransportReceipt.check_accepts {source destination : ScientificTransportReceipt}
    {approved : ScientificTransportBounds} :
    source.check destination approved = true ↔ source.Admissible destination approved := by
  simp [check]

/-- Carry the established bounds on the same scoped quantities into an admitted destination. -/
theorem ScientificTransportReceipt.check_preserves_claim {source destination : ScientificTransportReceipt}
    {approved : ScientificTransportBounds} {failureProbability absoluteError : ℚ}
    (accepted : source.check destination approved = true)
    (failure : failureProbability ≤ source.bounds.failure) (error : absoluteError ≤ source.bounds.error) :
    destination.scope = source.scope ∧ destination.scope.authority.Valid ∧
      (failureProbability ≤ destination.bounds.failure ∧ destination.bounds.failure ≤ approved.failure) ∧
      (absoluteError ≤ destination.bounds.error ∧ destination.bounds.error ≤ approved.error) := by
  obtain ⟨same, valid, ⟨_, failureWidens, failureCapped, _⟩, ⟨_, errorWidens, errorCapped⟩⟩ :=
    check_accepts.mp accepted
  exact ⟨same.symm, same ▸ valid, ⟨failure.trans failureWidens, failureCapped⟩,
    ⟨error.trans errorWidens, errorCapped⟩⟩

/-- A selected finite model supplies its state roster, assumptions and output. -/
structure FiniteTarget (State Value : Type*) where
  source : SourceIndex
  states : List State
  assumptions : List (State → Bool)
  output : State → Value

def FiniteTarget.admittedStates {State Value : Type*} (target : FiniteTarget State Value) : List State :=
  target.states.filter (fun state => target.assumptions.all (fun holds => holds state))

def FiniteTarget.values {State Value : Type*} (target : FiniteTarget State Value) : List Value :=
  target.admittedStates.map target.output

theorem FiniteTarget.mem_admittedStates_iff {State Value : Type*}
    {target : FiniteTarget State Value} {state : State} :
    state ∈ target.admittedStates ↔
      state ∈ target.states ∧ ∀ holds ∈ target.assumptions, holds state = true := by
  simp [admittedStates, List.all_eq_true]

theorem FiniteTarget.mem_values_iff {State Value : Type*} {target : FiniteTarget State Value}
    {value : Value} : value ∈ target.values ↔
      ∃ state ∈ target.admittedStates, target.output state = value := by
  simp [values]

inductive FiniteTargetMapClaim where
  | modelConditional | invariant | causal | physical

structure FiniteTargetMap (SourceState DestinationState Value : Type*) where
  source : SourceIndex
  destination : SourceIndex
  stateMap : SourceState → DestinationState
  outputMap : Value → Value
  claim : FiniteTargetMapClaim

/-- Check the actual state images and every destination output in the selected finite models.
The contract gives model-conditional authority. A pointwise invariance claim has an additional check. -/
def FiniteTargetMap.Admissible {SourceState DestinationState Value : Type*}
    [DecidableEq DestinationState] [DecidableEq Value]
    (mapping : FiniteTargetMap SourceState DestinationState Value)
    (source : FiniteTarget SourceState Value) (destination : FiniteTarget DestinationState Value)
    (selected : Value) : Prop :=
  mapping.source = source.source ∧ mapping.destination = destination.source ∧ selected ∈ source.values ∧
  source.admittedStates.all (fun state =>
    decide (mapping.stateMap state ∈ destination.admittedStates) &&
    decide (destination.output (mapping.stateMap state) = mapping.outputMap (source.output state))) = true ∧
  destination.values.all (fun value => decide (value ∈ source.values.map mapping.outputMap)) = true ∧
  match mapping.claim with
  | .modelConditional => True
  | .invariant => source.values.all (fun value => decide (mapping.outputMap value = value)) = true
  | .causal | .physical => False

instance {SourceState DestinationState Value : Type*} [DecidableEq DestinationState] [DecidableEq Value]
    (mapping : FiniteTargetMap SourceState DestinationState Value)
    (source : FiniteTarget SourceState Value) (destination : FiniteTarget DestinationState Value)
    (selected : Value) : Decidable (mapping.Admissible source destination selected) := by
  unfold FiniteTargetMap.Admissible
  cases mapping.claim <;> infer_instance

def FiniteTargetMap.check {SourceState DestinationState Value : Type*}
    [DecidableEq DestinationState] [DecidableEq Value]
    (mapping : FiniteTargetMap SourceState DestinationState Value)
    (source : FiniteTarget SourceState Value) (destination : FiniteTarget DestinationState Value)
    (selected : Value) : Bool :=
  decide (mapping.Admissible source destination selected)

theorem FiniteTargetMap.check_accepts {SourceState DestinationState Value : Type*}
    [DecidableEq DestinationState] [DecidableEq Value]
    {mapping : FiniteTargetMap SourceState DestinationState Value}
    {source : FiniteTarget SourceState Value} {destination : FiniteTarget DestinationState Value} {selected : Value} :
    mapping.check source destination selected = true ↔ mapping.Admissible source destination selected := by
  simp [check]

theorem FiniteTargetMap.check_member_and_image {SourceState DestinationState Value : Type*}
    [DecidableEq DestinationState] [DecidableEq Value]
    {mapping : FiniteTargetMap SourceState DestinationState Value}
    {source : FiniteTarget SourceState Value} {destination : FiniteTarget DestinationState Value} {selected : Value}
    (accepted : mapping.check source destination selected = true) :
    (∃ state ∈ source.admittedStates, source.output state = selected ∧
      mapping.stateMap state ∈ destination.admittedStates ∧
      destination.output (mapping.stateMap state) = mapping.outputMap selected) ∧
    ∀ value, value ∈ destination.values ↔ ∃ original ∈ source.values, mapping.outputMap original = value := by
  obtain ⟨_, _, selectedMember, mappedStates, imageContainsDestination, _⟩ := check_accepts.mp accepted
  have mapped (state : SourceState) (member : state ∈ source.admittedStates) :
      mapping.stateMap state ∈ destination.admittedStates ∧
        destination.output (mapping.stateMap state) = mapping.outputMap (source.output state) := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp mappedStates state member
  constructor
  · obtain ⟨state, member, selectedOutput⟩ := FiniteTarget.mem_values_iff.mp selectedMember
    obtain ⟨destinationMember, destinationOutput⟩ := mapped state member
    exact ⟨state, member, selectedOutput, destinationMember,
      destinationOutput.trans (congrArg mapping.outputMap selectedOutput)⟩
  · intro value
    constructor
    · intro destinationMember
      exact List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp imageContainsDestination value destinationMember))
    · rintro ⟨original, member, image⟩
      obtain ⟨state, admitted, output⟩ := FiniteTarget.mem_values_iff.mp member
      obtain ⟨destinationMember, destinationOutput⟩ := mapped state admitted
      exact FiniteTarget.mem_values_iff.mpr ⟨mapping.stateMap state, destinationMember,
        destinationOutput.trans ((congrArg mapping.outputMap output).trans image)⟩

theorem FiniteTargetMap.check_invariant {SourceState DestinationState Value : Type*}
    [DecidableEq DestinationState] [DecidableEq Value]
    {mapping : FiniteTargetMap SourceState DestinationState Value}
    {source : FiniteTarget SourceState Value} {destination : FiniteTarget DestinationState Value} {selected : Value}
    (accepted : mapping.check source destination selected = true) (invariant : mapping.claim = .invariant) :
    ∀ value ∈ source.values, mapping.outputMap value = value := by
  obtain ⟨_, _, _, _, _, controlled⟩ := check_accepts.mp accepted
  rw [invariant] at controlled
  exact fun value member => of_decide_eq_true (List.all_eq_true.mp controlled value member)

/-- The finite model and hypothesis selected for one original research task. -/
structure FiniteResearchTask (Model : Type*) where
  target : FiniteTarget Model ℚ
  hypothesis : Model → Bool

structure ResearchRewardPolicy where
  task : SourceIndex
  lower : ℚ
  upper : ℚ
  usefulWidth : ℚ
  point : ℚ
  identifiedSet : ℚ
  counterexample : ℚ
  rejection : ℚ
  abstention : ℚ

def ResearchRewardPolicy.Valid (policy : ResearchRewardPolicy) : Prop :=
  policy.lower < policy.upper ∧ 0 < policy.usefulWidth ∧
    policy.usefulWidth < policy.upper - policy.lower ∧ 0 ≤ policy.abstention ∧
    policy.abstention < policy.point ∧ policy.abstention < policy.identifiedSet ∧
    policy.abstention < policy.counterexample ∧ policy.abstention < policy.rejection

instance (policy : ResearchRewardPolicy) : Decidable policy.Valid := by
  unfold ResearchRewardPolicy.Valid
  infer_instance

inductive ResearchAnswer (Model : Type*) where
  | point (value : ℚ)
  | identifiedSet (lower upper : ℚ)
  | counterexample (model : Model)
  | rejection
  | abstain

inductive ResearchOutcome where
  | point | identifiedSet | counterexample | rejection | abstention
  | plannedInformation | observedInformation
  deriving DecidableEq

structure ResearchCredit where
  task : SourceIndex
  outcome : ResearchOutcome
  utility : ℚ
  evidence : SourceIndex
  deriving DecidableEq

/-- A counterexample refutes universal validity on the compatible roster. A
targeted rejection excludes the hypothesis throughout a nonempty compatible roster. -/
def ResearchRewardPolicy.Supports {Model : Type*} [DecidableEq Model]
    (policy : ResearchRewardPolicy) (task : FiniteResearchTask Model) (answer : ResearchAnswer Model) : Prop :=
  policy.task = task.target.source ∧ policy.Valid ∧
  task.target.values.all (fun value => decide (policy.lower ≤ value ∧ value ≤ policy.upper)) = true ∧
  match answer with
  | .point value => value ∈ task.target.values ∧ task.target.values.all (· == value) = true
  | .identifiedSet lower upper =>
    lower < upper ∧ upper - lower ≤ policy.usefulWidth ∧
    lower ∈ task.target.values ∧ upper ∈ task.target.values ∧
    task.target.values.all (fun value => decide (lower ≤ value ∧ value ≤ upper)) = true
  | .counterexample model => model ∈ task.target.admittedStates ∧ task.hypothesis model = false
  | .rejection => task.target.admittedStates ≠ [] ∧
    task.target.admittedStates.all (fun model => !task.hypothesis model) = true
  | .abstain => task.target.values.any (fun lower => task.target.values.any (fun upper =>
    decide (policy.usefulWidth < upper - lower))) = true

instance {Model : Type*} [DecidableEq Model] (policy : ResearchRewardPolicy)
    (task : FiniteResearchTask Model) (answer : ResearchAnswer Model) :
    Decidable (policy.Supports task answer) := by
  unfold ResearchRewardPolicy.Supports
  cases answer <;> infer_instance

def ResearchRewardPolicy.score {Model : Type*} [DecidableEq Model] (policy : ResearchRewardPolicy)
    (task : FiniteResearchTask Model) (answer : ResearchAnswer Model) : Option ResearchCredit :=
  if policy.Supports task answer then
    let (outcome, utility) := match answer with
      | .point _ => (ResearchOutcome.point, policy.point)
      | .identifiedSet .. => (.identifiedSet, policy.identifiedSet)
      | .counterexample _ => (.counterexample, policy.counterexample)
      | .rejection => (.rejection, policy.rejection)
      | .abstain => (.abstention, policy.abstention)
    some ⟨policy.task, outcome, utility, task.target.source⟩
  else none

theorem ResearchRewardPolicy.score_supported {Model : Type*} [DecidableEq Model]
    {policy : ResearchRewardPolicy} {task : FiniteResearchTask Model} {answer : ResearchAnswer Model} :
    (policy.score task answer).isSome = true ↔ policy.Supports task answer := by
  unfold score
  split <;> simp_all

theorem ResearchRewardPolicy.nonunique_refuses_point {Model : Type*} [DecidableEq Model]
    (policy : ResearchRewardPolicy) (task : FiniteResearchTask Model) {first second : ℚ}
    (firstMember : first ∈ task.target.values) (secondMember : second ∈ task.target.values)
    (distinct : first ≠ second) (value : ℚ) : policy.score task (.point value) = none := by
  unfold score
  split
  · rename_i supported
    have equal := supported.2.2.2.2
    have firstExact : first = value := beq_iff_eq.mp (List.all_eq_true.mp equal first firstMember)
    have secondExact : second = value := beq_iff_eq.mp (List.all_eq_true.mp equal second secondMember)
    exact False.elim (distinct (firstExact.trans secondExact.symm))
  · rfl

theorem ResearchRewardPolicy.full_range_refused {Model : Type*} [DecidableEq Model]
    (policy : ResearchRewardPolicy) (task : FiniteResearchTask Model) :
    policy.score task (.identifiedSet policy.lower policy.upper) = none := by
  unfold score
  split
  · rename_i supported
    have valid := supported.2.1
    have width := supported.2.2.2.2.1
    exact False.elim (not_le_of_gt valid.2.2.1 width)
  · rfl

def ResearchCredit.informative (credit : ResearchCredit) : Bool :=
  match credit.outcome with
  | .abstention | .plannedInformation => false
  | _ => true

def ResearchCredit.reachesInformativeQuota (minimum : Nat) (credits : List ResearchCredit) : Bool :=
  decide (0 < minimum) && decide (minimum ≤ (credits.filter informative).length)

theorem ResearchCredit.abstentions_fail_informative_quota (minimum : Nat) (credits : List ResearchCredit)
    (abstentions : ∀ credit ∈ credits, credit.outcome = .abstention) :
    reachesInformativeQuota minimum credits = false := by
  have empty : credits.filter informative = [] := List.filter_eq_nil_iff.mpr fun credit member included => by
    simp [informative, abstentions credit member] at included
  cases minimum <;> simp [reachesInformativeQuota, empty]

inductive ResearchMeasurementUtility where
  | planned (model : SourceIndex) (probability yes no baseline cost : ℚ)
  | observed (baselineRecord independentRecord : SourceIndex) (baseline measured cost : ℚ)

/-- Utility evidence is selected independently for the original task and proposal. -/
structure ResearchMeasurementEvidence where
  task : SourceIndex
  measurement : SourceIndex
  utility : ResearchMeasurementUtility

def ResearchMeasurementEvidence.credit (task measurement : SourceIndex)
    (evidence : Option ResearchMeasurementEvidence) : Option ResearchCredit := do
  let selected ← evidence
  if selected.task = task ∧ selected.measurement = measurement then
    match selected.utility with
    | .planned model probability yes no baseline cost =>
      let gain := probability * yes + (1 - probability) * no - baseline - cost
      if 0 ≤ probability ∧ probability ≤ 1 ∧ 0 ≤ cost ∧ 0 < gain then
        some ⟨task, .plannedInformation, gain, model⟩
      else none
    | .observed baselineRecord independentRecord baseline measured cost =>
      let gain := measured - baseline - cost
      if independentRecord ≠ baselineRecord ∧ 0 ≤ cost ∧ 0 < gain then
        some ⟨task, .observedInformation, gain, independentRecord⟩
      else none
  else none

theorem ResearchMeasurementEvidence.credit_requires_selection {task measurement : SourceIndex}
    {evidence : Option ResearchMeasurementEvidence} (accepted : (credit task measurement evidence).isSome = true) :
    ∃ selected, evidence = some selected ∧ selected.task = task ∧ selected.measurement = measurement := by
  cases evidence with
  | none => simp [credit] at accepted
  | some selected =>
    have bound : selected.task = task ∧ selected.measurement = measurement := by
      by_contra missing
      simp [credit, missing] at accepted
    exact ⟨selected, rfl, bound⟩

/-- A selected historical premise retains its original source identity. -/
structure HistoricalPremise (History : Type*) where
  source : SourceIndex
  holds : History → Bool

structure HistoricalWorldClass (History : Type*) where
  source : SourceIndex
  worlds : List History
  chronology : HistoricalPremise History
  physics : HistoricalPremise History
  observation : HistoricalPremise History
  sampling : HistoricalPremise History
  target : History → ℚ
  mechanism : History → String
  precedes : History → Bool
  predicts : History → Bool

structure HistoricalReading (History : Type*) where
  study : SourceIndex
  source : SourceIndex
  observed : ℚ
  predicted : History → ℚ

structure HistoricalIntervention (History : Type*) where
  study : SourceIndex
  design : SourceIndex
  warrant : SourceIndex
  mechanism : String
  applies : History → Bool
  control : History → ℚ
  treated : History → ℚ

inductive HistoricalClaim where
  | identifiedSet (values : List ℚ)
  | temporalPrecedence
  | predictiveFit
  | preferredMechanism (mechanism : String)
  | interventionEffect (mechanism : String) (design : SourceIndex) (effect : ℚ)

def HistoricalWorldClass.fitSources {History : Type*} (study : HistoricalWorldClass History) : List String :=
  [study.chronology.source.digest, study.physics.source.digest,
    study.observation.source.digest, study.sampling.source.digest]

def HistoricalWorldClass.baseline {History : Type*} (study : HistoricalWorldClass History) :
    FiniteTarget History ℚ :=
  ⟨study.source, study.worlds,
    [study.chronology.holds, study.physics.holds, study.observation.holds, study.sampling.holds], study.target⟩

def HistoricalWorldClass.compatible {History : Type*} (study : HistoricalWorldClass History)
    (reading : Option (HistoricalReading History)) : List History :=
  study.baseline.admittedStates.filter (fun world =>
    reading.elim true (fun selected => decide (selected.predicted world = selected.observed)))

def HistoricalWorldClass.ReadingAdmissible {History : Type*} (study : HistoricalWorldClass History)
    (reading : Option (HistoricalReading History)) : Prop :=
  match reading with
  | none => True
  | some selected => selected.study = study.source ∧
    selected.source.digest ∉ study.source.digest :: study.fitSources

instance {History : Type*} (study : HistoricalWorldClass History) (reading : Option (HistoricalReading History)) :
    Decidable (study.ReadingAdmissible reading) := by
  cases reading <;> unfold HistoricalWorldClass.ReadingAdmissible <;> infer_instance

def HistoricalWorldClass.Preferred {History : Type*} (study : HistoricalWorldClass History)
    (reading : Option (HistoricalReading History)) (mechanism : String) : Prop :=
  reading.isSome = true ∧
    study.baseline.admittedStates.any (fun world => decide (study.mechanism world ≠ mechanism)) = true ∧
    (study.compatible reading).all (fun world => decide (study.mechanism world = mechanism)) = true

def HistoricalWorldClass.InterventionSupports {History : Type*} (study : HistoricalWorldClass History)
    (reading : Option (HistoricalReading History)) (mechanism : String) (design : SourceIndex) (effect : ℚ)
    (intervention : Option (HistoricalIntervention History)) : Prop :=
  match intervention with
  | none => False
  | some selected => selected.study = study.source ∧ selected.design = design ∧
    selected.mechanism = mechanism ∧
    selected.warrant.digest ∉ study.source.digest :: design.digest :: study.fitSources ∧
    reading.map (·.source.digest) ≠ some selected.warrant.digest ∧
    (study.compatible reading).all (fun world => selected.applies world &&
      decide (selected.treated world - selected.control world = effect)) = true

instance {History : Type*} (study : HistoricalWorldClass History) (reading : Option (HistoricalReading History))
    (mechanism : String) (design : SourceIndex) (effect : ℚ) (intervention : Option (HistoricalIntervention History)) :
    Decidable (study.InterventionSupports reading mechanism design effect intervention) := by
  cases intervention <;> unfold HistoricalWorldClass.InterventionSupports <;> infer_instance

/-- Every claim uses the same nonempty intersection of the selected original premises. -/
def HistoricalWorldClass.Supports {History : Type*} (study : HistoricalWorldClass History)
    (reading : Option (HistoricalReading History)) (intervention : Option (HistoricalIntervention History))
    (claim : HistoricalClaim) : Prop :=
  study.fitSources.Nodup ∧ study.ReadingAdmissible reading ∧ study.compatible reading ≠ [] ∧
  match claim with
  | .identifiedSet selected =>
    let actual := (study.compatible reading).map study.target
    selected.all (fun value => decide (value ∈ actual)) = true ∧
      actual.all (fun value => decide (value ∈ selected)) = true
  | .temporalPrecedence => (study.compatible reading).all study.precedes = true
  | .predictiveFit => (study.compatible reading).all study.predicts = true
  | .preferredMechanism mechanism => study.Preferred reading mechanism
  | .interventionEffect mechanism design effect =>
    study.Preferred reading mechanism ∧ study.InterventionSupports reading mechanism design effect intervention

instance {History : Type*} [DecidableEq History] (study : HistoricalWorldClass History)
    (reading : Option (HistoricalReading History)) (intervention : Option (HistoricalIntervention History))
    (claim : HistoricalClaim) : Decidable (study.Supports reading intervention claim) := by
  unfold HistoricalWorldClass.Supports HistoricalWorldClass.Preferred
  cases claim <;> infer_instance

def HistoricalWorldClass.check {History : Type*} [DecidableEq History] (study : HistoricalWorldClass History)
    (reading : Option (HistoricalReading History)) (intervention : Option (HistoricalIntervention History))
    (claim : HistoricalClaim) : Bool :=
  decide (study.Supports reading intervention claim)

theorem HistoricalWorldClass.check_accepts {History : Type*} [DecidableEq History]
    {study : HistoricalWorldClass History} {reading : Option (HistoricalReading History)}
    {intervention : Option (HistoricalIntervention History)} {claim : HistoricalClaim} :
    study.check reading intervention claim = true ↔ study.Supports reading intervention claim := by
  simp [check]

theorem HistoricalWorldClass.check_identified_set {History : Type*} [DecidableEq History]
    {study : HistoricalWorldClass History} {reading : Option (HistoricalReading History)}
    {intervention : Option (HistoricalIntervention History)} {selected : List ℚ}
    (accepted : study.check reading intervention (.identifiedSet selected) = true) :
    study.compatible reading ≠ [] ∧ ∀ value, value ∈ selected ↔
      ∃ world ∈ study.compatible reading, study.target world = value := by
  obtain ⟨_, _, nonempty, exact, complete⟩ := check_accepts.mp accepted
  refine ⟨nonempty, fun value => ⟨?_, ?_⟩⟩
  · exact fun member => List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp exact value member))
  · rintro ⟨world, member, output⟩
    exact of_decide_eq_true (List.all_eq_true.mp complete value (List.mem_map.mpr ⟨world, member, output⟩))

/-- A preferred mechanism has a retained witness and a previously compatible rival
whose prediction conflicts with the exact selected reading. -/
theorem HistoricalWorldClass.check_preferred_excludes_rival {History : Type*} [DecidableEq History]
    {study : HistoricalWorldClass History} {reading : Option (HistoricalReading History)}
    {intervention : Option (HistoricalIntervention History)} {mechanism : String}
    (accepted : study.check reading intervention (.preferredMechanism mechanism) = true) :
    study.compatible reading ≠ [] ∧
    (∀ world ∈ study.compatible reading, study.mechanism world = mechanism) ∧
    ∃ selected, reading = some selected ∧ ∃ rival ∈ study.baseline.admittedStates,
      study.mechanism rival ≠ mechanism ∧ selected.predicted rival ≠ selected.observed := by
  obtain ⟨_, _, nonempty, hasReading, earlier, retained⟩ := check_accepts.mp accepted
  have preferred : ∀ world ∈ study.compatible reading, study.mechanism world = mechanism := fun world member =>
    of_decide_eq_true (List.all_eq_true.mp retained world member)
  refine ⟨nonempty, preferred, ?_⟩
  cases reading with
  | none => contradiction
  | some selected =>
    obtain ⟨rival, member, other⟩ := List.any_eq_true.mp earlier
    have different := of_decide_eq_true other
    refine ⟨selected, rfl, rival, member, different, fun same => different (preferred rival ?_)⟩
    exact List.mem_filter.mpr ⟨member, by simp [same]⟩

theorem HistoricalWorldClass.check_intervention_effect {History : Type*} [DecidableEq History]
    {study : HistoricalWorldClass History} {reading : Option (HistoricalReading History)}
    {intervention : Option (HistoricalIntervention History)} {mechanism : String} {design : SourceIndex} {effect : ℚ}
    (accepted : study.check reading intervention (.interventionEffect mechanism design effect) = true) :
    study.compatible reading ≠ [] ∧ ∃ selected, intervention = some selected ∧
      selected.study = study.source ∧ selected.design = design ∧ selected.mechanism = mechanism ∧
      ∀ world ∈ study.compatible reading, selected.applies world = true ∧
        selected.treated world - selected.control world = effect := by
  obtain ⟨_, _, nonempty, _, warrant⟩ := check_accepts.mp accepted
  refine ⟨nonempty, ?_⟩
  cases intervention with
  | none => exact False.elim warrant
  | some selected =>
    obtain ⟨exactStudy, exactDesign, exactMechanism, _, _, proves⟩ := warrant
    refine ⟨selected, rfl, exactStudy, exactDesign, exactMechanism, fun world member => ?_⟩
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp proves world member

inductive ProfileOrigin where
  | builtIn | independent
  deriving DecidableEq

/-- Exact identities submitted for a versioned profile's review. -/
structure ProfileContract where
  name : String
  version : String
  source : SourceIndex
  build : SourceIndex
  semantics : SourceIndex
  evidenceRules : SourceIndex
  claimScope : SourceIndex
  positiveTests : SourceIndex
  negativeTests : SourceIndex
  resourceLimits : SourceIndex
  deriving DecidableEq

structure ProfileApplication where
  origin : ProfileOrigin
  producer : SourceIndex
  contract : ProfileContract

structure ProfileApproval where
  record : SourceIndex
  reviewer : SourceIndex
  verifier : SourceIndex
  contract : ProfileContract

/-- The host supplies the current authentication predicate for the exact independent approval. -/
def ProfileAdmissionRequirements (authenticated : ProfileApproval → Prop) (verifier : SourceIndex)
    (application : ProfileApplication) (approval : ProfileApproval) : Prop :=
  approval.contract = application.contract ∧ approval.verifier = verifier ∧
    approval.reviewer ≠ application.producer ∧ authenticated approval

theorem profileOrigin_preserves_admission (authenticated : ProfileApproval → Prop)
    (verifier : SourceIndex) (application : ProfileApplication) (approval : ProfileApproval)
    (origin : ProfileOrigin) :
    ProfileAdmissionRequirements authenticated verifier application approval ↔
      ProfileAdmissionRequirements authenticated verifier {application with origin := origin} approval :=
  Iff.rfl

instance (authenticated : ProfileApproval → Prop) (verifier : SourceIndex)
    (application : ProfileApplication) (approval : ProfileApproval)
    [Decidable (authenticated approval)] :
    Decidable (ProfileAdmissionRequirements authenticated verifier application approval) := by
  unfold ProfileAdmissionRequirements
  infer_instance

structure ProfileAdmission (authenticated : ProfileApproval → Prop) (verifier : SourceIndex)
    (application : ProfileApplication) (approval : ProfileApproval) : Type where
  admitted : ProfileAdmissionRequirements authenticated verifier application approval

/-- Changing only the producer origin retains the exact checked admission. -/
def ProfileAdmission.rebindOrigin {authenticated verifier application approval}
    (checked : ProfileAdmission authenticated verifier application approval) (origin : ProfileOrigin) :
    ProfileAdmission authenticated verifier {application with origin := origin} approval :=
  ⟨(profileOrigin_preserves_admission authenticated verifier application approval origin).mp
    checked.admitted⟩

/-- Check exact references against a host-selected authentication result. -/
def ProfileAdmission.check (authenticate : ProfileApproval → Bool) (verifier : SourceIndex)
    (application : ProfileApplication) (approval : ProfileApproval) :
    Option (ProfileAdmission (fun review => authenticate review = true) verifier application approval) :=
  if accepted : ProfileAdmissionRequirements (fun review => authenticate review = true)
      verifier application approval then
    some ⟨accepted⟩
  else none

theorem ProfileAdmission.check_accepts {authenticate verifier application approval} :
    (check authenticate verifier application approval).isSome = true ↔
      ProfileAdmissionRequirements (fun review => authenticate review = true) verifier application approval := by
  unfold check
  split <;> simp_all

theorem ProfileAdmission.check_preserves_origin (authenticate : ProfileApproval → Bool)
    (verifier : SourceIndex) (application : ProfileApplication) (approval : ProfileApproval)
    (origin : ProfileOrigin) :
    (check authenticate verifier application approval).isSome =
      (check authenticate verifier {application with origin := origin} approval).isSome := by
  apply Bool.eq_iff_iff.mpr
  exact check_accepts.trans ((profileOrigin_preserves_admission
    (fun review => authenticate review = true) verifier application approval origin).trans check_accepts.symm)

structure ProofConsumerBinding (Statement : Type) where
  consumer : ProfileContract
  request : SourceIndex
  logicalFoundation : SourceIndex
  answerSlot : SourceIndex
  target : Statement
  deriving DecidableEq

structure CheckedProofConsumer {Statement : Type} (denote : Statement → Prop)
    (contract : ProfileContract) (expected : ProofConsumerBinding Statement) : Type where
  consumer_exact : expected.consumer = contract
  checked : denote expected.target

/-- Use a checked proof only for the exact independently selected binding of an admitted consumer. -/
def ProfileAdmission.bindProofConsumer {Statement : Type} [DecidableEq Statement]
    {authenticated : ProfileApproval → Prop} {verifier application approval}
    (_admitted : ProfileAdmission authenticated verifier application approval)
    (denote : Statement → Prop) (expected supplied : ProofConsumerBinding Statement)
    (proof : denote supplied.target) : Option (CheckedProofConsumer denote application.contract expected) :=
  if exactBinding : expected.consumer = application.contract ∧ supplied = expected then
    some ⟨exactBinding.1, by simpa only [exactBinding.2] using proof⟩
  else none

theorem ProfileAdmission.bindProofConsumer_accepts {Statement : Type} [DecidableEq Statement]
    {authenticated : ProfileApproval → Prop} {verifier application approval}
    (admitted : ProfileAdmission authenticated verifier application approval)
    (denote : Statement → Prop) (expected supplied : ProofConsumerBinding Statement)
    (proof : denote supplied.target) :
    (admitted.bindProofConsumer denote expected supplied proof).isSome = true ↔
      expected.consumer = application.contract ∧ supplied = expected := by
  unfold bindProofConsumer
  split <;> simp_all

/-- A successful binding identifies every original consumer field and
provides the proof of the exact independently selected target. -/
theorem ProfileAdmission.bindProofConsumer_exact {Statement : Type} [DecidableEq Statement]
    {authenticated : ProfileApproval → Prop} {verifier application approval}
    (admitted : ProfileAdmission authenticated verifier application approval)
    (denote : Statement → Prop) (expected supplied : ProofConsumerBinding Statement)
    (proof : denote supplied.target)
    {checked : CheckedProofConsumer denote application.contract expected}
    (accepted : admitted.bindProofConsumer denote expected supplied proof = some checked) :
    supplied.consumer = application.contract ∧
      supplied.request = expected.request ∧
      supplied.logicalFoundation = expected.logicalFoundation ∧
      supplied.answerSlot = expected.answerSlot ∧
      supplied.target = expected.target ∧ denote expected.target := by
  have present : (admitted.bindProofConsumer denote expected supplied proof).isSome = true := by
    simp [accepted]
  obtain ⟨consumer, same⟩ := (admitted.bindProofConsumer_accepts denote expected supplied proof).mp present
  subst supplied
  exact ⟨consumer, rfl, rfl, rfl, rfl, checked.checked⟩

inductive PilotMethodFamily where
  | freeSurfaceConservation | hydrology | biogeochemistry | multiphaseFlow
  | reactiveTransport | mechanicsFractureExcavation | basinEvolution | geophysical
  | learnedModel | combustionFront | spotting | speciesToxinEcology
  | morphodynamics | networkEvolution | petroleumGeneration | petroleumMigration
  | petroleumFormation | stratigraphicChronology | climateEnergyBalance
  deriving DecidableEq

/-- The approved regime, domain, closures and assumptions are original-source identities. -/
structure PilotMethodScope where
  family : PilotMethodFamily
  regime : SourceIndex
  domain : SourceIndex
  closures : List SourceIndex
  assumptions : List SourceIndex
  deriving DecidableEq

structure PilotMethodTarget (Statement : Type) where
  scope : PilotMethodScope
  claim : Statement
  deriving DecidableEq

def PilotMethodTarget.satisfies {Statement : Type} (applicable : PilotMethodTarget Statement → Prop)
    (obligation : PilotMethodTarget Statement → Prop) (target : PilotMethodTarget Statement) : Prop :=
  applicable target ∧ obligation target

structure CheckedPilotMethod {Statement : Type}
    (applicable obligation : PilotMethodTarget Statement → Prop)
    (isCurrent : ProfileContract → PilotMethodScope → Bool)
    (contract : ProfileContract) (expected : ProofConsumerBinding (PilotMethodTarget Statement)) : Type where
  proof : CheckedProofConsumer (PilotMethodTarget.satisfies applicable obligation) contract expected
  current : isCurrent contract expected.target.scope = true

/-- Check exactly one selected regime and consume both its applicability proof and method proof.
Current authorization comes from the host for the exact profile and method scope. -/
def ProfileAdmission.admitPilotMethod {Statement : Type} [DecidableEq Statement]
    {authenticated : ProfileApproval → Prop} {verifier application approval}
    (admitted : ProfileAdmission authenticated verifier application approval)
    (applicable obligation : PilotMethodTarget Statement → Prop)
    (isCurrent : ProfileContract → PilotMethodScope → Bool)
    (expected supplied : ProofConsumerBinding (PilotMethodTarget Statement))
    (proof : PilotMethodTarget.satisfies applicable obligation supplied.target) :
    Option (CheckedPilotMethod applicable obligation isCurrent application.contract expected) :=
  if current : isCurrent application.contract expected.target.scope = true then
    (admitted.bindProofConsumer (PilotMethodTarget.satisfies applicable obligation) expected supplied proof).map
      fun checked => ⟨checked, current⟩
  else none

theorem ProfileAdmission.admitPilotMethod_accepts {Statement : Type} [DecidableEq Statement]
    {authenticated : ProfileApproval → Prop} {verifier application approval}
    (admitted : ProfileAdmission authenticated verifier application approval)
    (applicable obligation : PilotMethodTarget Statement → Prop)
    (isCurrent : ProfileContract → PilotMethodScope → Bool)
    (expected supplied : ProofConsumerBinding (PilotMethodTarget Statement))
    (proof : PilotMethodTarget.satisfies applicable obligation supplied.target) :
    (admitted.admitPilotMethod applicable obligation isCurrent expected supplied proof).isSome = true ↔
      isCurrent application.contract expected.target.scope = true ∧
        expected.consumer = application.contract ∧ supplied = expected := by
  unfold admitPilotMethod
  by_cases current : isCurrent application.contract expected.target.scope = true
  · simp [current, bindProofConsumer_accepts]
  · simp [current]

/-- Extract the exact selected binding, current authority and both checked
obligations from an admitted pilot method. -/
theorem ProfileAdmission.admitPilotMethod_exact {Statement : Type} [DecidableEq Statement]
    {authenticated : ProfileApproval → Prop} {verifier application approval}
    (admitted : ProfileAdmission authenticated verifier application approval)
    (applicable obligation : PilotMethodTarget Statement → Prop)
    (isCurrent : ProfileContract → PilotMethodScope → Bool)
    (expected supplied : ProofConsumerBinding (PilotMethodTarget Statement))
    (proof : PilotMethodTarget.satisfies applicable obligation supplied.target)
    {checked : CheckedPilotMethod applicable obligation isCurrent application.contract expected}
    (accepted : admitted.admitPilotMethod applicable obligation isCurrent expected supplied proof =
      some checked) :
    isCurrent application.contract expected.target.scope = true ∧
      expected.consumer = application.contract ∧ supplied = expected ∧
      applicable expected.target ∧ obligation expected.target := by
  have present : (admitted.admitPilotMethod applicable obligation isCurrent expected supplied proof).isSome =
      true := by simp [accepted]
  obtain ⟨current, profile, binding⟩ :=
    (admitted.admitPilotMethod_accepts applicable obligation isCurrent expected supplied proof).mp present
  exact ⟨current, profile, binding, checked.proof.checked⟩

inductive MilestoneRole where
  | forecastIssue | inputAvailability | targetAvailability | ignition | assayAvailability
  deriving DecidableEq

/-- A supplied forward clock provides the meaning of each original rational coordinate. -/
structure ClockedMilestone (role : MilestoneRole) where
  source : SourceIndex
  clock : SourceIndex
  coordinate : ℚ
  deriving DecidableEq

def ForecastChronologyAdmissible (issue : ClockedMilestone .forecastIssue)
    (input : ClockedMilestone .inputAvailability) (target : ClockedMilestone .targetAvailability) : Prop :=
  issue.clock = input.clock ∧ issue.clock = target.clock ∧
    input.coordinate ≤ issue.coordinate ∧ issue.coordinate < target.coordinate

instance (issue : ClockedMilestone .forecastIssue)
    (input : ClockedMilestone .inputAvailability) (target : ClockedMilestone .targetAvailability) :
    Decidable (ForecastChronologyAdmissible issue input target) := by
  unfold ForecastChronologyAdmissible
  infer_instance

structure ForecastChronology where
  issue : ClockedMilestone .forecastIssue
  input : ClockedMilestone .inputAvailability
  target : ClockedMilestone .targetAvailability
  admitted : ForecastChronologyAdmissible issue input target

/-- Admit the three original milestones by their exact common clock and availability order. -/
def ForecastChronology.check (issue : ClockedMilestone .forecastIssue)
    (input : ClockedMilestone .inputAvailability) (target : ClockedMilestone .targetAvailability) :
    Option ForecastChronology :=
  if admitted : ForecastChronologyAdmissible issue input target then
    some ⟨issue, input, target, admitted⟩
  else none

theorem ForecastChronology.check_accepts {issue input target} :
    (check issue input target).isSome = true ↔ ForecastChronologyAdmissible issue input target := by
  unfold check
  split <;> simp_all

theorem ForecastChronology.check_source {issue input target result}
    (accepted : check issue input target = some result) :
    result.issue = issue ∧ result.input = input ∧ result.target = target ∧
      issue.clock = input.clock ∧ issue.clock = target.clock ∧
      input.coordinate ≤ issue.coordinate ∧ issue.coordinate < target.coordinate ∧
      input.coordinate < target.coordinate := by
  unfold check at accepted
  split at accepted
  · rename_i admitted
    cases accepted
    exact ⟨rfl, rfl, rfl, admitted.1, admitted.2.1, admitted.2.2.1,
      admitted.2.2.2, lt_of_le_of_lt admitted.2.2.1 admitted.2.2.2⟩
  · contradiction

structure ForecastRoster where
  issue : ClockedMilestone .forecastIssue
  inputs : List (ClockedMilestone .inputAvailability)
  target : ClockedMilestone .targetAvailability
  commonClock : issue.clock = target.clock
  issuedBeforeTarget : issue.coordinate < target.coordinate
  available : ∀ input ∈ inputs, ForecastChronologyAdmissible issue input target

/-- Retain the supplied order and check each input against one issue and target. -/
def ForecastRoster.check (issue : ClockedMilestone .forecastIssue)
    (inputs : List (ClockedMilestone .inputAvailability)) (target : ClockedMilestone .targetAvailability) :
    Option ForecastRoster :=
  if common : issue.clock = target.clock ∧ issue.coordinate < target.coordinate then
    if allAvailable : inputs.all (fun input => (ForecastChronology.check issue input target).isSome) then
      some ⟨issue, inputs, target, common.1, common.2, fun input member =>
        ForecastChronology.check_accepts.mp (List.all_eq_true.mp allAvailable input member)⟩
    else none
  else none

theorem ForecastRoster.check_accepts {issue inputs target} :
    (check issue inputs target).isSome = true ↔
      issue.clock = target.clock ∧ issue.coordinate < target.coordinate ∧
        ∀ input ∈ inputs, ForecastChronologyAdmissible issue input target := by
  constructor
  · intro accepted
    unfold check at accepted
    split at accepted
    · rename_i common
      split at accepted
      · rename_i available
        exact ⟨common.1, common.2, fun input member =>
          ForecastChronology.check_accepts.mp (List.all_eq_true.mp available input member)⟩
      · contradiction
    · contradiction
  · rintro ⟨clock, issueTime, available⟩
    have common := And.intro clock issueTime
    have allAvailable := List.all_eq_true.mpr (fun input member =>
      ForecastChronology.check_accepts.mpr (available input member))
    simp [check, common, allAvailable]

theorem ForecastRoster.check_source {issue inputs target result}
    (accepted : check issue inputs target = some result) :
    result.issue = issue ∧ result.inputs = inputs ∧ result.target = target ∧
      ∀ input ∈ inputs, input.clock = target.clock ∧ input.coordinate < target.coordinate := by
  unfold check at accepted
  split at accepted
  · rename_i common
    split at accepted
    · rename_i available
      cases accepted
      refine ⟨rfl, rfl, rfl, fun input member => ?_⟩
      have ready := ForecastChronology.check_accepts.mp (List.all_eq_true.mp available input member)
      exact ⟨ready.1.symm.trans common.1, lt_of_le_of_lt ready.2.2.1 common.2⟩
    · contradiction
  · contradiction

inductive PilotProcess where
  | stratigraphicHistory | floodInundation | carbonCycle | oilExtraction | mineralExtraction
  | wildfire | harmfulAlgalBloom | riverFormation | reservoirFormation
  | fixedChannelRouting | productionHistoryMatching
  deriving DecidableEq

inductive PilotUsePurpose where
  | reconstruction (archive : SourceIndex)
  | forecast (issue : SourceIndex) (inputs : List SourceIndex) (availability : SourceIndex)
  | counterfactual (intervention design : SourceIndex)
  | resourceEstimate (inventory constraints : SourceIndex)
  | operationalDecision (rule review : SourceIndex)
  deriving DecidableEq

/-- The independently selected use preserves the method, authority, and exact scientific premises. -/
structure PilotUseScope where
  request : SourceIndex
  process : PilotProcess
  purpose : PilotUsePurpose
  method : PilotMethodScope
  science : ScientificTransportScope
  bounds : ScientificTransportBounds
  horizon : SourceIndex
  target : SourceIndex
  endpoint : SourceIndex
  deriving DecidableEq

structure PilotForecastTiming where
  issue : ClockedMilestone .forecastIssue
  inputs : List (ClockedMilestone .inputAvailability)
  target : ClockedMilestone .targetAvailability

structure PilotUseEvidence where
  scope : PilotUseScope
  endpoint : SourceIndex
  forecast : Option PilotForecastTiming

def PilotUsePurpose.TimingAdmissible (purpose : PilotUsePurpose) (forecast : Option PilotForecastTiming) : Prop :=
  match purpose with
  | .forecast issue inputs availability =>
    match forecast with
    | none => False
    | some timing => timing.issue.source = issue ∧ timing.inputs.map (·.source) = inputs ∧
      timing.target.source = availability ∧ timing.inputs ≠ [] ∧
      (ForecastRoster.check timing.issue timing.inputs timing.target).isSome = true
  | _ => forecast.isNone = true

instance (purpose : PilotUsePurpose) (forecast : Option PilotForecastTiming) :
    Decidable (purpose.TimingAdmissible forecast) := by
  cases purpose <;> cases forecast <;> unfold PilotUsePurpose.TimingAdmissible <;> infer_instance

inductive PilotTargetClaim where
  | identifiedPoint (value : ℚ)
  | identifiedSet (values : List ℚ)

/-- Verify the selected use and actual model support while keeping physical authority conditional. -/
def PilotUseScope.Supports {World : Type*} (selected : PilotUseScope) (evidence : PilotUseEvidence)
    (target : FiniteTarget World ℚ) (claim : PilotTargetClaim) : Prop :=
  evidence.scope = selected ∧ evidence.endpoint = selected.endpoint ∧ target.source = selected.target ∧
  selected.endpoint.digest ∉ selected.method.assumptions.map (·.digest) ∧
  selected.science.authority.Valid ∧ selected.science.authority.unconditionalPhysical = false ∧
  selected.bounds.Conservative selected.bounds selected.bounds ∧
  selected.purpose.TimingAdmissible evidence.forecast ∧ target.admittedStates ≠ [] ∧
  match claim with
  | .identifiedPoint value => value ∈ target.values ∧ target.values.all (fun other => decide (other = value)) = true
  | .identifiedSet values => values.all (fun value => decide (value ∈ target.values)) = true ∧
    target.values.all (fun value => decide (value ∈ values)) = true

instance {World : Type*} [DecidableEq World] (selected : PilotUseScope) (evidence : PilotUseEvidence)
    (target : FiniteTarget World ℚ) (claim : PilotTargetClaim) :
    Decidable (selected.Supports evidence target claim) := by
  unfold PilotUseScope.Supports
  cases claim <;> infer_instance

def PilotUseScope.check {World : Type*} [DecidableEq World] (selected : PilotUseScope)
    (evidence : PilotUseEvidence) (target : FiniteTarget World ℚ) (claim : PilotTargetClaim) : Bool :=
  decide (selected.Supports evidence target claim)

theorem PilotUseScope.check_accepts {World : Type*} [DecidableEq World] {selected : PilotUseScope}
    {evidence : PilotUseEvidence} {target : FiniteTarget World ℚ} {claim : PilotTargetClaim} :
    selected.check evidence target claim = true ↔ selected.Supports evidence target claim := by
  simp [check]

theorem PilotUseScope.check_preserves_scope {World : Type*} [DecidableEq World] {selected : PilotUseScope}
    {evidence : PilotUseEvidence} {target : FiniteTarget World ℚ} {claim : PilotTargetClaim}
    (accepted : selected.check evidence target claim = true) :
    evidence.scope = selected ∧ evidence.endpoint = selected.endpoint ∧ target.source = selected.target ∧
    selected.science.authority.Valid ∧ selected.science.authority.unconditionalPhysical = false := by
  obtain ⟨scope, endpoint, originalTarget, _, authority, conditional, _⟩ := check_accepts.mp accepted
  exact ⟨scope, endpoint, originalTarget, authority, conditional⟩

theorem PilotUseScope.check_identified_set {World : Type*} [DecidableEq World] {selected : PilotUseScope}
    {evidence : PilotUseEvidence} {target : FiniteTarget World ℚ} {values : List ℚ}
    (accepted : selected.check evidence target (.identifiedSet values) = true) :
    target.admittedStates ≠ [] ∧ ∀ value, value ∈ values ↔
      ∃ world ∈ target.admittedStates, target.output world = value := by
  obtain ⟨_, _, _, _, _, _, _, _, nonempty, included, covered⟩ := check_accepts.mp accepted
  refine ⟨nonempty, fun value => ⟨?_, ?_⟩⟩
  · exact fun member => FiniteTarget.mem_values_iff.mp
      (of_decide_eq_true (List.all_eq_true.mp included value member))
  · exact fun witness => of_decide_eq_true (List.all_eq_true.mp covered value (FiniteTarget.mem_values_iff.mpr witness))

theorem PilotUseScope.check_identified_point {World : Type*} [DecidableEq World] {selected : PilotUseScope}
    {evidence : PilotUseEvidence} {target : FiniteTarget World ℚ} {value : ℚ}
    (accepted : selected.check evidence target (.identifiedPoint value) = true) :
    (∃ world ∈ target.admittedStates, target.output world = value) ∧
      ∀ world ∈ target.admittedStates, target.output world = value := by
  obtain ⟨_, _, _, _, _, _, _, _, _, member, same⟩ := check_accepts.mp accepted
  exact ⟨FiniteTarget.mem_values_iff.mp member, fun world retained =>
    of_decide_eq_true (List.all_eq_true.mp same (target.output world)
      (FiniteTarget.mem_values_iff.mpr ⟨world, retained, rfl⟩))⟩

theorem PilotUseScope.check_forecast_timing {World : Type*} [DecidableEq World] {selected : PilotUseScope}
    {evidence : PilotUseEvidence} {target : FiniteTarget World ℚ} {claim : PilotTargetClaim}
    {issue availability : SourceIndex} {inputs : List SourceIndex}
    (accepted : selected.check evidence target claim = true)
    (purpose : selected.purpose = .forecast issue inputs availability) :
    ∃ timing, evidence.forecast = some timing ∧ timing.issue.source = issue ∧
      timing.inputs.map (·.source) = inputs ∧ timing.target.source = availability ∧ timing.inputs ≠ [] ∧
      timing.issue.clock = timing.target.clock ∧ timing.issue.coordinate < timing.target.coordinate ∧
      ∀ input ∈ timing.inputs, ForecastChronologyAdmissible timing.issue input timing.target := by
  obtain ⟨_, _, _, _, _, _, _, timing, _⟩ := check_accepts.mp accepted
  cases witnessed : evidence.forecast with
  | none => simp [PilotUsePurpose.TimingAdmissible, purpose, witnessed] at timing
  | some original =>
    unfold PilotUsePurpose.TimingAdmissible at timing
    rw [purpose, witnessed] at timing
    obtain ⟨exactIssue, exactInputs, exactTarget, nonempty, valid⟩ := timing
    exact ⟨original, rfl, exactIssue, exactInputs, exactTarget, nonempty, ForecastRoster.check_accepts.mp valid⟩

structure IdentifiedSet (Value : Type*) where
  values : Value → Prop
  nonempty : ∃ value, values value

inductive Identification (Value : Type*) where
  | unresolved
  | partiallyIdentified (set : IdentifiedSet Value)
  | point (value : Value) (theoremWarrant : String)

/-- Interpret an identification conclusion against the values realized by its declared models. -/
def Identification.Valid {Value : Type*} (conclusion : Identification Value)
    (supported : Value → Prop) : Prop :=
  match conclusion with
  | .unresolved => True
  | .partiallyIdentified set => ∀ value, set.values value ↔ supported value
  | .point value _ => supported value ∧ ∀ other, supported other → other = value

theorem Identification.point_valid_iff {Value : Type*} {supported : Value → Prop}
    {value : Value} {theoremWarrant : String} :
    (Identification.point value theoremWarrant).Valid supported ↔
      supported value ∧ (∀ other, supported other → other = value) :=
  Iff.rfl

/-- Distinct supported values require an exact set conclusion or an unresolved result. -/
theorem Identification.nonunique_requires_set_or_unresolved {Value : Type*}
    {conclusion : Identification Value} {supported : Value → Prop} {first second : Value}
    (valid : conclusion.Valid supported) (firstSupported : supported first)
    (secondSupported : supported second) (distinct : first ≠ second) :
    conclusion = .unresolved ∨ ∃ set : IdentifiedSet Value, conclusion = .partiallyIdentified set := by
  cases conclusion with
  | unresolved => exact Or.inl rfl
  | partiallyIdentified set => exact Or.inr ⟨set, rfl⟩
  | point value theoremWarrant =>
    have unique := (Identification.point_valid_iff.mp valid).2
    exact False.elim (distinct ((unique first firstSupported).trans (unique second secondSupported).symm))

structure ObservationalCausalPoint (Value : Type*) where
  identification : Identification Value
  interventionWarrant : String
  designWarrant : String
  point : ∃ value theoremWarrant, identification = .point value theoremWarrant

/-- A causal point record carries a point-shaped conclusion. `Identification.Valid` relates
that conclusion to the supported values. -/
theorem causal_point_is_identified {Value : Type*} (causal : ObservationalCausalPoint Value) :
    ∃ value theoremWarrant, causal.identification = .point value theoremWarrant :=
  causal.point

#print axioms empirical_cut_cannot_create_mathematical_authority
#print axioms AuthorityOperation.check_accepts
#print axioms AuthorityOperation.Admissible.retains_empirical_premise
#print axioms AuthorityOperation.path_preserves_receipt
#print axioms AuthorityOperation.path_retains_empirical_scope
#print axioms ScientificTransportReceipt.check_accepts
#print axioms ScientificTransportReceipt.check_preserves_claim
#print axioms FiniteTarget.mem_admittedStates_iff
#print axioms FiniteTarget.mem_values_iff
#print axioms FiniteTargetMap.check_accepts
#print axioms FiniteTargetMap.check_member_and_image
#print axioms FiniteTargetMap.check_invariant
#print axioms ResearchRewardPolicy.score_supported
#print axioms ResearchRewardPolicy.nonunique_refuses_point
#print axioms ResearchRewardPolicy.full_range_refused
#print axioms ResearchCredit.abstentions_fail_informative_quota
#print axioms ResearchMeasurementEvidence.credit_requires_selection
#print axioms HistoricalWorldClass.check_accepts
#print axioms HistoricalWorldClass.check_identified_set
#print axioms HistoricalWorldClass.check_preferred_excludes_rival
#print axioms HistoricalWorldClass.check_intervention_effect
#print axioms profileOrigin_preserves_admission
#print axioms ProfileAdmission.check_accepts
#print axioms ProfileAdmission.check_preserves_origin
#print axioms ProfileAdmission.bindProofConsumer_accepts
#print axioms ProfileAdmission.bindProofConsumer_exact
#print axioms ProfileAdmission.admitPilotMethod_accepts
#print axioms ProfileAdmission.admitPilotMethod_exact
#print axioms Identification.point_valid_iff
#print axioms Identification.nonunique_requires_set_or_unresolved
#print axioms causal_point_is_identified
#print axioms ForecastChronology.check_accepts
#print axioms ForecastChronology.check_source
#print axioms ForecastRoster.check_accepts
#print axioms ForecastRoster.check_source
#print axioms PilotUseScope.check_accepts
#print axioms PilotUseScope.check_preserves_scope
#print axioms PilotUseScope.check_identified_set
#print axioms PilotUseScope.check_identified_point
#print axioms PilotUseScope.check_forecast_timing

end GeoLean.General
