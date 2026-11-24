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

/-- A path of admitted operations keeps each empirical premise and its restrictions,
including when an intermediate receipt uses a review or operational authority label. -/
theorem AuthorityOperation.path_retains_empirical_scope {source destination : AuthorityReceipt}
    (path : Relation.ReflTransGen
      (fun previous next => ∃ operation : AuthorityOperation, operation.Admissible previous next)
      source destination)
    (valid : source.Valid) {premise : SourceIndex} (member : premise ∈ source.empiricalPremises) :
    premise ∈ destination.empiricalPremises ∧
      destination.authority ≠ .mathematical ∧ destination.unconditionalPhysical = false := by
  induction path with
  | refl => exact ⟨member, valid.2 (List.ne_nil_of_mem member)⟩
  | tail _ step retained =>
    obtain ⟨_, accepted⟩ := step
    have previous := accepted.retains_empirical_premise retained.1
    exact ⟨previous, accepted.2.1.2 (List.ne_nil_of_mem previous)⟩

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

inductive PilotMethodFamily where
  | freeSurfaceConservation | hydrology | biogeochemistry | multiphaseFlow
  | reactiveTransport | mechanicsFractureExcavation | basinEvolution | geophysical
  | learnedModel | combustionFront | spotting | speciesToxinEcology
  | morphodynamics | networkEvolution | petroleumGeneration | petroleumMigration
  | petroleumFormation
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
#print axioms profileOrigin_preserves_admission
#print axioms ProfileAdmission.check_accepts
#print axioms ProfileAdmission.check_preserves_origin
#print axioms ProfileAdmission.bindProofConsumer_accepts
#print axioms ProfileAdmission.admitPilotMethod_accepts
#print axioms Identification.point_valid_iff
#print axioms Identification.nonunique_requires_set_or_unresolved
#print axioms causal_point_is_identified
#print axioms ForecastChronology.check_accepts
#print axioms ForecastChronology.check_source
#print axioms ForecastRoster.check_accepts
#print axioms ForecastRoster.check_source

end GeoLean.General
