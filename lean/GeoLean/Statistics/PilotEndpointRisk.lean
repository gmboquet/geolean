import GeoLean.Statistics.CheckpointCampaign
import GeoLean.Statistics.JointProxyInference

/-! Prospective whole-block cohorts and separate scientific pilot endpoints. -/
namespace GeoLean.Statistics.PilotEndpointRisk

open GeoLean.General (SourceIndex)
open GeoLean.Scientific.Measures (Ty Value)
open GeoLean.Statistics.JointProxyInference (Band)
open GeoLean.Statistics.CheckpointCampaign (Block Roster)

inductive Domain where
  | flooding
  | carbon
  | operations
  | historical
  | wildfire
  | bloom
  | riverFormation
  | petroleumFormation
  deriving DecidableEq, Repr

inductive Endpoint where
  | hydrologicExtreme
  | closingStock
  | directedFlux
  | operatingRisk
  | historicalPrediction
  | fireOccurrence
  | fireNoEvent
  | fireConditionalSpread
  | bloomSpecies
  | bloomToxin
  | bloomNoEvent
  | riverPathway
  | riverTiming
  | reservoirCharge
  | dryHole
  deriving DecidableEq, Repr

def Domain.required : Domain → List Endpoint
  | .flooding => [.hydrologicExtreme]
  | .carbon => [.closingStock, .directedFlux]
  | .operations => [.operatingRisk]
  | .historical => [.historicalPrediction]
  | .wildfire => [.fireOccurrence, .fireNoEvent, .fireConditionalSpread]
  | .bloom => [.bloomSpecies, .bloomToxin, .bloomNoEvent]
  | .riverFormation => [.riverPathway, .riverTiming]
  | .petroleumFormation => [.reservoirCharge, .dryHole]

structure Regime where
  domain : Domain
  original : SourceIndex
  leadHours : Option ℕ
  deriving DecidableEq

def Regime.Valid (regime : Regime) : Prop :=
  regime.domain = .bloom → regime.leadHours.isSome = true

instance (regime : Regime) : Decidable regime.Valid := by
  unfold Regime.Valid
  infer_instance

inductive Control where
  | event
  | noEvent
  deriving DecidableEq, Repr

def Endpoint.eligibleControl (endpoint : Endpoint) (control : Control) : Bool :=
  match endpoint with
  | .fireConditionalSpread => control == .event
  | .fireNoEvent | .bloomNoEvent => control == .noEvent
  | _ => true

structure HeldOut where
  block : Block
  regime : Regime
  control : Control
  deriving DecidableEq

structure Registration where
  original : SourceIndex
  regime : Regime
  endpoint : Endpoint
  support : List SourceIndex
  deriving DecidableEq

def Registration.key (entry : Registration) : Regime × Endpoint :=
  (entry.regime, entry.endpoint)

structure Cohort where
  original : SourceIndex
  physical : Roster
  regimes : List Regime
  heldOut : List HeldOut
  registrations : List Registration
  deriving DecidableEq

def Cohort.keys (cohort : Cohort) : List (Regime × Endpoint) :=
  cohort.registrations.map Registration.key

def Cohort.validSupport (cohort : Cohort) (entry : Registration) : Prop :=
  entry.support.Nodup ∧ ∀ original ∈ entry.support,
    ∃ block ∈ cohort.heldOut, block.block.original = original ∧ block.regime = entry.regime ∧
      entry.endpoint.eligibleControl block.control = true

instance (cohort : Cohort) (entry : Registration) : Decidable (cohort.validSupport entry) := by
  unfold Cohort.validSupport
  infer_instance

def Cohort.Valid (cohort : Cohort) : Prop :=
  cohort.physical.Valid ∧ cohort.regimes ≠ [] ∧ cohort.regimes.Nodup ∧
    (∀ regime ∈ cohort.regimes, regime.Valid) ∧
    cohort.heldOut.map HeldOut.block = cohort.physical.protectedBlocks ∧
    (∀ block ∈ cohort.heldOut, block.regime ∈ cohort.regimes) ∧
    (cohort.registrations.map Registration.original).Nodup ∧ cohort.keys.Nodup ∧
    (∀ entry ∈ cohort.registrations, entry.regime ∈ cohort.regimes ∧
      entry.endpoint ∈ entry.regime.domain.required ∧ cohort.validSupport entry) ∧
    (∀ regime ∈ cohort.regimes, ∀ endpoint ∈ regime.domain.required, (regime, endpoint) ∈ cohort.keys)

instance (cohort : Cohort) : Decidable cohort.Valid := by
  unfold Cohort.Valid
  infer_instance

theorem Cohort.exact_endpoint_registration {cohort : Cohort} (valid : cohort.Valid)
    {regime : Regime} (registered : regime ∈ cohort.regimes)
    {endpoint : Endpoint} (required : endpoint ∈ regime.domain.required) :
    ∃! entry, entry ∈ cohort.registrations ∧ entry.regime = regime ∧ entry.endpoint = endpoint := by
  have member := valid.2.2.2.2.2.2.2.2.2 regime registered endpoint required
  obtain ⟨entry, present, identity⟩ := List.mem_map.mp member
  refine ⟨entry, ⟨present, (Prod.mk.inj identity).1, (Prod.mk.inj identity).2⟩, ?_⟩
  intro other has
  exact List.inj_on_of_nodup_map valid.2.2.2.2.2.2.2.1 has.1 present (by simp [Registration.key, has.2.1, has.2.2, ← identity])

theorem Cohort.whole_block_eligible_once {cohort : Cohort} (valid : cohort.Valid)
    {entry : Registration} (registered : entry ∈ cohort.registrations)
    {original : SourceIndex} (supported : original ∈ entry.support) :
    entry.support.count original = 1 ∧
      ∃ block ∈ cohort.heldOut, block.block.original = original ∧ block.regime = entry.regime ∧
        entry.endpoint.eligibleControl block.control = true := by
  have eligible := (valid.2.2.2.2.2.2.2.2.1 entry registered).2.2
  exact ⟨List.count_eq_one_of_mem eligible.1 supported, eligible.2 original supported⟩

inductive Direction where
  | atLeast
  | atMost
  deriving DecidableEq, Repr

inductive Stopping where
  | fixed (count : ℕ) (original : SourceIndex)
  | registered (rule : SourceIndex) (timeUniformWarrant : SourceIndex)
  deriving DecidableEq

def Stopping.Retained : Stopping → List SourceIndex → List SourceIndex → Prop
  | .fixed count _, planned, used => count = planned.length ∧ used = planned
  | .registered _ _, planned, used => used <+: planned

instance (stopping : Stopping) (planned used : List SourceIndex) : Decidable (stopping.Retained planned used) := by
  cases stopping <;> unfold Stopping.Retained <;> infer_instance

inductive Authority where
  | frequentist (law procedure warrant : SourceIndex)
  | posterior (law model : SourceIndex)
  | descriptive
  deriving DecidableEq

structure Criterion where
  original : SourceIndex
  registration : Registration
  metric : Ty
  direction : Direction
  threshold : ℚ
  minimumBlocks : ℕ
  powerOriginal : SourceIndex
  frozenAt : ℕ
  stopping : Stopping
  law : SourceIndex
  procedure : SourceIndex
  coverageWarrant : SourceIndex
  deriving DecidableEq

def Criterion.Valid (criterion : Criterion) : Prop :=
  criterion.metric.Valid ∧ 0 < criterion.minimumBlocks

instance (criterion : Criterion) : Decidable criterion.Valid := by
  unfold Criterion.Valid
  infer_instance

def Criterion.target (criterion : Criterion) (value : Value criterion.metric ℝ) : Prop :=
  match criterion.direction with
  | .atLeast => (criterion.threshold : ℝ) ≤ value.value
  | .atMost => value.value ≤ (criterion.threshold : ℝ)

def Criterion.Favorable (criterion : Criterion) (band : Band) : Prop :=
  match criterion.direction with
  | .atLeast => criterion.threshold ≤ band.lower
  | .atMost => band.upper ≤ criterion.threshold

def Criterion.Adverse (criterion : Criterion) (band : Band) : Prop :=
  match criterion.direction with
  | .atLeast => band.upper < criterion.threshold
  | .atMost => criterion.threshold < band.lower

instance (criterion : Criterion) (band : Band) : Decidable (criterion.Favorable band) := by
  unfold Criterion.Favorable
  split <;> infer_instance

instance (criterion : Criterion) (band : Band) : Decidable (criterion.Adverse band) := by
  unfold Criterion.Adverse
  split <;> infer_instance

theorem Criterion.favorable_meets_target (criterion : Criterion) {band : Band}
    {value : Value criterion.metric ℝ} (favorable : criterion.Favorable band)
    (enclosed : band.Contains value.value) : criterion.target value := by
  unfold Criterion.Favorable at favorable
  unfold Criterion.target
  cases ordering : criterion.direction
  · simp only [ordering] at favorable ⊢
    exact (show (criterion.threshold : ℝ) ≤ (band.lower : ℝ) by exact_mod_cast favorable).trans enclosed.1
  · simp only [ordering] at favorable ⊢
    exact enclosed.2.trans (show (band.upper : ℝ) ≤ (criterion.threshold : ℝ) by exact_mod_cast favorable)

structure Observation where
  original : SourceIndex
  criterionOriginal : SourceIndex
  registrationOriginal : SourceIndex
  metric : Ty
  powerOriginal : SourceIndex
  firstExposure : Option ℕ
  observedAt : ℕ
  stopping : Stopping
  observedBlocks : List SourceIndex
  authority : Authority
  estimate : Option Band
  deriving DecidableEq

def Observation.SameScope (observed : Observation) (criterion : Criterion) : Prop :=
  observed.criterionOriginal = criterion.original ∧
    observed.registrationOriginal = criterion.registration.original ∧ observed.metric = criterion.metric

instance (observed : Observation) (criterion : Criterion) : Decidable (observed.SameScope criterion) := by
  unfold Observation.SameScope
  infer_instance

def Observation.Qualifies (observed : Observation) (criterion : Criterion) : Prop :=
  criterion.Valid ∧ observed.powerOriginal = criterion.powerOriginal ∧
    (∃ opened ∈ observed.firstExposure.toList, criterion.frozenAt < opened ∧ opened ≤ observed.observedAt) ∧
    observed.stopping = criterion.stopping ∧ criterion.stopping.Retained criterion.registration.support observed.observedBlocks ∧
    criterion.minimumBlocks ≤ observed.observedBlocks.length ∧
    observed.authority = .frequentist criterion.law criterion.procedure criterion.coverageWarrant

instance (observed : Observation) (criterion : Criterion) : Decidable (observed.Qualifies criterion) := by
  unfold Observation.Qualifies
  infer_instance

inductive Decision where
  | pass
  | adverse
  | unresolved
  deriving DecidableEq, Repr

def assess (criterion : Criterion) (observed : Observation) : Decision :=
  match observed.estimate with
  | none => .unresolved
  | some band =>
    if observed.SameScope criterion ∧ band.Ordered then
      if criterion.Adverse band then .adverse
      else if observed.Qualifies criterion ∧ criterion.Favorable band then .pass else .unresolved
    else .unresolved

theorem assess_pass_evidence {criterion : Criterion} {observed : Observation}
    (passed : assess criterion observed = .pass) :
    observed.SameScope criterion ∧ observed.Qualifies criterion ∧
      ∃ band, observed.estimate = some band ∧ band.Ordered ∧ criterion.Favorable band := by
  cases original : observed.estimate with
  | none => simp [assess, original] at passed
  | some band =>
    unfold assess at passed
    rw [original] at passed
    dsimp only at passed
    split_ifs at passed with scope adverse approved
    exact ⟨scope.1, approved.1, band, rfl, scope.2, approved.2⟩

theorem assess_pass_threshold {criterion : Criterion} {observed : Observation}
    (passed : assess criterion observed = .pass) {band : Band} (original : observed.estimate = some band)
    {signal : Value criterion.metric ℝ} (enclosed : band.Contains signal.value) : criterion.target signal := by
  obtain ⟨_, _, accepted, exact_band, _, favorable⟩ := assess_pass_evidence passed
  have same : accepted = band := Option.some.inj (exact_band.symm.trans original)
  exact criterion.favorable_meets_target (same ▸ favorable) enclosed

theorem assess_nonqualifying_cannot_pass {criterion : Criterion} {observed : Observation}
    (insufficient : ¬ observed.Qualifies criterion) : assess criterion observed ≠ .pass :=
  fun passed => insufficient (assess_pass_evidence passed).2.1

#print axioms Cohort.exact_endpoint_registration
#print axioms Cohort.whole_block_eligible_once
#print axioms Criterion.favorable_meets_target
#print axioms assess_pass_evidence
#print axioms assess_pass_threshold
#print axioms assess_nonqualifying_cannot_pass

end GeoLean.Statistics.PilotEndpointRisk
