import GeoLean.Statistics.CheckpointCampaign

/-! Prospective whole-block cohorts and separate scientific pilot endpoints. -/
namespace GeoLean.Statistics.PilotEndpointRisk

open GeoLean.General (SourceIndex)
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

#print axioms Cohort.exact_endpoint_registration
#print axioms Cohort.whole_block_eligible_once

end GeoLean.Statistics.PilotEndpointRisk
