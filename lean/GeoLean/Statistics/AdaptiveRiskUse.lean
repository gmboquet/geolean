import GeoLean.Statistics.DependentRiskSource
import Mathlib.Data.List.Nodup

/-! Preregistered data roles, temporal authority and unique risk assignments. -/
namespace GeoLean.Statistics.AdaptiveRiskUse

open GeoLean.General (SourceIndex)

structure Partition where
  development : List SourceIndex
  protectedInputs : List SourceIndex
  deriving DecidableEq

def Partition.Valid (partition : Partition) : Prop :=
  partition.protectedInputs ≠ [] ∧ (partition.development ++ partition.protectedInputs).Nodup

instance (partition : Partition) : Decidable partition.Valid := by
  unfold Partition.Valid
  infer_instance

inductive Method where
  | fixed (count : ℕ) (protocol : SourceIndex)
  | registeredStop (filtration stopRule : SourceIndex)
  | importance (count : ℕ) (targetLaw proposalLaw support secondMoment : SourceIndex)
  deriving DecidableEq

def Method.ValidFor : Method → List SourceIndex → Prop
  | .fixed count _, inputs | .importance count _ _ _ _, inputs => inputs.length = count
  | .registeredStop _ _, _ => True

instance (method : Method) (inputs : List SourceIndex) : Decidable (method.ValidFor inputs) := by
  cases method <;> unfold Method.ValidFor <;> infer_instance

structure Use where
  attempt : SourceIndex
  inputs : List SourceIndex
  event : SourceIndex
  warrant : SourceIndex
  method : Method
  deriving DecidableEq

def Use.ValidFor (use : Use) (roles : Partition) : Prop :=
  use.inputs ≠ [] ∧ use.inputs.Nodup ∧
    (∀ input ∈ use.inputs, input ∈ roles.protectedInputs) ∧ use.method.ValidFor use.inputs

instance (use : Use) (roles : Partition) : Decidable (use.ValidFor roles) := by
  unfold Use.ValidFor
  infer_instance

structure Ticket where
  marginal : DependentRiskSource.Marginal
  method : Method
  deriving DecidableEq

def Use.Matches (use : Use) (ticket : Ticket) : Prop :=
  use.event = ticket.marginal.event ∧ use.warrant = ticket.marginal.warrant ∧ use.method = ticket.method

instance (use : Use) (ticket : Ticket) : Decidable (use.Matches ticket) := by
  unfold Use.Matches
  infer_instance

structure Declaration where
  law : SourceIndex
  protocol : SourceIndex
  roles : Partition
  uses : List Use
  tickets : List Ticket
  maximumRisk : ℚ
  deriving DecidableEq

def Declaration.riskPlan (selected : Declaration) : DependentRiskSource.Declaration :=
  ⟨selected.law, selected.uses.map Use.event, selected.tickets.map Ticket.marginal, selected.maximumRisk⟩

def Declaration.Valid (selected : Declaration) : Prop :=
  selected.roles.Valid ∧ (selected.uses.map Use.attempt).Nodup ∧
    (∀ use ∈ selected.uses, use.ValidFor selected.roles) ∧
    (∀ use ∈ selected.uses, ∃ ticket ∈ selected.tickets, use.Matches ticket) ∧ selected.riskPlan.Valid

instance (selected : Declaration) : Decidable selected.Valid := by
  unfold Declaration.Valid
  infer_instance

theorem Declaration.protected_use_disjoint {selected : Declaration} (valid : selected.Valid)
    {use : Use} (enrolled : use ∈ selected.uses) : use.inputs.Disjoint selected.roles.development := by
  intro input used training
  have reserved := (valid.2.2.1 use enrolled).2.2.1 input used
  exact (List.disjoint_of_nodup_append valid.1.2) training reserved

theorem Declaration.exact_ticket {selected : Declaration} (valid : selected.Valid)
    {use : Use} (enrolled : use ∈ selected.uses) :
    ∃! ticket, ticket ∈ selected.tickets ∧ use.Matches ticket := by
  obtain ⟨ticket, present, exactMatch⟩ := valid.2.2.2.1 use enrolled
  refine ⟨ticket, ⟨present, exactMatch⟩, ?_⟩
  intro alternate accepted
  have uniqueEvent : (selected.tickets.map (fun ticket => ticket.marginal.event)).Nodup := by
    simpa only [Declaration.riskPlan, DependentRiskSource.Declaration.events, List.map_map, Function.comp_def]
      using valid.2.2.2.2.2.1
  exact List.inj_on_of_nodup_map uniqueEvent accepted.1 present (accepted.2.1.symm.trans exactMatch.1)

#print axioms Declaration.protected_use_disjoint
#print axioms Declaration.exact_ticket

end GeoLean.Statistics.AdaptiveRiskUse
