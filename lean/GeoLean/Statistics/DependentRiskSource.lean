import GeoLean.General.ScientificTypes
import GeoLean.Statistics.Risk

/-! Source-indexed risk accounting for reused events on one joint law. -/
namespace GeoLean.Statistics.DependentRiskSource

open GeoLean.General (SourceIndex)
open MeasureTheory

structure Marginal where
  event : SourceIndex
  warrant : SourceIndex
  risk : ℚ
  deriving DecidableEq

structure Declaration where
  law : SourceIndex
  uses : List SourceIndex
  marginals : List Marginal
  maximumRisk : ℚ
  deriving DecidableEq

def Declaration.events (declared : Declaration) : List SourceIndex := declared.marginals.map Marginal.event

def Declaration.total (declared : Declaration) : ℚ := (declared.marginals.map Marginal.risk).sum

def Declaration.Valid (declared : Declaration) : Prop :=
  declared.uses ≠ [] ∧ declared.events.Nodup ∧
    (∀ event ∈ declared.uses, event ∈ declared.events) ∧
    (∀ event ∈ declared.events, event ∈ declared.uses) ∧
    (∀ entry ∈ declared.marginals, 0 ≤ entry.risk ∧ entry.risk ≤ 1) ∧
    declared.total ≤ declared.maximumRisk ∧ declared.maximumRisk ≤ 1

instance (declared : Declaration) : Decidable declared.Valid := by
  unfold Declaration.Valid
  infer_instance

def eventUnion {Ω : Type*} (resolve : SourceIndex → Set Ω) (originals : List SourceIndex) : Set Ω :=
  {ω | ∃ event ∈ originals, ω ∈ resolve event}

theorem eventUnion_cons {Ω : Type*} (resolve : SourceIndex → Set Ω) (event : SourceIndex)
    (rest : List SourceIndex) : eventUnion resolve (event :: rest) = resolve event ∪ eventUnion resolve rest := by
  ext ω
  constructor
  · rintro ⟨original, present, bad⟩
    rcases List.mem_cons.mp present with rfl | member
    · exact Or.inl bad
    · exact Or.inr ⟨original, member, bad⟩
  · rintro (bad | ⟨original, member, bad⟩)
    · exact ⟨event, List.mem_cons_self, bad⟩
    · exact ⟨original, List.mem_cons_of_mem _ member, bad⟩

theorem Declaration.same_events {Ω : Type*} {declared : Declaration} (valid : declared.Valid)
    (resolve : SourceIndex → Set Ω) : eventUnion resolve declared.uses = eventUnion resolve declared.events := by
  ext ω
  constructor
  · rintro ⟨event, used, bad⟩
    exact ⟨event, valid.2.2.1 event used, bad⟩
  · rintro ⟨event, charged, bad⟩
    exact ⟨event, valid.2.2.2.1 event charged, bad⟩

private theorem sum_bounds {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω)
    [IsProbabilityMeasure law] (resolve : SourceIndex → Set Ω) (marginals : List Marginal)
    (proof : ∀ entry ∈ marginals, Risk.Bound law (resolve entry.event) (entry.risk : ℝ)) :
    law.real (eventUnion resolve (marginals.map Marginal.event)) ≤
      ((marginals.map Marginal.risk).sum : ℚ) := by
  induction marginals with
  | nil => simp [eventUnion]
  | cons entry rest remaining =>
    rw [List.map_cons, eventUnion_cons, List.map_cons, List.sum_cons, Rat.cast_add]
    have first := (proof entry List.mem_cons_self).bound
    have other := remaining (fun item present => proof item (List.mem_cons_of_mem _ present))
    exact (measureReal_union_le _ _).trans (add_le_add first other)

/-- Every marginal proof refers to the same measure and its exact original event. -/
structure Interpretation {Ω : Type*} [MeasurableSpace Ω] (declared : Declaration) where
  lawOriginal : SourceIndex
  exact_law : lawOriginal = declared.law
  law : Measure Ω
  probability : IsProbabilityMeasure law
  event : SourceIndex → Set Ω
  measurable_events : ∀ original ∈ declared.uses, MeasurableSet (event original)
  marginals : ∀ entry ∈ declared.marginals, Risk.Bound law (event entry.event) (entry.risk : ℝ)

theorem Declaration.dependent_union {Ω : Type*} [MeasurableSpace Ω] {declared : Declaration}
    (valid : declared.Valid) (interpretation : Interpretation (Ω := Ω) declared) :
    Risk.Bound interpretation.law (eventUnion interpretation.event declared.uses) (declared.total : ℝ) := by
  letI := interpretation.probability
  rw [declared.same_events valid interpretation.event]
  exact ⟨sum_bounds _ _ _ interpretation.marginals⟩

theorem Declaration.charged_once {declared : Declaration} (valid : declared.Valid) :
    declared.events.Nodup ∧ ∀ event ∈ declared.uses, event ∈ declared.events :=
  ⟨valid.2.1, valid.2.2.1⟩

#print axioms eventUnion_cons
#print axioms Declaration.same_events
#print axioms Declaration.dependent_union
#print axioms Declaration.charged_once

end GeoLean.Statistics.DependentRiskSource
