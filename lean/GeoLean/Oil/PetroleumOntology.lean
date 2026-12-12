import Mathlib.Data.Set.Basic
import Mathlib.Tactic

/-! # Class membership and component relations in a petroleum ontology -/

namespace GeoLean.Statistics.XiaoLearningChecks

/-- Apply the displayed basin-evaluation "kind of" resource-evaluation
example from Table 2 of the Petro-Onto study. Subclass membership is
interpreted as inclusion of the sets of instances. -/
theorem kind_of_preserves_inherited_type {Entity : Type*}
    {basinEvaluation resourceEvaluation evaluation : Set Entity}
    (basinIsResource : basinEvaluation ⊆ resourceEvaluation)
    (resourceIsEvaluation : resourceEvaluation ⊆ evaluation)
    {report : Entity} (classified : report ∈ basinEvaluation) :
    report ∈ resourceEvaluation ∧ report ∈ evaluation :=
  ⟨basinIsResource classified, resourceIsEvaluation (basinIsResource classified)⟩

end GeoLean.Statistics.XiaoLearningChecks

namespace GeoLean.Statistics.XiaoLearningDerivations

/-- Petro-Onto §3, Table 2. Part-of is an associative edge. Even with a
cement instance and a cement-to-material component link, class inclusion
does not follow from those assertions. A two-object interpretation suffices. -/
theorem petro_part_of_does_not_entail_subclass :
    ∃ (cement material : Set Bool) (partOf : Bool → Bool → Prop),
      true ∈ cement ∧ false ∈ material ∧ partOf true false ∧
      (∀ x ∈ cement, ∃ y ∈ material, partOf x y) ∧ ¬ cement ⊆ material := by
  refine ⟨{true}, {false}, fun x y => x = true ∧ y = false, by simp, by simp,
    ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro x hx
    refine ⟨false, by simp, ?_, rfl⟩
    simpa using hx
  · intro inclusion
    have impossible := inclusion (show true ∈ ({true} : Set Bool) by simp)
    simp at impossible

#print axioms petro_part_of_does_not_entail_subclass

end GeoLean.Statistics.XiaoLearningDerivations

namespace GeoLean.Oil.PetroleumOntology

/-- Table 2's hierarchical edges inherit membership along arbitrary
finite chains. Associative edges must be excluded from this closure. -/
theorem hierarchical_membership {C Entity : Type*} (parent : C → C → Prop)
    (members : C → Set Entity) (rule : ∀ a b, parent a b → members a ⊆ members b)
    {a b : C} (path : Relation.ReflTransGen parent a b) :
    members a ⊆ members b := by
  induction path with
  | refl => exact Set.Subset.rfl
  | tail _ edge ih => exact ih.trans (rule _ _ edge)

/-- If sedimentary and hydatogenous rock are aliases at class level,
deduplicated answer sets are invariant under substitution, even with
an additional source filter. A lexical edge alone does not assert this. -/
theorem synonym_query {Entity : Type*} (sedimentary hydatogenous eligible : Set Entity)
    (forward : sedimentary ⊆ hydatogenous) (back : hydatogenous ⊆ sedimentary) :
    sedimentary ∩ eligible = hydatogenous ∩ eligible := by
  rw [Set.Subset.antisymm forward back]

end GeoLean.Oil.PetroleumOntology
