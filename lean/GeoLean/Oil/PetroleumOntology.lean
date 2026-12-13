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

namespace GeoLean.Oil.PetroleumOntology

/-- Subclass-based widening preserves the direct answer set with the
same eligibility predicate. Nothing here implies relevance of the additions. -/
theorem search_extension {E : Type*} (child parent allowed : Set E)
    (h : child ⊆ parent) : child ∩ allowed ⊆ parent ∩ allowed :=
  fun _ hx => ⟨h hx.1, hx.2⟩

/-- A relation describing a shared label cannot identify a unique concept. -/
theorem translation_ambiguity {Term Concept : Type*} (label : Concept → Term)
    {x y : Concept} (diff : x ≠ y) (same : label x = label y)
    (resolve : Term → Concept) : resolve (label x) ≠ x ∨ resolve (label y) ≠ y := by
  by_contra! h
  exact diff (h.1.symm.trans ((congrArg resolve same).trans h.2))

/-- Table 2 and the widening edge impose no well-specific action relation.
Two models agreeing on every recorded edge can give opposite answers. -/
theorem unstated_answer {E : Type*} (edges : E → E → Prop)
    (well action : E) :
    ∃ a b : (E → E → Prop) × (E → E → Prop),
      a.1 = edges ∧ b.1 = edges ∧ a.2 well action ∧ ¬b.2 well action :=
  ⟨(edges, fun _ _ => True), (edges, fun _ _ => False), rfl, rfl, trivial, id⟩

/-- Inclusion-exclusion with an unknown overlap of the two named groups. -/
theorem vocabulary_remainder (both outside : ℕ)
    (inventory : 50000 + 245000 + outside = 300000 + both) :
    outside = 5000 + both := by omega

/-- Figure 9's margins identify a range of joint tables. -/
theorem search_margins (kh ki ph pi : ℕ)
    (knowledge : kh + ki = 1984) (projects : ph + pi = 605)
    (hq : kh + ph = 1565) (institute : ki + pi = 1024) :
    960 ≤ kh ∧ kh ≤ 1565 ∧ 419 ≤ ki ∧ ki ≤ 1024 ∧ kh + ki + ph + pi = 2589 := by
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  linarith only [hq, institute]

/-- Even granting twelve retained relevant results, the additional
relevance labels are needed to control precision. -/
theorem precision_threshold (added : ℕ) (available : added ≤ 2577) :
    12 + added ≤ 2589 ∧
    (9 * 2589 ≤ 10 * (12 + added) ↔ 2319 ≤ added) := by omega

/-- A fixed fifth-place tie block contains t records of which r are
relevant. Any selection of k records must include a relevant record
if the complement is smaller than k. -/
theorem tie_block (t r k selected : ℕ)
    (size : k ≤ t) (enough : t - r < k)
    (misses : k ≤ selected + (t - r)) : 0 < selected ∧ 0 < r := by
  omega

/-- Bounds on paired improvements from two exact marginal percentages
on the same population, stated per hundred. -/
theorem recognition_bounds (both gain loss neither : ℚ)
    (base : both + loss = 70) (model : both + gain = 90)
    (allCases : both + gain + loss + neither = 100)
    (noNeg : 0 ≤ neither) (h : 0 ≤ loss) :
    20 ≤ gain ∧ gain ≤ 30 ∧ loss ≤ 10 ∧ 60 ≤ both ∧ both ≤ 70 := by
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end GeoLean.Oil.PetroleumOntology

namespace GeoLean.Oil.PetroleumOntology

alias kind_of_preserves_inherited_type :=
  GeoLean.Statistics.XiaoLearningChecks.kind_of_preserves_inherited_type

alias petro_part_of_does_not_entail_subclass :=
  GeoLean.Statistics.XiaoLearningDerivations.petro_part_of_does_not_entail_subclass

end GeoLean.Oil.PetroleumOntology
