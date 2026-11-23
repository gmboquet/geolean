import GeoLean.Validation.RegisteredAllowanceCriteria
import GeoLean.Statistics.DependentRiskSource

/-! Conditional meaning of the two registered scalar radius roles. A
probabilistic radius is interpreted on the complement of its own original
failure event on the one selected law. -/
namespace GeoLean.Validation.RegisteredAllowanceCriteria

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.DependentRiskSource
open MeasureTheory

def Warrant.failureEvents : Warrant → List SourceIndex
  | .deterministic _ => []
  | .probabilistic _ event _ => [event]

def Warrant.Matches (declared : Declaration) : Warrant → Prop
  | .deterministic _ => True
  | .probabilistic law event marginal =>
      declared.law = law ∧
        declared.marginals.any (fun entry => decide (entry.event = event ∧ entry.warrant = marginal)) = true

instance (declared : Declaration) (warrant : Warrant) : Decidable (warrant.Matches declared) := by
  cases warrant <;> unfold Warrant.Matches <;> infer_instance

def Criteria.failureEvents (criteria : Criteria) : List SourceIndex :=
  criteria.measurement.warrant.failureEvents ++ criteria.discrepancy.warrant.failureEvents

def Criteria.JointRiskValid (criteria : Criteria) (declared : Declaration) : Prop :=
  declared.Valid ∧ declared.uses = criteria.failureEvents ∧
    criteria.measurement.warrant.Matches declared ∧ criteria.discrepancy.warrant.Matches declared

instance (criteria : Criteria) (declared : Declaration) : Decidable (criteria.JointRiskValid declared) := by
  unfold Criteria.JointRiskValid
  infer_instance

def Criteria.RiskValid (criteria : Criteria) : Option Declaration → Prop
  | none => criteria.failureEvents = []
  | some declared => criteria.JointRiskValid declared

instance (criteria : Criteria) (declared : Option Declaration) : Decidable (criteria.RiskValid declared) := by
  cases declared <;> unfold Criteria.RiskValid <;> infer_instance

def Radius.Holds {Ω : Type*} (radius : Radius) (event : SourceIndex → Set Ω) (error : Ω → ℝ) : Prop :=
  match radius.warrant with
  | .deterministic _ => ∀ world, |error world| ≤ (radius.amount : ℝ)
  | .probabilistic _ original _ => ∀ world ∉ event original, |error world| ≤ (radius.amount : ℝ)

theorem Radius.bound_outside_failure {Ω : Type*} (radius : Radius)
    (event : SourceIndex → Set Ω) (error : Ω → ℝ) (holds : radius.Holds event error)
    {world : Ω} (safe : world ∉ eventUnion event radius.warrant.failureEvents) :
    |error world| ≤ (radius.amount : ℝ) := by
  cases kind : radius.warrant with
  | deterministic original =>
    rw [Radius.Holds, kind] at holds
    exact holds world
  | probabilistic law original marginal =>
    rw [Radius.Holds, kind] at holds
    refine holds world fun bad => safe ⟨original, ?_, bad⟩
    simp [kind, Warrant.failureEvents]

/-- The one registered family coverage applies to both physical roles on
its success event. The two exact radius interpretations are input premises. -/
theorem Criteria.joint_radius_coverage {Ω : Type*} [MeasurableSpace Ω]
    {criteria : Criteria} {declared : Declaration} (valid : criteria.JointRiskValid declared)
    (law : Interpretation (Ω := Ω) declared) (measurementError discrepancyError : Ω → ℝ)
    (measurement : criteria.measurement.Holds law.event measurementError)
    (discrepancy : criteria.discrepancy.Holds law.event discrepancyError) :
    let success := (eventUnion law.event declared.uses)ᶜ
    1 - (declared.maximumRisk : ℝ) ≤ law.law.real success ∧
      ∀ world ∈ success,
        |measurementError world| ≤ (criteria.measurement.amount : ℝ) ∧
          |discrepancyError world| ≤ (criteria.discrepancy.amount : ℝ) := by
  change 1 - (declared.maximumRisk : ℝ) ≤ law.law.real (eventUnion law.event declared.uses)ᶜ ∧ _
  have budget : (declared.total : ℝ) ≤ (declared.maximumRisk : ℝ) := by
    exact_mod_cast valid.1.2.2.2.2.2.1
  refine ⟨(sub_le_sub_left budget 1).trans (declared.dependent_success valid.1 law), ?_⟩
  intro world safe
  change world ∉ eventUnion law.event declared.uses at safe
  rw [valid.2.1] at safe
  refine ⟨criteria.measurement.bound_outside_failure law.event measurementError measurement ?_,
    criteria.discrepancy.bound_outside_failure law.event discrepancyError discrepancy ?_⟩
  · rintro ⟨event, used, failed⟩
    exact safe ⟨event, List.mem_append_left _ used, failed⟩
  · rintro ⟨event, used, failed⟩
    exact safe ⟨event, List.mem_append_right _ used, failed⟩

#print axioms Radius.bound_outside_failure
#print axioms Criteria.joint_radius_coverage

end GeoLean.Validation.RegisteredAllowanceCriteria
