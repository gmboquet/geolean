import GeoLean.Statistics.InferenceTarget
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field

/-! A finite conditional distribution under one explicitly selected observation event. -/
namespace GeoLean.Statistics.FiniteConditioning

open scoped BigOperators

inductive Selection (Observation Summary : Type*) where
  | full (observed : Observation)
  | summary (map : Observation → Summary) (observed : Summary)
  | approximate (map : Observation → Summary) (observed : Summary)
      (discrepancy : Summary → Summary → ℚ) (tolerance : ℚ)

def Selection.Accepts {Observation Summary : Type*} (selection : Selection Observation Summary)
    (candidate : Observation) : Prop :=
  match selection with
  | .full observed => candidate = observed
  | .summary map observed => map candidate = observed
  | .approximate map observed discrepancy tolerance => discrepancy (map candidate) observed ≤ tolerance

instance {Observation Summary : Type*} [DecidableEq Observation] [DecidableEq Summary]
    (selection : Selection Observation Summary) (candidate : Observation) :
    Decidable (selection.Accepts candidate) := by
  cases selection <;> unfold Selection.Accepts <;> infer_instance

def Selection.event {Observation Summary : Type*} [Fintype Observation] [DecidableEq Observation]
    [DecidableEq Summary] (selection : Selection Observation Summary) : Finset Observation :=
  Finset.univ.filter selection.Accepts

@[simp] theorem Selection.mem_event {Observation Summary : Type*} [Fintype Observation]
    [DecidableEq Observation] [DecidableEq Summary] (selection : Selection Observation Summary)
    (candidate : Observation) : candidate ∈ selection.event ↔ selection.Accepts candidate := by
  simp [Selection.event]

theorem Selection.full_has_single_original {Observation Summary : Type*} [Fintype Observation]
    [DecidableEq Observation] [DecidableEq Summary] (original : Observation) :
    (Selection.full (Summary := Summary) original).event = {original} := by
  ext candidate
  simp [Selection.Accepts]

structure Joint (Parameter Observation : Type*) [Fintype Parameter] [Fintype Observation] where
  mass : Parameter → Observation → ℚ
  nonnegative : ∀ parameter observed, 0 ≤ mass parameter observed
  normalized : ∑ parameter, ∑ observed, mass parameter observed = 1

variable {Parameter Observation Summary : Type*} [Fintype Parameter] [Fintype Observation]

def Joint.atom (joint : Joint Parameter Observation) (event : Finset Observation) (parameter : Parameter) : ℚ :=
  ∑ observed ∈ event, joint.mass parameter observed

def Joint.evidence (joint : Joint Parameter Observation) (event : Finset Observation) : ℚ :=
  ∑ parameter, joint.atom event parameter

def Joint.query (joint : Joint Parameter Observation) (parameters : Finset Parameter)
    (event : Finset Observation) : ℚ :=
  ∑ parameter ∈ parameters, joint.atom event parameter

theorem Joint.atom_nonnegative (joint : Joint Parameter Observation) (event : Finset Observation)
    (parameter : Parameter) : 0 ≤ joint.atom event parameter :=
  Finset.sum_nonneg fun observed _ => joint.nonnegative parameter observed

@[simp] theorem Joint.empty_evidence (joint : Joint Parameter Observation) : joint.evidence ∅ = 0 := by
  simp [Joint.evidence, Joint.atom]

theorem Joint.evidence_at_most_one (joint : Joint Parameter Observation) (event : Finset Observation) :
    joint.evidence event ≤ 1 := by
  unfold Joint.evidence
  rw [← joint.normalized]
  apply Finset.sum_le_sum
  intro parameter _
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ event)
    (fun observed _ _ => joint.nonnegative parameter observed)

theorem Joint.query_is_joint_event (joint : Joint Parameter Observation) (parameters : Finset Parameter)
    (event : Finset Observation) :
    joint.query parameters event = ∑ pair ∈ parameters ×ˢ event, joint.mass pair.1 pair.2 := by
  simp only [Joint.query, Joint.atom, Finset.sum_product]

variable [DecidableEq Observation] [DecidableEq Summary]

structure Posterior (joint : Joint Parameter Observation) (selection : Selection Observation Summary) where
  positive_evidence : 0 < joint.evidence selection.event

def Posterior.mass {joint : Joint Parameter Observation} {selection : Selection Observation Summary}
    (_posterior : Posterior joint selection) (parameter : Parameter) : ℚ :=
  joint.atom selection.event parameter / joint.evidence selection.event

def Posterior.query {joint : Joint Parameter Observation} {selection : Selection Observation Summary}
    (posterior : Posterior joint selection) (parameters : Finset Parameter) : ℚ :=
  ∑ parameter ∈ parameters, posterior.mass parameter

theorem Posterior.mass_nonnegative {joint : Joint Parameter Observation} {selection : Selection Observation Summary}
    (posterior : Posterior joint selection) (parameter : Parameter) : 0 ≤ posterior.mass parameter :=
  div_nonneg (joint.atom_nonnegative selection.event parameter) posterior.positive_evidence.le

theorem Posterior.mass_normalized {joint : Joint Parameter Observation} {selection : Selection Observation Summary}
    (posterior : Posterior joint selection) : ∑ parameter, posterior.mass parameter = 1 := by
  simp only [Posterior.mass, ← Finset.sum_div]
  exact div_self posterior.positive_evidence.ne'

theorem Posterior.exact_joint_probability_ratio {joint : Joint Parameter Observation}
    {selection : Selection Observation Summary} (posterior : Posterior joint selection)
    (parameters : Finset Parameter) :
    posterior.query parameters =
      (∑ pair ∈ parameters ×ˢ selection.event, joint.mass pair.1 pair.2) / joint.evidence selection.event := by
  rw [← joint.query_is_joint_event]
  simp only [Posterior.query, Posterior.mass, Joint.query, Finset.sum_div]

theorem Posterior.full_mass {joint : Joint Parameter Observation} (observed : Observation)
    (posterior : Posterior joint (Selection.full (Summary := Summary) observed)) (parameter : Parameter) :
    posterior.mass parameter = joint.mass parameter observed / (∑ p, joint.mass p observed) := by
  simp only [Posterior.mass, Selection.full_has_single_original, Joint.atom, Joint.evidence, Finset.sum_singleton]

#print axioms Selection.mem_event
#print axioms Selection.full_has_single_original
#print axioms Joint.evidence_at_most_one
#print axioms Posterior.mass_normalized
#print axioms Posterior.exact_joint_probability_ratio
#print axioms Posterior.full_mass

end GeoLean.Statistics.FiniteConditioning
