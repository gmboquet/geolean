import GeoLean.Statistics.IdentifiedSetTarget

namespace GeoLean.IdentifiedSetTargetFixture

open GeoLean.Statistics.IdentifiedSetTarget
open Set

private inductive BinaryModel where
  | mediated
  | confounded

private def outcome (model : BinaryModel) (latent intervention : Bool) : Bool :=
  match model with
  | .mediated => intervention
  | .confounded => latent

private def observed (model : BinaryModel) (latent : Bool) : Bool × Bool :=
  (latent, outcome model latent latent)

private def factual (latent : Bool) : Bool × Bool := (latent, latent)

/-- The exogenous bit is fair. Factual treatment equals the bit in both models. -/
private noncomputable def interventionalMean (model : BinaryModel) (treatment : Bool) : ℝ :=
  ((if outcome model false treatment then 1 else 0) +
    (if outcome model true treatment then 1 else 0)) / 2

private noncomputable def interventionEffect (model : BinaryModel) : ℝ :=
  interventionalMean model true - interventionalMean model false

private noncomputable def binary : Causal BinaryModel (Bool → Bool × Bool) :=
  ⟨Set.univ, observed, factual, interventionEffect⟩

theorem observationally_equal_models_have_distinct_interventions :
    binary.observationalLaw .mediated = binary.observationalLaw .confounded ∧
      binary.effect .mediated = 1 ∧ binary.effect .confounded = 0 := by
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num [binary, interventionEffect, interventionalMean, outcome]

theorem binary_identified_set_has_two_compatible_effects :
    binary.identified = ({0, 1} : Set ℝ) := by
  ext effect
  constructor
  · intro member
    obtain ⟨model, _, _, equal⟩ := (binary.member_iff_compatible_effect effect).mp member
    rcases model with _ | _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
        (equal.symm.trans observationally_equal_models_have_distinct_interventions.2.1))
    · exact Set.mem_insert_iff.mpr (Or.inl
        (equal.symm.trans observationally_equal_models_have_distinct_interventions.2.2))
  · intro member
    apply (binary.member_iff_compatible_effect effect).mpr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at member
    rcases member with rfl | rfl
    · exact ⟨.confounded, Set.mem_univ _, rfl, observationally_equal_models_have_distinct_interventions.2.2⟩
    · exact ⟨.mediated, Set.mem_univ _, rfl, observationally_equal_models_have_distinct_interventions.2.1⟩

theorem binary_causal_endpoints_are_attained :
    LowerConclusion binary.identified 0 .attained ∧ UpperConclusion binary.identified 1 .attained := by
  rw [binary_identified_set_has_two_compatible_effects]
  change IsLeast ({0, 1} : Set ℝ) 0 ∧ IsGreatest ({0, 1} : Set ℝ) 1
  norm_num [IsLeast, IsGreatest, lowerBounds, upperBounds]

private def continuum : Causal ℝ Unit :=
  ⟨Set.Ioo 0 1, fun _ => (), (), id⟩

private theorem continuous_image : continuum.identified = Set.Ioo (0 : ℝ) 1 := by
  ext value
  simp [Causal.identified, Causal.compatible, continuum]

theorem nonclosed_causal_endpoints_are_sharp_and_unattained :
    LowerConclusion continuum.identified 0 .sharp ∧ UpperConclusion continuum.identified 1 .sharp ∧
    ¬ LowerConclusion continuum.identified 0 .attained ∧ ¬ UpperConclusion continuum.identified 1 .attained := by
  rw [continuous_image]
  refine ⟨isGLB_Ioo (by norm_num), isLUB_Ioo (by norm_num), ?_, ?_⟩
  · intro attained
    have impossible : (0 : ℝ) ∈ Set.Ioo 0 1 := attained.1
    exact (lt_irrefl 0) impossible.1
  · intro attained
    have impossible : (1 : ℝ) ∈ Set.Ioo 0 1 := attained.1
    exact (lt_irrefl 1) impossible.2

theorem both_sharp_limits_have_approaching_admissible_effects (radius : ℝ) (positive : 0 < radius) :
    (∃ effect ∈ continuum.identified, effect < radius) ∧
      (∃ effect ∈ continuum.identified, 1 - radius < effect) := by
  obtain ⟨lower, upper, _, _⟩ := nonclosed_causal_endpoints_are_sharp_and_unattained
  simpa only [zero_add] using And.intro (lower.sharp_can_be_approached radius positive)
    (upper.sharp_can_be_approached radius positive)

private def inverse (measurement : ℝ) : Inverse ℝ ℝ :=
  ⟨Set.Ici 0, fun x => x ^ 2, {measurement}⟩

theorem deterministic_inversion_recovers_exact_feasible_preimage :
    (inverse 4).solutions = ({2} : Set ℝ) ∧ (inverse (-1)).solutions = ∅ := by
  constructor
  · ext model
    change model ∈ (inverse 4).solutions ↔ model ∈ ({2} : Set ℝ)
    rw [(inverse 4).solution_iff model]
    change (0 ≤ model ∧ model ^ 2 ∈ ({4} : Set ℝ)) ↔ model ∈ ({2} : Set ℝ)
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨nonnegative, measurement⟩
      have factored : (model - 2) * (model + 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp factored <;> linarith
    · rintro rfl
      norm_num
  · ext model
    rw [(inverse (-1)).solution_iff model]
    change (0 ≤ model ∧ model ^ 2 ∈ ({-1} : Set ℝ)) ↔ model ∈ (∅ : Set ℝ)
    simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, measurement⟩
    nlinarith [sq_nonneg model]

#print axioms observationally_equal_models_have_distinct_interventions
#print axioms binary_identified_set_has_two_compatible_effects
#print axioms binary_causal_endpoints_are_attained
#print axioms nonclosed_causal_endpoints_are_sharp_and_unattained
#print axioms both_sharp_limits_have_approaching_admissible_effects
#print axioms deterministic_inversion_recovers_exact_feasible_preimage

end GeoLean.IdentifiedSetTargetFixture
