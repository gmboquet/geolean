import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! Existence for constant affine compartment segments. Appending a constant
coordinate supplies an exact linear generator, so the usual bounded-operator
exponential is available in a Banach space. -/

namespace GeoLean.Numerics.AffineCompartmentFlow

open ContinuousLinearMap

variable {State : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State] [CompleteSpace State]

noncomputable def generator (A : State →L[ℝ] State) (b : State) :
    (State × ℝ) →L[ℝ] (State × ℝ) :=
  ((A.comp (ContinuousLinearMap.fst ℝ State ℝ)) +
    (ContinuousLinearMap.snd ℝ State ℝ).smulRight b).prod 0

noncomputable def augmented (A : State →L[ℝ] State) (b initial : State) (t : ℝ) : State × ℝ :=
  NormedSpace.exp ℝ (t • generator A b) (initial, 1)

theorem augmented_initial (A : State →L[ℝ] State) (b initial : State) :
    augmented A b initial 0 = (initial, 1) := by
  simp [augmented]

theorem augmented_derivative (A : State →L[ℝ] State) (b initial : State) (t : ℝ) :
    HasDerivAt (augmented A b initial) (generator A b (augmented A b initial t)) t := by
  have expDerivative := hasDerivAt_exp_smul_const' (generator A b) t
  simpa [augmented, ContinuousLinearMap.mul_apply] using
    expDerivative.clm_apply (hasDerivAt_const t (initial, (1 : ℝ)))

theorem time_coordinate_invariant (A : State →L[ℝ] State) (b initial : State) (t : ℝ) :
    (augmented A b initial t).2 = 1 := by
  have derivative (u : ℝ) : HasDerivAt (fun v => (augmented A b initial v).2) 0 u := by
    simpa [generator] using (augmented_derivative A b initial u).hasFDerivAt.snd.hasDerivAt
  have eq := is_const_of_deriv_eq_zero
    (fun u => (derivative u).differentiableAt) (fun u => (derivative u).deriv) t 0
  exact eq.trans (congrArg Prod.snd (augmented_initial A b initial))

theorem affine_solution_exists (A : State →L[ℝ] State) (b initial : State) :
    ∃ solution : ℝ → State, solution 0 = initial ∧
      ∀ t, HasDerivAt solution (A (solution t) + b) t := by
  refine ⟨fun t => (augmented A b initial t).1, congrArg Prod.fst (augmented_initial A b initial), ?_⟩
  intro t
  simpa [generator, time_coordinate_invariant A b initial t] using
    (augmented_derivative A b initial t).hasFDerivAt.fst.hasDerivAt

theorem shifted_generator_exp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (transition : B) (mean : ℝ) :
    NormedSpace.exp ℝ (mean • (transition - 1)) =
      NormedSpace.exp ℝ ((-mean) • (1 : B)) * NormedSpace.exp ℝ (mean • transition) := by
  have hcommute : Commute ((-mean) • (1 : B)) (mean • transition) :=
    ((Commute.one_left transition).smul_left (-mean)).smul_right mean
  rw [← NormedSpace.exp_add_of_commute hcommute, smul_sub, neg_smul, sub_eq_neg_add]

#print axioms affine_solution_exists
#print axioms shifted_generator_exp

end GeoLean.Numerics.AffineCompartmentFlow
