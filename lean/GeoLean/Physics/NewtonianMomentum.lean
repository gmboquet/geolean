import GeoLean.Proof.PhysicalConsequence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Total momentum from Newton's laws for a finite collection of bodies

Use one component in an inertial frame with a fixed roster and constant
particle masses. The world contains raw fields only. Forces are signed and
may vary with time. Local force balance and action–reaction are the two
dynamical laws. Each component can be treated independently.
-/
namespace GeoLean.Physics.NewtonianMomentum

open Finset

structure World where
  count : ℕ
  mass : Fin count → ℝ
  velocity : Fin count → ℝ → ℝ
  applied : Fin count → ℝ → ℝ
  interaction : Fin count → Fin count → ℝ → ℝ

noncomputable def momentum (w : World) (i : Fin w.count) (t : ℝ) := w.mass i * w.velocity i t

structure Laws (w : World) : Prop where
  second : ∀ i t, HasDerivAt (momentum w i) (w.applied i t + ∑ j, w.interaction i j t) t
  third : ∀ i j t, w.interaction i j t = -w.interaction j i t

def TotalBalance (w : World) : Prop :=
  ∀ t, HasDerivAt (fun τ => ∑ i, momentum w i τ) (∑ i, w.applied i t) t

theorem total_balance (w : World) (h : Laws w) : TotalBalance w := by
  intro t
  have cancel : (∑ i, ∑ j, w.interaction i j t) = -(∑ i, ∑ j, w.interaction i j t) := by
    calc
      _ = ∑ i, ∑ j, -w.interaction j i t :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => h.third i j t
      _ = _ := by simp only [sum_neg_distrib]; rw [sum_comm]
  have zero : (∑ i, ∑ j, w.interaction i j t) = 0 := by linarith
  simpa only [sum_add_distrib, zero, add_zero] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h.second i t))

/-- With zero net applied force, the total momentum equals its value at
any reference time. An initial momentum value is unnecessary for this invariant. -/
theorem conserved_of_zero_net_force (w : World) (law : Laws w)
    (closed : ∀ t, ∑ i, w.applied i t = 0) (a b : ℝ) :
    (∑ i, momentum w i a) = ∑ i, momentum w i b := by
  apply is_const_of_deriv_eq_zero (fun t => (total_balance w law t).differentiableAt) _ a b
  intro t
  rw [(total_balance w law t).deriv, closed]

private def oneBody (speed appliedForce : ℝ) : World :=
  ⟨1, fun _ => 1, fun _ _ => speed, fun _ _ => appliedForce, fun _ _ _ => 0⟩

private theorem inertial (speed : ℝ) : Laws (oneBody speed 0) where
  second := by
    intro i t
    change HasDerivAt (fun _ : ℝ => 1 * speed) (0 + ∑ _ : Fin 1, (0 : ℝ)) t
    simpa using hasDerivAt_const t speed
  third := by simp [oneBody]

/-- The same mass and zero forces permit every constant velocity. The
laws alone do not determine a universal value for total momentum. -/
theorem no_universal_momentum_value :
    ¬ ∃ value : ℝ, ∀ w : World, Laws w → (∑ i, momentum w i 0) = value := by
  rintro ⟨value, all⟩
  have rest := all _ (inertial 0)
  have moving := all _ (inertial 1)
  simp [momentum, oneBody] at rest moving
  linarith

/-- Positive and adverse witnesses use a nonempty system with positive mass.
With an unbalanced unit force the unchanged velocity violates total balance. -/
theorem total_balance_basis : GeoLean.Proof.PhysicalConsequence Laws TotalBalance := by
  refine ⟨total_balance, ⟨oneBody 0 0, inertial 0⟩, ⟨oneBody 0 1, ?_⟩⟩
  intro balance
  have wrong := balance 0
  have h : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 1 0 := by
    simpa [momentum, oneBody] using wrong
  have impossible := h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  norm_num at impossible

#print axioms total_balance
#print axioms conserved_of_zero_net_force
#print axioms no_universal_momentum_value
#print axioms total_balance_basis

end GeoLean.Physics.NewtonianMomentum
