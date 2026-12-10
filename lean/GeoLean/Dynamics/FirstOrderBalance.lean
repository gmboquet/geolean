import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
The balance of an initially empty, well-mixed inventory with a constant source and linear loss.
-/

namespace GeoLean.Dynamics.FirstOrderBalance

open Set

/-- A constant source and a nonzero linear loss coefficient determine the inventory on the stated time interval. -/
theorem affine_solution (state : ℝ → ℝ) (rate source T : ℝ) (rateNonzero : rate ≠ 0)
    (initial : state 0 = 0) (continuous : ContinuousOn state (Icc 0 T))
    (equation : ∀ t ∈ Ico 0 T, HasDerivWithinAt state (-rate * state t + source) (Ici t) t)
    (t : ℝ) (domain : t ∈ Icc 0 T) :
    state t = (source / rate) * (1 - Real.exp (-(rate * t))) := by
  let steady := source / rate
  have equilibrium : rate * steady = source := by
    dsimp [steady]
    field_simp <;> ring
  let adjusted := fun u => Real.exp (rate * u) * (state u - steady)
  have expContinuous : Continuous (fun u : ℝ => Real.exp (rate * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have adjustedContinuous : ContinuousOn adjusted (Icc 0 T) :=
    expContinuous.continuousOn.mul (continuous.sub continuousOn_const)
  have flat (u : ℝ) (hu : u ∈ Ico 0 T) :
      HasDerivWithinAt adjusted 0 (Ici u) u := by
    have expDeriv := ((hasDerivAt_id u).const_mul rate).exp.hasDerivWithinAt (s := Ici u)
    have stateDeriv := (equation u hu).sub_const steady
    rw [show -rate * state u + source = -rate * (state u - steady) by rw [← equilibrium]; ring]
      at stateDeriv
    convert expDeriv.mul stateDeriv using 1 <;> dsimp [adjusted] <;> ring
  have constant := constant_of_has_deriv_right_zero adjustedContinuous flat t domain
  have scaled : Real.exp (rate * t) * (state t - steady) = -steady := by
    simpa [adjusted, initial] using constant
  have unscaled : state t - steady = Real.exp (-(rate * t)) * (-steady) := by
    rw [← scaled, Real.exp_neg, ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
  change state t = steady * (1 - Real.exp (-(rate * t)))
  linear_combination unscaled

end GeoLean.Dynamics.FirstOrderBalance
