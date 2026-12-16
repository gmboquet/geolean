import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A one-sided integrating-factor comparison for a nonnegative forcing floor. -/

namespace GeoLean.Numerics.NonnegativeForcingComparison

open Set

/-- A scalar trajectory with a loss cap and a nonnegative forcing floor
admits this lower endpoint bound. Continuity includes the endpoints,
and the derivative premise is needed only in the interior. -/
theorem exponential_endpoint_lower (x rate : ℝ → ℝ) {loss forcing duration opening : ℝ}
    (loss_nonnegative : 0 ≤ loss) (forcing_nonnegative : 0 ≤ forcing)
    (duration_nonnegative : 0 ≤ duration) (initial : opening ≤ x 0)
    (continuous : ContinuousOn x (Icc 0 duration))
    (derivative : ∀ t ∈ Ioo 0 duration, HasDerivAt x (rate t) t)
    (comparison : ∀ t ∈ Ioo 0 duration, -(loss * x t) + forcing ≤ rate t) :
    Real.exp (-(loss * duration)) * (opening + duration * forcing) ≤ x duration := by
  let weight : ℝ → ℝ := fun t => Real.exp (loss * t)
  let adjusted : ℝ → ℝ := fun t => weight t * x t - forcing * t
  have weight_continuous : Continuous weight :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have adjusted_continuous : ContinuousOn adjusted (Icc 0 duration) :=
    (weight_continuous.continuousOn.mul continuous).sub
      (continuous_const.mul continuous_id).continuousOn
  have weight_derivative (t : ℝ) : HasDerivAt weight (weight t * loss) t := by
    simpa only [weight, id_eq, mul_one] using ((hasDerivAt_id t).const_mul loss).exp
  have adjusted_derivative (t : ℝ) (inside : t ∈ interior (Icc 0 duration)) :
      HasDerivWithinAt adjusted (weight t * (loss * x t + rate t) - forcing)
        (interior (Icc 0 duration)) t := by
    have in_slab : t ∈ Ioo 0 duration := by simpa only [interior_Icc] using inside
    have forcing_derivative : HasDerivAt (fun s : ℝ => forcing * s) forcing t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul forcing
    convert (((weight_derivative t).mul (derivative t in_slab)).sub
      forcing_derivative).hasDerivWithinAt using 1 <;> ring
  have nonnegative_derivative (t : ℝ) (inside : t ∈ interior (Icc 0 duration)) :
      0 ≤ weight t * (loss * x t + rate t) - forcing := by
    have in_slab : t ∈ Ioo 0 duration := by simpa only [interior_Icc] using inside
    have forced : forcing ≤ loss * x t + rate t := by
      linarith only [comparison t in_slab]
    have weight_positive : 0 < weight t := Real.exp_pos _
    have weight_at_least_one : 1 ≤ weight t :=
      Real.one_le_exp_iff.mpr (mul_nonneg loss_nonnegative in_slab.1.le)
    have forcing_le_weighted : forcing ≤ weight t * forcing := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right weight_at_least_one forcing_nonnegative
    exact sub_nonneg.mpr
      (forcing_le_weighted.trans (mul_le_mul_of_nonneg_left forced weight_positive.le))
  have monotone : MonotoneOn adjusted (Icc 0 duration) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 duration) adjusted_continuous
      adjusted_derivative nonnegative_derivative
  have increase : adjusted 0 ≤ adjusted duration :=
    monotone ⟨le_rfl, duration_nonnegative⟩ ⟨duration_nonnegative, le_rfl⟩ duration_nonnegative
  have adjusted_zero : adjusted 0 = x 0 := by simp only [adjusted, weight, mul_zero, Real.exp_zero, one_mul, sub_zero]
  rw [adjusted_zero] at increase
  change x 0 ≤ weight duration * x duration - forcing * duration at increase
  have endpoint : opening + duration * forcing ≤ weight duration * x duration := by
    rw [mul_comm duration forcing]
    linarith only [increase, initial]
  calc
    Real.exp (-(loss * duration)) * (opening + duration * forcing) =
        (opening + duration * forcing) / weight duration := by
      simp only [weight, Real.exp_neg, div_eq_mul_inv, mul_comm]
    _ ≤ x duration := (div_le_iff₀ (show 0 < weight duration from Real.exp_pos _)).mpr (by
      simpa only [mul_comm (x duration) (weight duration)] using endpoint)

/-- An integer upper bound on loss yields a rational lower factor. -/
theorem inverse_three_pow_le_exp_neg (loss : ℝ) (n : ℕ) (capped : loss ≤ (n : ℝ)) :
    1 / (3 : ℝ) ^ n ≤ Real.exp (-loss) := by
  have exp_one_le_three : Real.exp 1 ≤ 3 :=
    Real.exp_one_lt_d9.le.trans (by norm_num)
  have positive_envelope : Real.exp loss ≤ (3 : ℝ) ^ n := by
    calc
      Real.exp loss ≤ Real.exp (n : ℝ) := Real.exp_le_exp_of_le capped
      _ = Real.exp 1 ^ n := by simpa only [mul_one] using Real.exp_nat_mul (1 : ℝ) n
      _ ≤ (3 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three n
  calc
    1 / (3 : ℝ) ^ n ≤ 1 / Real.exp loss :=
      one_div_le_one_div_of_le (Real.exp_pos loss) positive_envelope
    _ = Real.exp (-loss) := by rw [one_div, Real.exp_neg]

theorem inverse_three_pow_ceil_le_exp_neg (loss : ℝ) :
    1 / (3 : ℝ) ^ Nat.ceil loss ≤ Real.exp (-loss) :=
  inverse_three_pow_le_exp_neg loss (Nat.ceil loss) (Nat.le_ceil loss)

theorem nonnegative_loss_cap_mul (diagonal duration : ℝ) (duration_nonnegative : 0 ≤ duration) :
    max 0 (-diagonal) * duration = max 0 (-diagonal * duration) := by
  simpa only [zero_mul] using max_mul_of_nonneg (0 : ℝ) (-diagonal) duration_nonnegative

/-- The rational lower comparison evaluated by the antecedent-state helper. -/
theorem rational_endpoint_lower (x rate : ℝ → ℝ) {loss forcing duration opening : ℝ}
    (loss_nonnegative : 0 ≤ loss) (forcing_nonnegative : 0 ≤ forcing)
    (duration_nonnegative : 0 ≤ duration) (opening_nonnegative : 0 ≤ opening) (initial : opening ≤ x 0)
    (continuous : ContinuousOn x (Icc 0 duration))
    (derivative : ∀ t ∈ Ioo 0 duration, HasDerivAt x (rate t) t)
    (comparison : ∀ t ∈ Ioo 0 duration, -(loss * x t) + forcing ≤ rate t) :
    (opening + duration * forcing) / (3 : ℝ) ^ Nat.ceil (loss * duration) ≤ x duration := by
  have amount_nonnegative : 0 ≤ opening + duration * forcing :=
    add_nonneg opening_nonnegative (mul_nonneg duration_nonnegative forcing_nonnegative)
  have factors := mul_le_mul_of_nonneg_right
    (inverse_three_pow_ceil_le_exp_neg (loss * duration)) amount_nonnegative
  have exponential := exponential_endpoint_lower x rate loss_nonnegative forcing_nonnegative
    duration_nonnegative initial continuous derivative comparison
  simpa only [one_div, div_eq_mul_inv, mul_comm] using factors.trans exponential

end GeoLean.Numerics.NonnegativeForcingComparison
