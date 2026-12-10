import GeoLean.Numerics.VectorExplicitEulerResidual
import Mathlib.Tactic

/-!
# Accumulation of vector-valued explicit Euler local errors

For an exact solution in a complete real normed vector space and an explicit
Euler trajectory using a nonnegative equal step `h`, the local residual
estimate from `GeoLean.Numerics.VectorExplicitEulerResidual` composes with a
mesh-wise state-Lipschitz bound on the vector field. After `n` steps, the
local defect `L * h^2 / 2` is accumulated with propagation factors
`1 + h * K`.

This is a conditional finite-step error estimate only. It does not prove
unconditional stability, existence or uniqueness of solutions, a step-size
restriction, or convergence for any source-specific problem.
-/

namespace GeoLean.Numerics.VectorExplicitEulerAccumulation

open MeasureTheory Set
open scoped Interval BigOperators

/-- With nonnegative equal steps, vector-valued explicit Euler local errors
accumulate into the finite geometric-sum global bound

`‖y(t₀+n*h)-uₙ‖ ≤ (L*h^2/2) * ∑ i < n, (1+h*K)^i`.

The derivative, interval-integrability, and trajectory-wise time-Lipschitz
premises are exactly those of the existing vector local residual theorem. The
additional mesh-wise state-Lipschitz premise controls propagation of earlier
errors. -/
theorem norm_explicit_euler_global_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → E)
    (t₀ h L K : ℝ) (hh : 0 ≤ h) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hinit : u 0 = y t₀)
    (hstep : ∀ n, u (n + 1) =
      u n + h • f (t₀ + (n : ℝ) * h) (u n))
    (hstate : ∀ n a b,
      ‖f (t₀ + (n : ℝ) * h) a - f (t₀ + (n : ℝ) * h) b‖ ≤
        K * ‖a - b‖)
    (hode : ∀ n, ∀ s ∈ uIcc (t₀ + (n : ℝ) * h)
      (t₀ + (n : ℝ) * h + h), HasDerivAt y (f s (y s)) s)
    (hint : ∀ n, IntervalIntegrable (fun s => f s (y s)) volume
      (t₀ + (n : ℝ) * h) (t₀ + (n : ℝ) * h + h))
    (hlip : ∀ n, ∀ s ∈ uIcc (t₀ + (n : ℝ) * h)
      (t₀ + (n : ℝ) * h + h),
      ‖f s (y s) - f (t₀ + (n : ℝ) * h) (y (t₀ + (n : ℝ) * h))‖ ≤
        L * |s - (t₀ + (n : ℝ) * h)|)
    (n : ℕ) :
    ‖y (t₀ + (n : ℝ) * h) - u n‖ ≤
      (L * h ^ 2 / 2) * ∑ i ∈ Finset.range n, (1 + h * K) ^ i := by
  induction n with
  | zero => simp [hinit]
  | succ n ih =>
      let t : ℝ := t₀ + (n : ℝ) * h
      have htime : t₀ + ((n + 1 : ℕ) : ℝ) * h = t + h := by
        dsimp [t]
        push_cast
        ring
      rw [htime, hstep n]
      have hlocal :
          ‖y (t + h) - (y t + h • f t (y t))‖ ≤ L * h ^ 2 / 2 :=
        VectorExplicitEulerResidual.norm_explicit_euler_local_error_le
          y f t h L hL (by simpa [t] using hode n)
          (by simpa [t] using hint n) (by simpa [t] using hlip n)
      have hstate' : ‖f t (y t) - f t (u n)‖ ≤ K * ‖y t - u n‖ := by
        simpa [t] using hstate n (y t) (u n)
      have hprop :
          ‖(y t + h • f t (y t)) - (u n + h • f t (u n))‖ ≤
            (1 + h * K) * ‖y t - u n‖ := by
        calc
          ‖(y t + h • f t (y t)) - (u n + h • f t (u n))‖ =
              ‖(y t - u n) + h • (f t (y t) - f t (u n))‖ := by
                congr 1
                rw [smul_sub]
                abel
          _ ≤ ‖y t - u n‖ + ‖h • (f t (y t) - f t (u n))‖ :=
            norm_add_le _ _
          _ = ‖y t - u n‖ + h * ‖f t (y t) - f t (u n)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
          _ ≤ ‖y t - u n‖ + h * (K * ‖y t - u n‖) :=
            add_le_add_left (mul_le_mul_of_nonneg_left hstate' hh) _
          _ = (1 + h * K) * ‖y t - u n‖ := by ring
      have ih' : ‖y t - u n‖ ≤
          (L * h ^ 2 / 2) * ∑ i ∈ Finset.range n, (1 + h * K) ^ i := by
        simpa [t] using ih
      calc
        ‖y (t + h) - (u n + h • f t (u n))‖ =
            ‖(y (t + h) - (y t + h • f t (y t))) +
              ((y t + h • f t (y t)) - (u n + h • f t (u n)))‖ := by
                congr 1
                abel
        _ ≤ ‖y (t + h) - (y t + h • f t (y t))‖ +
            ‖(y t + h • f t (y t)) - (u n + h • f t (u n))‖ :=
          norm_add_le _ _
        _ ≤ L * h ^ 2 / 2 + (1 + h * K) * ‖y t - u n‖ :=
          add_le_add hlocal hprop
        _ ≤ L * h ^ 2 / 2 + (1 + h * K) *
            ((L * h ^ 2 / 2) * ∑ i ∈ Finset.range n, (1 + h * K) ^ i) :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih' (by positivity)) _
        _ = (L * h ^ 2 / 2) *
            ∑ i ∈ Finset.range (n + 1), (1 + h * K) ^ i := by
          rw [Finset.sum_range_succ']
          simp_rw [pow_zero, pow_succ']
          rw [← Finset.mul_sum]
          ring

#print axioms norm_explicit_euler_global_error_le

end GeoLean.Numerics.VectorExplicitEulerAccumulation
