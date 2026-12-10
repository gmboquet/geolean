import GeoLean.Numerics.VectorImplicitEulerResidual
import Mathlib.Tactic

/-!
# Finite-step error accumulation for inexact backward Euler

This module accumulates the vector-valued backward Euler local defect over a
nonnegative equal-step mesh.  The numerical sequence is arbitrary except for
an initial condition and a uniform bound `R` on each supplied implicit
residual.  Consequently, the estimate applies to inexact implicit solves and
keeps nonlinear-solver error separate from time-discretization error.

With `q = 1 - h * K > 0`, each step propagates the previous error by `1 / q`
and contributes at most `(L * h^2 / 2 + R) / q`.  The resulting finite bound is
a geometric sum.  Exact backward Euler steps are the special case `R = 0`.

No existence or uniqueness of implicit solutions, Newton-solver convergence,
adaptive substep selection, continuous-time limit, or source-specific FUSE or
Air2Water convergence claim is made.
-/

namespace GeoLean.Numerics.VectorImplicitEulerAccumulation

open MeasureTheory Set
open scoped Interval BigOperators

open GeoLean.Numerics.VectorImplicitEulerResidual

/-- For a nonnegative equal step `h`, positive `q = 1 - h * K`, exact initial
state, and per-step implicit residual norm at most `R`, the backward Euler
error after `n` supplied implicit iterates satisfies

`‖y(t₀+n*h)-uₙ‖ ≤ ((L*h^2/2+R)/q) * ∑ i < n, (1/q)^i`.

The exact-ODE, interval-integrability, trajectory-wise time-Lipschitz, and
endpoint state-Lipschitz hypotheses are required on every step.  No implicit
equation is assumed to be solved exactly: its residual is explicitly included
in the bound. -/
theorem norm_implicit_euler_global_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → E)
    (t₀ h L K R : ℝ) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hq : 0 < 1 - h * K)
    (hinit : u 0 = y t₀)
    (hres : ∀ n : ℕ, ‖implicitEulerResidual f (t₀ + (n : ℝ) * h) h
      (u n) (u (n + 1))‖ ≤ R)
    (hstate : ∀ n a b,
      ‖f (t₀ + ((n + 1 : ℕ) : ℝ) * h) a -
        f (t₀ + ((n + 1 : ℕ) : ℝ) * h) b‖ ≤ K * ‖a - b‖)
    (hode : ∀ n : ℕ, ∀ s ∈ uIcc (t₀ + (n : ℝ) * h)
      (t₀ + (n : ℝ) * h + h), HasDerivAt y (f s (y s)) s)
    (hint : ∀ n : ℕ, IntervalIntegrable (fun s => f s (y s)) volume
      (t₀ + (n : ℝ) * h) (t₀ + (n : ℝ) * h + h))
    (hlip : ∀ n : ℕ, ∀ s ∈ uIcc (t₀ + (n : ℝ) * h)
      (t₀ + (n : ℝ) * h + h),
      ‖f s (y s) - f (t₀ + (n : ℝ) * h + h)
        (y (t₀ + (n : ℝ) * h + h))‖ ≤
        L * |s - (t₀ + (n : ℝ) * h + h)|)
    (n : ℕ) :
    ‖y (t₀ + (n : ℝ) * h) - u n‖ ≤
      ((L * h ^ 2 / 2 + R) / (1 - h * K)) *
        ∑ i ∈ Finset.range n, (1 / (1 - h * K)) ^ i := by
  induction n with
  | zero => simp [hinit]
  | succ n ih =>
      let t : ℝ := t₀ + (n : ℝ) * h
      have htime : t₀ + ((n + 1 : ℕ) : ℝ) * h = t + h := by
        dsimp [t]
        push_cast
        ring
      rw [htime]
      have hstate' : ∀ a b, ‖f (t + h) a - f (t + h) b‖ ≤ K * ‖a - b‖ := by
        intro a b
        rw [← htime]
        exact hstate n a b
      have hbound := mul_norm_implicit_euler_error_le
        y f t h L K (u n) (u (n + 1)) hh hL hstate'
        (by simpa [t] using hode n) (by simpa [t] using hint n)
        (by simpa [t] using hlip n)
      have hres' : ‖implicitEulerResidual f t h (u n) (u (n + 1))‖ ≤ R := by
        simpa [t] using hres n
      have hrec : ‖y (t + h) - u (n + 1)‖ ≤
          (‖y t - u n‖ + (L * h ^ 2 / 2 + R)) / (1 - h * K) := by
        apply (le_div_iff₀ hq).2
        calc
          ‖y (t + h) - u (n + 1)‖ * (1 - h * K) =
              (1 - h * K) * ‖y (t + h) - u (n + 1)‖ := mul_comm _ _
          _ ≤ ‖y t - u n‖ +
              (L * h ^ 2 / 2 + ‖implicitEulerResidual f t h (u n) (u (n + 1))‖) :=
            hbound
          _ ≤ ‖y t - u n‖ + (L * h ^ 2 / 2 + R) := by
            exact add_le_add_left (add_le_add_left hres' _) _
      have ih' : ‖y t - u n‖ ≤
          ((L * h ^ 2 / 2 + R) / (1 - h * K)) *
            ∑ i ∈ Finset.range n, (1 / (1 - h * K)) ^ i := by
        simpa [t] using ih
      have hfactor : 0 ≤ 1 / (1 - h * K) := by positivity
      calc
        ‖y (t + h) - u (n + 1)‖ ≤
            (‖y t - u n‖ + (L * h ^ 2 / 2 + R)) / (1 - h * K) := hrec
        _ = (1 / (1 - h * K)) * ‖y t - u n‖ +
            (L * h ^ 2 / 2 + R) / (1 - h * K) := by ring
        _ ≤ (1 / (1 - h * K)) *
            (((L * h ^ 2 / 2 + R) / (1 - h * K)) *
              ∑ i ∈ Finset.range n, (1 / (1 - h * K)) ^ i) +
            (L * h ^ 2 / 2 + R) / (1 - h * K) :=
          add_le_add_right (mul_le_mul_of_nonneg_left ih' hfactor) _
        _ = ((L * h ^ 2 / 2 + R) / (1 - h * K)) *
            ∑ i ∈ Finset.range (n + 1), (1 / (1 - h * K)) ^ i := by
          rw [Finset.sum_range_succ']
          simp_rw [pow_zero, pow_succ']
          rw [← Finset.mul_sum]
          ring

#print axioms norm_implicit_euler_global_error_le

end GeoLean.Numerics.VectorImplicitEulerAccumulation
