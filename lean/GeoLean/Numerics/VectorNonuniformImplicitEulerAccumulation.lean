import GeoLean.Numerics.VectorImplicitEulerResidual
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Nonuniform-mesh accumulation for inexact vector-valued backward Euler

For an exact solution in a complete real normed vector space, let `t` be the
mesh-time sequence and let `h` be the nonnegative step-size sequence satisfying
`t (n+1) = t n + h n`. The numerical sequence is arbitrary except for its
initial value and explicit bounds on the actual residual of every supplied
implicit iterate.

On step `i`, write `q i = 1 - h i * K` and assume `0 < q i`. The existing
one-step residual theorem contributes at most `(L * h i ^ 2 / 2 + R i) / q i`.
Earlier errors are propagated through every later step with factor `1 / q j`.
The main theorem is the resulting finite sum of weighted local contributions.
A corollary with one common denominator `q`, a uniform residual bound, and a
maximum step `H` gives a geometric-sum estimate.

These are conditional finite-step estimates only. They do not prove existence
of an implicit fixed point, convergence of Newton iteration, a continuous-time
or mesh limit, or any source-specific validation claim.
-/

namespace GeoLean.Numerics.VectorNonuniformImplicitEulerAccumulation

open MeasureTheory Set
open scoped Interval BigOperators

open GeoLean.Numerics.VectorImplicitEulerResidual

/-- On the nonuniform mesh determined by `t (n+1) = t n + h n`, the backward
Euler error of arbitrary supplied implicit iterates is bounded by

`∑ i < n, ((L*h i^2/2 + R i)/(1-h i*K)) *
  ∏ j ∈ Ico (i+1) n, (1/(1-h j*K))`.

Here `R i` bounds the actual implicit residual on step `i`; no implicit equation
is assumed to be solved exactly. Every step has explicit positive-denominator,
exact-ODE, interval-integrability, trajectory-wise time-Lipschitz, and endpoint
state-Lipschitz premises. -/
theorem norm_nonuniform_implicit_euler_global_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → E) (t h R : ℕ → ℝ)
    (L K : ℝ) (hh : ∀ n, 0 ≤ h n) (hL : 0 ≤ L)
    (hq : ∀ n, 0 < 1 - h n * K)
    (ht : ∀ n, t (n + 1) = t n + h n)
    (hinit : u 0 = y (t 0))
    (hres : ∀ n, ‖implicitEulerResidual f (t n) (h n) (u n) (u (n + 1))‖ ≤ R n)
    (hstate : ∀ n a b,
      ‖f (t n + h n) a - f (t n + h n) b‖ ≤ K * ‖a - b‖)
    (hode : ∀ n, ∀ s ∈ uIcc (t n) (t n + h n), HasDerivAt y (f s (y s)) s)
    (hint : ∀ n, IntervalIntegrable (fun s => f s (y s)) volume (t n) (t n + h n))
    (hlip : ∀ n, ∀ s ∈ uIcc (t n) (t n + h n),
      ‖f s (y s) - f (t n + h n) (y (t n + h n))‖ ≤
        L * |s - (t n + h n)|)
    (n : ℕ) :
    ‖y (t n) - u n‖ ≤
      ∑ i ∈ Finset.range n, ((L * h i ^ 2 / 2 + R i) / (1 - h i * K)) *
        ∏ j ∈ Finset.Ico (i + 1) n, (1 / (1 - h j * K)) := by
  induction n with
  | zero => simp [hinit]
  | succ n ih =>
      rw [ht n]
      have hbound := mul_norm_implicit_euler_error_le
        y f (t n) (h n) L K (u n) (u (n + 1)) (hh n) hL
        (hstate n) (hode n) (hint n) (hlip n)
      have hrec : ‖y (t n + h n) - u (n + 1)‖ ≤
          (‖y (t n) - u n‖ + (L * h n ^ 2 / 2 + R n)) / (1 - h n * K) := by
        apply (le_div_iff₀ (hq n)).2
        calc
          ‖y (t n + h n) - u (n + 1)‖ * (1 - h n * K) =
              (1 - h n * K) * ‖y (t n + h n) - u (n + 1)‖ := mul_comm _ _
          _ ≤ ‖y (t n) - u n‖ +
              (L * h n ^ 2 / 2 +
                ‖implicitEulerResidual f (t n) (h n) (u n) (u (n + 1))‖) := hbound
          _ ≤ ‖y (t n) - u n‖ + (L * h n ^ 2 / 2 + R n) := by
            exact add_le_add_left (add_le_add_left (hres n) _) _
      have hfactor : 0 ≤ 1 / (1 - h n * K) := one_div_nonneg.mpr (hq n).le
      calc
        ‖y (t n + h n) - u (n + 1)‖ ≤
            (‖y (t n) - u n‖ + (L * h n ^ 2 / 2 + R n)) / (1 - h n * K) := hrec
        _ = (1 / (1 - h n * K)) * ‖y (t n) - u n‖ +
            (L * h n ^ 2 / 2 + R n) / (1 - h n * K) := by ring
        _ ≤ (1 / (1 - h n * K)) *
            (∑ i ∈ Finset.range n, ((L * h i ^ 2 / 2 + R i) / (1 - h i * K)) *
              ∏ j ∈ Finset.Ico (i + 1) n, (1 / (1 - h j * K))) +
            (L * h n ^ 2 / 2 + R n) / (1 - h n * K) :=
          add_le_add_right (mul_le_mul_of_nonneg_left ih hfactor) _
        _ = ∑ i ∈ Finset.range (n + 1),
            ((L * h i ^ 2 / 2 + R i) / (1 - h i * K)) *
              ∏ j ∈ Finset.Ico (i + 1) (n + 1), (1 / (1 - h j * K)) := by
          rw [Finset.sum_range_succ]
          simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
          have hprod : ∀ i ∈ Finset.range n,
              (∏ j ∈ Finset.Ico (i + 1) (n + 1), (1 / (1 - h j * K))) =
                (∏ j ∈ Finset.Ico (i + 1) n, (1 / (1 - h j * K))) *
                  (1 / (1 - h n * K)) := by
            intro i hi
            exact Finset.prod_Ico_succ_top
              (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) _
          have hsumprod :
              (∑ i ∈ Finset.range n, ((L * h i ^ 2 / 2 + R i) / (1 - h i * K)) *
                ∏ j ∈ Finset.Ico (i + 1) (n + 1), (1 / (1 - h j * K))) =
              ∑ i ∈ Finset.range n, (1 / (1 - h n * K)) *
                (((L * h i ^ 2 / 2 + R i) / (1 - h i * K)) *
                  ∏ j ∈ Finset.Ico (i + 1) n, (1 / (1 - h j * K))) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hprod i hi]
            ring
          rw [hsumprod, ← Finset.mul_sum]

/-- If every small-step denominator equals one common positive `q`, every
actual implicit residual has norm at most `R`, and `h i ≤ H` for `i < N`, then
the nonuniform accumulation estimate simplifies to

`‖y(t N)-u N‖ ≤ ((L*H^2/2+R)/q) * ∑ i < N, (1/q)^i`.

The maximum-step and residual bounds are used only through step `N-1`; the ODE,
integrability, Lipschitz, and denominator hypotheses remain explicit on every
step, exactly as required by the finite accumulation theorem. -/
theorem norm_nonuniform_implicit_euler_error_le_uniform_q_max_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → E) (t h : ℕ → ℝ)
    (L K R q H : ℝ) (hh : ∀ n, 0 ≤ h n) (hL : 0 ≤ L) (hq : 0 < q)
    (ht : ∀ n, t (n + 1) = t n + h n)
    (hinit : u 0 = y (t 0))
    (hres : ∀ n, ‖implicitEulerResidual f (t n) (h n) (u n) (u (n + 1))‖ ≤ R)
    (hstate : ∀ n a b,
      ‖f (t n + h n) a - f (t n + h n) b‖ ≤ K * ‖a - b‖)
    (hode : ∀ n, ∀ s ∈ uIcc (t n) (t n + h n), HasDerivAt y (f s (y s)) s)
    (hint : ∀ n, IntervalIntegrable (fun s => f s (y s)) volume (t n) (t n + h n))
    (hlip : ∀ n, ∀ s ∈ uIcc (t n) (t n + h n),
      ‖f s (y s) - f (t n + h n) (y (t n + h n))‖ ≤
        L * |s - (t n + h n)|)
    (hqdef : ∀ n, 1 - h n * K = q)
    (N : ℕ) (hmax : ∀ i < N, h i ≤ H) :
    ‖y (t N) - u N‖ ≤
      ((L * H ^ 2 / 2 + R) / q) * ∑ i ∈ Finset.range N, (1 / q) ^ i := by
  have hq' : ∀ n, 0 < 1 - h n * K := by
    intro n
    rw [hqdef n]
    exact hq
  calc
    ‖y (t N) - u N‖ ≤
        ∑ i ∈ Finset.range N, ((L * h i ^ 2 / 2 + R) / (1 - h i * K)) *
          ∏ j ∈ Finset.Ico (i + 1) N, (1 / (1 - h j * K)) :=
      norm_nonuniform_implicit_euler_global_error_le
        y f u t h (fun _ => R) L K hh hL hq' ht hinit hres hstate hode hint hlip N
    _ ≤ ∑ i ∈ Finset.range N, ((L * H ^ 2 / 2 + R) / q) *
          (1 / q) ^ (N - 1 - i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have hhi : h i ≤ H := hmax i hiN
      have hH : 0 ≤ H := (hh i).trans hhi
      have hsq : h i ^ 2 ≤ H ^ 2 := by
        have hnonneg : 0 ≤ (H - h i) * (H + h i) :=
          mul_nonneg (sub_nonneg.mpr hhi) (add_nonneg hH (hh i))
        nlinarith
      have hlocal : (L * h i ^ 2 / 2 + R) / (1 - h i * K) ≤
          (L * H ^ 2 / 2 + R) / q := by
        rw [hqdef i]
        apply div_le_div_of_nonneg_right _ hq.le
        apply add_le_add_right _ R
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq hL) (by norm_num)
      have hprod :
          (∏ j ∈ Finset.Ico (i + 1) N, (1 / (1 - h j * K))) =
            (1 / q) ^ (N - 1 - i) := by
        simp only [hqdef, Finset.prod_const, Nat.card_Ico]
        congr 1
        omega
      rw [hprod]
      exact mul_le_mul_of_nonneg_right hlocal
        (pow_nonneg (one_div_nonneg.mpr hq.le) _)
    _ = ((L * H ^ 2 / 2 + R) / q) * ∑ i ∈ Finset.range N, (1 / q) ^ i := by
      rw [← Finset.mul_sum, Finset.sum_range_reflect]

#print axioms norm_nonuniform_implicit_euler_global_error_le
#print axioms norm_nonuniform_implicit_euler_error_le_uniform_q_max_step

end GeoLean.Numerics.VectorNonuniformImplicitEulerAccumulation
