import GeoLean.Numerics.VectorExplicitEulerAccumulation
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Closed-form convergence estimates for vector-valued explicit Euler

This module composes the finite-step estimate in
`GeoLean.Numerics.VectorExplicitEulerAccumulation` with the closed form of a
geometric sum and the elementary inequality `1 + x ≤ exp x`. The exact
solution takes values in a complete real normed vector space. The step is
strictly positive and the state-Lipschitz constant is nonnegative. The
zero-Lipschitz case is stated separately inside each closed form, so no
division by zero is hidden in the estimates.

The fixed-horizon theorem gives a first-order-in-`h` estimate at every mesh
point `n ≤ N`, where `N * h = T`. It is a conditional error estimate, not a
convergence-limit theorem. All exact-ODE, interval-integrability,
trajectory-wise time-Lipschitz, and mesh-wise state-Lipschitz hypotheses
remain explicit.
-/

namespace GeoLean.Numerics.VectorExplicitEulerConvergence

open MeasureTheory Set
open scoped Interval BigOperators

private lemma geom_sum_one_add_mul_eq (h K : ℝ) (hh : h ≠ 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 + h * K) ^ i) =
      if K = 0 then (n : ℝ) else ((1 + h * K) ^ n - 1) / (h * K) := by
  by_cases hK : K = 0
  · subst K
    simp
  · rw [if_neg hK, geom_sum_eq]
    · congr 1
      ring
    · intro hbase
      apply mul_ne_zero hh hK
      linarith

private lemma one_add_mul_pow_le_exp (h K : ℝ) (hh : 0 ≤ h) (hK : 0 ≤ K)
    (n : ℕ) :
    (1 + h * K) ^ n ≤ Real.exp ((n : ℝ) * h * K) := by
  have hbase : 0 ≤ 1 + h * K := by positivity
  calc
    (1 + h * K) ^ n ≤ (Real.exp (h * K)) ^ n :=
      pow_le_pow_left₀ hbase
        (by simpa [add_comm] using Real.add_one_le_exp (h * K)) n
    _ = Real.exp ((n : ℝ) * (h * K)) := (Real.exp_nat_mul (h * K) n).symm
    _ = Real.exp ((n : ℝ) * h * K) := by ring_nf

/-- For positive equal steps `h` and nonnegative `K`, the accumulated
vector-valued explicit Euler error has the closed-form geometric-sum bound

`‖y(t₀+n*h)-uₙ‖ ≤ (L*h^2/2) * S(h,K,n)`,

where `S(h,0,n) = n` and, for `K ≠ 0`,
`S(h,K,n) = ((1+h*K)^n-1)/(h*K)`.

The exact-solution derivative, interval-integrability, trajectory-wise
time-Lipschitz, and mesh-wise state-Lipschitz premises are the same explicit
hypotheses used by the vector accumulation theorem. -/
theorem norm_explicit_euler_global_error_le_closed_form
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → E)
    (t₀ h L K : ℝ) (hh : 0 < h) (hL : 0 ≤ L) (hK : 0 ≤ K)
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
      (L * h ^ 2 / 2) *
        (if K = 0 then (n : ℝ) else ((1 + h * K) ^ n - 1) / (h * K)) := by
  calc
    ‖y (t₀ + (n : ℝ) * h) - u n‖ ≤
        (L * h ^ 2 / 2) * ∑ i ∈ Finset.range n, (1 + h * K) ^ i :=
      VectorExplicitEulerAccumulation.norm_explicit_euler_global_error_le
        y f u t₀ h L K hh.le hL hK hinit hstep hstate hode hint hlip n
    _ = (L * h ^ 2 / 2) *
        (if K = 0 then (n : ℝ) else ((1 + h * K) ^ n - 1) / (h * K)) := by
      rw [geom_sum_one_add_mul_eq h K hh.ne' n]

/-- The closed-form geometric-sum estimate is bounded by an exponential in
the elapsed mesh time `n*h`. For `K = 0` the bound is the exact linear
expression `(L*h^2/2)*n`; for `K ≠ 0` its amplification factor is
`(exp(n*h*K)-1)/(h*K)`. -/
theorem norm_explicit_euler_global_error_le_exp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → E)
    (t₀ h L K : ℝ) (hh : 0 < h) (hL : 0 ≤ L) (hK : 0 ≤ K)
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
      (L * h ^ 2 / 2) *
        (if K = 0 then (n : ℝ) else (Real.exp ((n : ℝ) * h * K) - 1) / (h * K)) := by
  by_cases hzero : K = 0
  · subst K
    simpa using
      (norm_explicit_euler_global_error_le_closed_form
        y f u t₀ h L 0 hh hL hK hinit hstep hstate hode hint hlip n)
  · have hpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hzero)
    calc
      ‖y (t₀ + (n : ℝ) * h) - u n‖ ≤
          (L * h ^ 2 / 2) *
            (if K = 0 then (n : ℝ) else ((1 + h * K) ^ n - 1) / (h * K)) :=
        norm_explicit_euler_global_error_le_closed_form
          y f u t₀ h L K hh hL hK hinit hstep hstate hode hint hlip n
      _ = (L * h ^ 2 / 2) * (((1 + h * K) ^ n - 1) / (h * K)) := by
        rw [if_neg hzero]
      _ ≤ (L * h ^ 2 / 2) * ((Real.exp ((n : ℝ) * h * K) - 1) / (h * K)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (one_add_mul_pow_le_exp h K hh.le hK n) 1)
          (mul_pos hh hpos).le
      _ = (L * h ^ 2 / 2) *
          (if K = 0 then (n : ℝ) else (Real.exp ((n : ℝ) * h * K) - 1) / (h * K)) := by
        rw [if_neg hzero]

/-- On a fixed horizon `T = N*h`, every mesh point `n ≤ N` satisfies a
first-order-in-`h` vector-valued explicit Euler estimate with constants
uniform in the mesh index and step count:

* if `K = 0`, the error is at most `(L/2) * T * h`;
* if `K ≠ 0`, it is at most
  `(L/2) * ((exp(K*T)-1)/K) * h`.

This is a conditional finite-horizon `O(h)` estimate. No step-size limit,
existence theorem, unconditional stability result, or convergence-limit
statement is asserted. -/
theorem norm_explicit_euler_global_error_le_fixed_horizon
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → E)
    (t₀ h L K T : ℝ) (hh : 0 < h) (hL : 0 ≤ L) (hK : 0 ≤ K)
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
    (N n : ℕ) (hn : n ≤ N) (hT : (N : ℝ) * h = T) :
    ‖y (t₀ + (n : ℝ) * h) - u n‖ ≤
      (L / 2) * (if K = 0 then T else (Real.exp (K * T) - 1) / K) * h := by
  have hnh : (n : ℝ) * h ≤ T := by
    calc
      (n : ℝ) * h ≤ (N : ℝ) * h :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.le
      _ = T := hT
  by_cases hzero : K = 0
  · subst K
    rw [if_pos rfl]
    calc
      ‖y (t₀ + (n : ℝ) * h) - u n‖ ≤
          (L * h ^ 2 / 2) *
            (if 0 = 0 then (n : ℝ) else
              (Real.exp ((n : ℝ) * h * 0) - 1) / (h * 0)) :=
        norm_explicit_euler_global_error_le_exp
          y f u t₀ h L 0 hh hL hK hinit hstep hstate hode hint hlip n
      _ = (L / 2) * ((n : ℝ) * h) * h := by simp; ring
      _ ≤ (L / 2) * T * h := by
        apply mul_le_mul_of_nonneg_right _ hh.le
        exact mul_le_mul_of_nonneg_left hnh (by positivity)
  · have hpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hzero)
    rw [if_neg hzero]
    have hexp : Real.exp ((n : ℝ) * h * K) ≤ Real.exp (K * T) := by
      apply Real.exp_le_exp.mpr
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (mul_le_mul_of_nonneg_right hnh hK)
    calc
      ‖y (t₀ + (n : ℝ) * h) - u n‖ ≤
          (L * h ^ 2 / 2) *
            (if K = 0 then (n : ℝ) else
              (Real.exp ((n : ℝ) * h * K) - 1) / (h * K)) :=
        norm_explicit_euler_global_error_le_exp
          y f u t₀ h L K hh hL hK hinit hstep hstate hode hint hlip n
      _ = (L * h / (2 * K)) * (Real.exp ((n : ℝ) * h * K) - 1) := by
        rw [if_neg hzero]
        field_simp [hh.ne', hzero]
      _ ≤ (L * h / (2 * K)) * (Real.exp (K * T) - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sub_le_sub_right hexp 1
      _ = (L / 2) * ((Real.exp (K * T) - 1) / K) * h := by ring

#print axioms norm_explicit_euler_global_error_le_closed_form
#print axioms norm_explicit_euler_global_error_le_exp
#print axioms norm_explicit_euler_global_error_le_fixed_horizon

end GeoLean.Numerics.VectorExplicitEulerConvergence
