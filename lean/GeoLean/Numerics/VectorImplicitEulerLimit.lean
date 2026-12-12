import GeoLean.Numerics.VectorImplicitEulerAccumulation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Final-time convergence of vector-valued implicit Euler

For a positive uniform step `h`, write `q = 1 - h * K`.  The proved
finite-step accumulation estimate bounds the final error by a geometric sum.
Under the explicit small-step condition `h * K ≤ 1 / 2`, each geometric factor
is at most `exp (2 * h * K)`.  On a fixed horizon `N * h = T`, this gives the
exponential envelope

`‖y(t₀+T)-u_N‖ ≤ (L*T*h + 2*N*R) * exp (2*K*T)`.

Here `R` bounds every actual implicit-equation residual.  For the uniform mesh
sequence `h_N = T / N` with exactly zero residuals, the envelope is `O(h_N)` and
squeezes the final-time error norm to zero.  Exact initial data, the residual
condition, endpoint state-Lipschitz bounds, the exact ODE, interval
integrability, and trajectory-wise time-Lipschitz bounds are explicit on every
step of every mesh.

The theorem concerns supplied sequences satisfying the implicit equations.  It
does not prove existence of implicit fixed points, convergence of a nonlinear
solver, convergence for nonzero residuals without a separate residual limit,
or any source-specific validation claim.
-/

namespace GeoLean.Numerics.VectorImplicitEulerLimit

open MeasureTheory Set Filter
open scoped Interval BigOperators Topology

open GeoLean.Numerics.VectorImplicitEulerResidual

private lemma one_div_sub_mul_le_exp_two_mul (h K : ℝ)
    (hh : 0 ≤ h) (hK : 0 ≤ K) (hsmall : h * K ≤ 1 / 2) :
    1 / (1 - h * K) ≤ Real.exp (2 * (h * K)) := by
  have hproduct : 0 ≤ h * K := mul_nonneg hh hK
  have hq : 0 < 1 - h * K := by linarith
  have hrational : 1 / (1 - h * K) ≤ 1 + 2 * (h * K) := by
    apply (div_le_iff₀ hq).2
    have hfactor : 0 ≤ (h * K) * (1 - 2 * (h * K)) :=
      mul_nonneg hproduct (by linarith)
    nlinarith
  exact hrational.trans (by
    simpa [add_comm] using Real.add_one_le_exp (2 * (h * K)))

private lemma geom_sum_one_div_sub_mul_le_exp (h K T : ℝ) (N : ℕ)
    (hh : 0 ≤ h) (hK : 0 ≤ K) (hsmall : h * K ≤ 1 / 2)
    (hT : (N : ℝ) * h = T) :
    (∑ i ∈ Finset.range N, (1 / (1 - h * K)) ^ i) ≤
      (N : ℝ) * Real.exp (2 * K * T) := by
  have hproduct : 0 ≤ h * K := mul_nonneg hh hK
  have hq : 0 < 1 - h * K := by linarith
  calc
    (∑ i ∈ Finset.range N, (1 / (1 - h * K)) ^ i) ≤
        ∑ _i ∈ Finset.range N, Real.exp (2 * K * T) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i ≤ N := Nat.le_of_lt (Finset.mem_range.mp hi)
      calc
        (1 / (1 - h * K)) ^ i ≤ (Real.exp (2 * (h * K))) ^ i :=
          pow_le_pow_left₀ (one_div_nonneg.mpr hq.le)
            (one_div_sub_mul_le_exp_two_mul h K hh hK hsmall) i
        _ = Real.exp ((i : ℝ) * (2 * (h * K))) :=
          (Real.exp_nat_mul (2 * (h * K)) i).symm
        _ ≤ Real.exp (2 * K * T) := by
          apply Real.exp_le_exp.mpr
          have htime : (i : ℝ) * h ≤ T := by
            calc
              (i : ℝ) * h ≤ (N : ℝ) * h :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hiN) hh
              _ = T := hT
          nlinarith [mul_nonneg hK (sub_nonneg.mpr htime)]
    _ = (N : ℝ) * Real.exp (2 * K * T) := by simp

/-- On a fixed horizon `N * h = T`, the final error of supplied uniform
backward Euler iterates has the exponential envelope

`‖y(t₀+T)-u_N‖ ≤ (L*T*h + 2*N*R) * exp (2*K*T)`.

The hypotheses include positive `h`, nonnegative Lipschitz constants, the
small-step condition `h * K ≤ 1 / 2`, exact initial data, and a bound `R` on
every actual implicit residual.  All exact-solution and endpoint Lipschitz
hypotheses are required on every step. -/
theorem norm_implicit_euler_final_error_le_exp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → E)
    (t₀ h L K T R : ℝ) (N : ℕ)
    (hh : 0 < h) (hL : 0 ≤ L) (hK : 0 ≤ K) (hsmall : h * K ≤ 1 / 2)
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
    (hT : (N : ℝ) * h = T) :
    ‖y (t₀ + T) - u N‖ ≤
      (L * T * h + 2 * (N : ℝ) * R) * Real.exp (2 * K * T) := by
  have hproduct : 0 ≤ h * K := mul_nonneg hh.le hK
  have hq : 0 < 1 - h * K := by linarith
  have hqhalf : 1 / 2 ≤ 1 - h * K := by linarith
  have hR : 0 ≤ R := (norm_nonneg _).trans (hres 0)
  have hlocal : 0 ≤ L * h ^ 2 / 2 + R := by positivity
  have hsum := geom_sum_one_div_sub_mul_le_exp h K T N hh.le hK hsmall hT
  conv_lhs => rw [← hT]
  calc
    ‖y (t₀ + (N : ℝ) * h) - u N‖ ≤
        ((L * h ^ 2 / 2 + R) / (1 - h * K)) *
          ∑ i ∈ Finset.range N, (1 / (1 - h * K)) ^ i :=
      GeoLean.Numerics.VectorImplicitEulerAccumulation.norm_implicit_euler_global_error_le
        y f u t₀ h L K R hh.le hL hq hinit hres hstate hode hint hlip N
    _ ≤ ((L * h ^ 2 / 2 + R) / (1 - h * K)) *
          ((N : ℝ) * Real.exp (2 * K * T)) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg hlocal hq.le)
    _ ≤ (2 * (L * h ^ 2 / 2 + R)) *
          ((N : ℝ) * Real.exp (2 * K * T)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (div_le_iff₀ hq).2
      nlinarith [mul_nonneg hlocal (sub_nonneg.mpr hqhalf)]
    _ = (L * h * ((N : ℝ) * h) + 2 * (N : ℝ) * R) *
          Real.exp (2 * K * T) := by ring
    _ = (L * T * h + 2 * (N : ℝ) * R) * Real.exp (2 * K * T) := by
      rw [hT]
      ring

/-- On uniform meshes with `N ≥ 1` and `h_N = T / N`, exact backward Euler
iterates converge at the fixed final time `t₀ + T` in norm.

The eventual small-step hypothesis is stated explicitly.  The zero residual
hypothesis is exactly the backward Euler equation
`u_N(n+1) = u_N n + h_N • f(t₀+(n+1)h_N, u_N(n+1))`; no separate fixed-point
existence or solver-convergence assertion is made.  Initial data are exact, and
the state-Lipschitz, exact-ODE, interval-integrability, and trajectory-wise
time-Lipschitz hypotheses hold uniformly for every mesh and step. -/
theorem tendsto_norm_implicit_euler_final_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → ℕ → E)
    (t₀ T L K : ℝ) (hT : 0 < T) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hsmall : ∀ᶠ N : ℕ in atTop, (T / (N : ℝ)) * K ≤ 1 / 2)
    (hinit : ∀ N : ℕ, 1 ≤ N → u N 0 = y t₀)
    (hres : ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ,
      implicitEulerResidual f (t₀ + (n : ℝ) * (T / (N : ℝ)))
        (T / (N : ℝ)) (u N n) (u N (n + 1)) = 0)
    (hstate : ∀ N : ℕ, 1 ≤ N → ∀ n : ℝ, ∀ a b : E,
      ‖f (t₀ + n * (T / (N : ℝ))) a -
        f (t₀ + n * (T / (N : ℝ))) b‖ ≤ K * ‖a - b‖)
    (hode : ∀ N : ℕ, 1 ≤ N → ∀ n : ℝ, ∀ s ∈ uIcc
      (t₀ + n * (T / (N : ℝ)))
      (t₀ + n * (T / (N : ℝ)) + T / (N : ℝ)),
      HasDerivAt y (f s (y s)) s)
    (hint : ∀ N : ℕ, 1 ≤ N → ∀ n : ℝ,
      IntervalIntegrable (fun s => f s (y s)) volume
        (t₀ + n * (T / (N : ℝ)))
        (t₀ + n * (T / (N : ℝ)) + T / (N : ℝ)))
    (hlip : ∀ N : ℕ, 1 ≤ N → ∀ n : ℝ, ∀ s ∈ uIcc
      (t₀ + n * (T / (N : ℝ)))
      (t₀ + n * (T / (N : ℝ)) + T / (N : ℝ)),
      ‖f s (y s) - f (t₀ + n * (T / (N : ℝ)) + T / (N : ℝ))
        (y (t₀ + n * (T / (N : ℝ)) + T / (N : ℝ)))‖ ≤
        L * |s - (t₀ + n * (T / (N : ℝ)) + T / (N : ℝ))|) :
    Tendsto (fun N : ℕ => ‖y (t₀ + T) - u N N‖) atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖y (t₀ + T) - u N N‖ ≤
        (L * T * Real.exp (2 * K * T)) * (T / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hsmall] with N hN hNsmall
    have hNpos : 0 < (N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hh : 0 < T / (N : ℝ) := div_pos hT hNpos
    have hNT : (N : ℝ) * (T / (N : ℝ)) = T := by
      field_simp
    have hres' : ∀ n : ℕ, ‖implicitEulerResidual f
        (t₀ + (n : ℝ) * (T / (N : ℝ))) (T / (N : ℝ))
        (u N n) (u N (n + 1))‖ ≤ 0 := by
      intro n
      rw [hres N hN n, norm_zero]
    have hfinal := norm_implicit_euler_final_error_le_exp
      y f (u N) t₀ (T / (N : ℝ)) L K T 0 N hh hL hK hNsmall
      (hinit N hN) hres' (fun n => hstate N hN ((n + 1 : ℕ) : ℝ))
      (fun n => hode N hN (n : ℝ)) (fun n => hint N hN (n : ℝ))
      (fun n => hlip N hN (n : ℝ)) hNT
    simpa only [mul_zero, zero_mul, add_zero, mul_assoc, mul_left_comm, mul_comm] using hfinal
  refine squeeze_zero'
    (Eventually.of_forall fun N => norm_nonneg (y (t₀ + T) - u N N)) hbound ?_
  have hstep_limit : Tendsto (fun N : ℕ => T / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat T
  simpa using
    (tendsto_const_nhds.mul hstep_limit :
      Tendsto
        (fun N : ℕ => (L * T * Real.exp (2 * K * T)) * (T / (N : ℝ)))
        atTop (𝓝 ((L * T * Real.exp (2 * K * T)) * 0)))

#print axioms norm_implicit_euler_final_error_le_exp
#print axioms tendsto_norm_implicit_euler_final_error

end GeoLean.Numerics.VectorImplicitEulerLimit
