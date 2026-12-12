import GeoLean.Numerics.VectorImplicitEulerLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Implicit Euler final-time convergence with vanishing accumulated residuals

This module extends the uniform-mesh final-time limit to supplied backward
Euler iterates whose actual implicit-equation residuals need not vanish.  On
mesh `N`, every residual norm is bounded by `R N`.  In addition to the
small-step and regularity hypotheses used by the exact-residual theorem, assume
`R N ≥ 0` and `(N : ℝ) * R N → 0`.

The fixed-horizon exponential estimate gives

`‖y(t₀+T)-u_N N‖ ≤ (L*T*(T/N) + 2*N*R N) * exp (2*K*T)`.

Both terms in parentheses tend to zero, so squeezing proves convergence of the
final-time error norm.  The hypothesis concerns the accumulated residual scale
`N * R N`, not merely pointwise residual bounds `R N → 0`.

The numerical sequences are supplied together with their residual bounds.  No
existence of implicit fixed points, convergence of Newton or another nonlinear
solver, residual-minimization property, or source-specific validation is
asserted.
-/

namespace GeoLean.Numerics.VectorImplicitEulerResidualLimit

open MeasureTheory Set Filter
open scoped Interval BigOperators Topology

open GeoLean.Numerics.VectorImplicitEulerResidual

/-- On uniform meshes with `N ≥ 1` and `h_N = T / N`, supplied backward Euler
iterates converge at the fixed final time `t₀ + T` when their accumulated
residual scale tends to zero.

For every mesh, `R N` is nonnegative and bounds the actual norm of every
implicit Euler residual.  The explicit residual hypothesis is
`Tendsto (fun N => (N : ℝ) * R N) atTop (𝓝 0)`.  Exact initial data, eventual
small steps, endpoint state-Lipschitz bounds, the exact ODE, interval
integrability, and trajectory-wise time-Lipschitz bounds are assumed uniformly
on every mesh and step.  Residuals may be nonzero; no implicit fixed-point
existence or solver-convergence claim is included. -/
theorem tendsto_norm_implicit_euler_final_error_of_vanishing_accumulated_residual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → ℕ → E) (R : ℕ → ℝ)
    (t₀ T L K : ℝ) (hT : 0 < T) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hsmall : ∀ᶠ N : ℕ in atTop, (T / (N : ℝ)) * K ≤ 1 / 2)
    (hR : ∀ N : ℕ, 0 ≤ R N)
    (hRlim : Tendsto (fun N : ℕ => (N : ℝ) * R N) atTop (𝓝 0))
    (hinit : ∀ N : ℕ, 1 ≤ N → u N 0 = y t₀)
    (hres : ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ,
      ‖implicitEulerResidual f (t₀ + (n : ℝ) * (T / (N : ℝ)))
        (T / (N : ℝ)) (u N n) (u N (n + 1))‖ ≤ R N)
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
      0 ≤ (L * T * (T / (N : ℝ)) + 2 * ((N : ℝ) * R N)) *
          Real.exp (2 * K * T) ∧
        ‖y (t₀ + T) - u N N‖ ≤
          (L * T * (T / (N : ℝ)) + 2 * ((N : ℝ) * R N)) *
            Real.exp (2 * K * T) := by
    filter_upwards [eventually_ge_atTop 1, hsmall] with N hN hNsmall
    have hNpos : 0 < (N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hh : 0 < T / (N : ℝ) := div_pos hT hNpos
    have hNT : (N : ℝ) * (T / (N : ℝ)) = T := by
      field_simp
    have hRN : 0 ≤ (N : ℝ) * R N := mul_nonneg (Nat.cast_nonneg N) (hR N)
    constructor
    · positivity
    · have hfinal :=
        GeoLean.Numerics.VectorImplicitEulerLimit.norm_implicit_euler_final_error_le_exp
          y f (u N) t₀ (T / (N : ℝ)) L K T (R N) N hh hL hK hNsmall
          (hinit N hN) (hres N hN) (fun n => hstate N hN ((n + 1 : ℕ) : ℝ))
          (fun n => hode N hN (n : ℝ)) (fun n => hint N hN (n : ℝ))
          (fun n => hlip N hN (n : ℝ)) hNT
      simpa only [mul_assoc] using hfinal
  refine squeeze_zero'
    (Eventually.of_forall fun N => norm_nonneg (y (t₀ + T) - u N N))
    (hbound.mono fun _N hN => hN.2) ?_
  have hstep_limit : Tendsto (fun N : ℕ => T / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat T
  have hdiscretization : Tendsto (fun N : ℕ => L * T * (T / (N : ℝ))) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds.mul hstep_limit :
        Tendsto (fun N : ℕ => (L * T) * (T / (N : ℝ))) atTop (𝓝 ((L * T) * 0)))
  have hresidual : Tendsto (fun N : ℕ => 2 * ((N : ℝ) * R N)) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds.mul hRlim :
        Tendsto (fun N : ℕ => 2 * ((N : ℝ) * R N)) atTop (𝓝 (2 * 0)))
  simpa using (hdiscretization.add hresidual).mul_const (Real.exp (2 * K * T))

#print axioms tendsto_norm_implicit_euler_final_error_of_vanishing_accumulated_residual

end GeoLean.Numerics.VectorImplicitEulerResidualLimit
