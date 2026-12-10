import GeoLean.Numerics.VectorExplicitEulerConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Final-time convergence of vector-valued explicit Euler

For each positive step count `N`, take the uniform step `h_N = T / N` on a
fixed horizon `T > 0`. The exact solution takes values in a complete real
normed vector space. The exact-ODE, interval-integrability, trajectory-wise
time-Lipschitz, and mesh-wise state-Lipschitz hypotheses are required on every
step interval of every mesh, with constants `L` and `K` independent of `N`.
Applying the fixed-horizon `O(h)` estimate at `n = N` and squeezing its
right-hand side proves that the final-time error norm converges to zero.

This is a uniform-mesh, conditional convergence theorem. It does not assert
unconditional stability, a nonuniform-mesh result, or validation of any
particular source model.
-/

namespace GeoLean.Numerics.VectorExplicitEulerLimit

open MeasureTheory Set Filter
open scoped Interval BigOperators Topology

/-- On the mesh sequence with `N ≥ 1` and `h_N = T / N`, the norm of the error
of vector-valued explicit Euler at the fixed final time `t₀ + T` tends to zero.

The constants `L` and `K`, and all exact-solution and Euler-step hypotheses,
are uniform in `N`. The value at `N = 0` is irrelevant because convergence is
along `atTop`; every mesh used in the eventual estimate has `1 ≤ N`. -/
theorem tendsto_norm_explicit_euler_final_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → ℕ → E)
    (t₀ T L K : ℝ) (hT : 0 < T) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hinit : ∀ N : ℕ, 1 ≤ N → u N 0 = y t₀)
    (hstep : ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ, u N (n + 1) =
      u N n + (T / (N : ℝ)) •
        f (t₀ + (n : ℝ) * (T / (N : ℝ))) (u N n))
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
      (t₀ + (n : ℝ) * (T / (N : ℝ)))
      (t₀ + (n : ℝ) * (T / (N : ℝ)) + T / (N : ℝ)),
      ‖f s (y s) -
        f (t₀ + (n : ℝ) * (T / (N : ℝ)))
          (y (t₀ + (n : ℝ) * (T / (N : ℝ))))‖ ≤
        L * |s - (t₀ + (n : ℝ) * (T / (N : ℝ)))|) :
    Tendsto (fun N : ℕ => ‖y (t₀ + T) - u N N‖) atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖y (t₀ + T) - u N N‖ ≤
        (L / 2) * (if K = 0 then T else (Real.exp (K * T) - 1) / K) *
          (T / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : 0 < (N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hh : 0 < T / (N : ℝ) := div_pos hT hNpos
    have hNT : (N : ℝ) * (T / (N : ℝ)) = T := by
      field_simp
    have hfinal :=
      VectorExplicitEulerConvergence.norm_explicit_euler_global_error_le_fixed_horizon
        y f (u N) t₀ (T / (N : ℝ)) L K T hh hL hK
        (hinit N hN) (hstep N hN) (hstate N hN) (hode N hN) (hint N hN)
        (hlip N hN) N N le_rfl hNT
    simpa only [hNT] using hfinal
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg (y (t₀ + T) - u N N))
    hbound ?_
  have hstep_limit : Tendsto (fun N : ℕ => T / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat T
  simpa using
    (tendsto_const_nhds.mul hstep_limit :
      Tendsto
        (fun N : ℕ =>
          (L / 2) * (if K = 0 then T else (Real.exp (K * T) - 1) / K) *
            (T / (N : ℝ)))
        atTop
        (𝓝 ((L / 2) * (if K = 0 then T else (Real.exp (K * T) - 1) / K) * 0)))

#print axioms tendsto_norm_explicit_euler_final_error

end GeoLean.Numerics.VectorExplicitEulerLimit
