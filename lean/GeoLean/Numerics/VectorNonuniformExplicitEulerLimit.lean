import GeoLean.Numerics.VectorNonuniformExplicitEulerAccumulation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Mesh-sequence convergence of nonuniform vector-valued explicit Euler

For a sequence of nonuniform meshes on a fixed elapsed horizon `T`, let
`H N` bound every step on mesh `N`. If `H N → 0` and the exact-solution and
mesh-wise state-Lipschitz hypotheses hold with constants independent of `N`,
the fixed-horizon accumulated estimate gives

`‖y(t₀+T)-u N N‖ ≤ (L/2) * H N * T * exp (K*T)`.

Squeezing this estimate proves that the final-time error norms tend to zero.
The result concerns the whole mesh sequence: no convergence claim is inferred
from any individual finite mesh. The first-order envelope is conditional on
the uniform maximum-step bound and fixed constants `L`, `K`, and `T`; this is
not an unconditional stability theorem or a source-specific validation.
-/

namespace GeoLean.Numerics.VectorNonuniformExplicitEulerLimit

open MeasureTheory Set Filter
open scoped Interval BigOperators Topology

/-- On a sequence of nonuniform meshes with common initial time `t₀`, fixed
elapsed horizon `T`, and maximum steps `H N → 0`, the norm of the final-time
vector-valued explicit Euler error tends to zero.

Every finite-mesh hypothesis required by the accumulated error estimate is
explicit for every mesh `N`: nonnegative steps, the mesh recurrence, matching
initial data, Euler steps, exact-ODE derivative, interval integrability,
trajectory-wise time-Lipschitz constant `L`, and mesh-wise state-Lipschitz
constant `K`. The constants and elapsed horizon are independent of `N`. -/
theorem tendsto_norm_nonuniform_explicit_euler_final_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → ℕ → E)
    (t h : ℕ → ℕ → ℝ) (H : ℕ → ℝ) (t₀ T L K : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hstart : ∀ N : ℕ, t N 0 = t₀)
    (hfinal : ∀ N : ℕ, t N N - t N 0 = T)
    (hh : ∀ N n : ℕ, 0 ≤ h N n)
    (ht : ∀ N n : ℕ, t N (n + 1) = t N n + h N n)
    (hinit : ∀ N : ℕ, u N 0 = y (t N 0))
    (hstep : ∀ N n : ℕ, u N (n + 1) =
      u N n + h N n • f (t N n) (u N n))
    (hstate : ∀ N n : ℕ, ∀ a b : E,
      ‖f (t N n) a - f (t N n) b‖ ≤ K * ‖a - b‖)
    (hode : ∀ N n : ℕ, ∀ s ∈ uIcc (t N n) (t N n + h N n),
      HasDerivAt y (f s (y s)) s)
    (hint : ∀ N n : ℕ,
      IntervalIntegrable (fun s => f s (y s)) volume (t N n) (t N n + h N n))
    (hlip : ∀ N n : ℕ, ∀ s ∈ uIcc (t N n) (t N n + h N n),
      ‖f s (y s) - f (t N n) (y (t N n))‖ ≤ L * |s - t N n|)
    (hmax : ∀ N i : ℕ, i < N → h N i ≤ H N)
    (hH : Tendsto H atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ‖y (t₀ + T) - u N N‖) atTop (𝓝 0) := by
  have hbound : ∀ N : ℕ,
      ‖y (t₀ + T) - u N N‖ ≤ (L / 2) * H N * T * Real.exp (K * T) := by
    intro N
    have hlast : t N N = t₀ + T := by
      have hN := hfinal N
      rw [hstart N] at hN
      linarith
    rw [← hlast]
    exact
      VectorNonuniformExplicitEulerAccumulation.norm_nonuniform_explicit_euler_error_le_max_step
        y f (u N) (t N) (h N) L K (H N) T (hh N) hL hK (ht N) (hinit N)
        (hstep N) (hstate N) (hode N) (hint N) (hlip N) N (hmax N) (hfinal N)
  refine squeeze_zero'
    (Eventually.of_forall fun N => norm_nonneg (y (t₀ + T) - u N N))
    (Eventually.of_forall hbound) ?_
  have hscaled : Tendsto
      (fun N : ℕ => ((L / 2) * T * Real.exp (K * T)) * H N) atTop
      (𝓝 (((L / 2) * T * Real.exp (K * T)) * 0)) :=
    tendsto_const_nhds.mul hH
  simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled

#print axioms tendsto_norm_nonuniform_explicit_euler_final_error

end GeoLean.Numerics.VectorNonuniformExplicitEulerLimit
