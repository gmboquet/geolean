import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Local error of an explicit Euler step in a normed vector space

For an exact solution `y : ℝ → E` of `y' = f(t, y)` in a real normed vector
space, the fundamental theorem of calculus expresses the defect of one
explicit Euler step as an oriented integral of the change in the vector field
along the exact trajectory. A Lipschitz-in-time bound for that composed vector
field therefore gives the local error bound `L * h^2 / 2`. Completeness of `E`
is assumed for the vector-valued Bochner integral. The interval hypotheses use
`uIcc` and the estimates use oriented interval integrals, so the step `h` may
have either sign; in particular, the bound holds for every nonnegative step.

The result is a local consistency estimate only. Existence and uniqueness,
source-specific regularity, step-size restrictions, stability, and accumulation
of local errors into a global error bound are separate obligations.
-/

namespace GeoLean.Numerics.VectorExplicitEulerResidual

open MeasureTheory Set
open scoped Interval

/-- The explicit Euler local defect in a real normed vector space is exactly
the oriented integral of the change in the vector field along the exact
trajectory. The ODE hypothesis `hode` gives `y' s = f s (y s)` at every point of
`uIcc t (t + h)`, and `hint` assumes interval integrability of the composed
vector field. No sign condition on `h` is required. -/
theorem explicit_euler_residual_eq_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (t h : ℝ)
    (hode : ∀ s ∈ uIcc t (t + h), HasDerivAt y (f s (y s)) s)
    (hint : IntervalIntegrable (fun s => f s (y s)) volume t (t + h)) :
    y (t + h) - (y t + h • f t (y t)) =
      ∫ s in t..t + h, (f s (y s) - f t (y t)) := by
  have hftc : ∫ s in t..t + h, f s (y s) = y (t + h) - y t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hode hint
  symm
  calc
    (∫ s in t..t + h, (f s (y s) - f t (y t))) =
        (∫ s in t..t + h, f s (y s)) -
          ∫ _s in t..t + h, f t (y t) :=
      intervalIntegral.integral_sub hint intervalIntegrable_const
    _ = y (t + h) - (y t + h • f t (y t)) := by
      rw [hftc, intervalIntegral.integral_const]
      simp [sub_sub]

/-- If the vector field composed with the exact trajectory changes in norm by
at most `L * |s - t|`, then one signed explicit Euler step has local error at
most `L * h^2 / 2`. The hypotheses state the exact ODE, trajectory derivative,
and interval integrability explicitly. -/
theorem norm_explicit_euler_local_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (t h L : ℝ) (hL : 0 ≤ L)
    (hode : ∀ s ∈ uIcc t (t + h), HasDerivAt y (f s (y s)) s)
    (hint : IntervalIntegrable (fun s => f s (y s)) volume t (t + h))
    (hlip : ∀ s ∈ uIcc t (t + h),
      ‖f s (y s) - f t (y t)‖ ≤ L * |s - t|) :
    ‖y (t + h) - (y t + h • f t (y t))‖ ≤ L * h ^ 2 / 2 := by
  rw [explicit_euler_residual_eq_integral y f t h hode hint]
  have hweight : IntervalIntegrable (fun s : ℝ => L * |s - t|) volume t (t + h) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).abs)).intervalIntegrable _ _
  have hset : ∫ s in Ι t (t + h), |s - t| = h ^ 2 / 2 := by
    have hpow := integral_pow_abs_sub_uIoc
      (a := t) (b := t + h) (n := 1)
    norm_num at hpow
    simpa [sq_abs] using hpow
  calc
    ‖∫ s in t..t + h, (f s (y s) - f t (y t))‖ ≤
        abs (∫ s in t..t + h, L * |s - t|) := by
      apply intervalIntegral.norm_integral_le_abs_of_norm_le _ hweight
      exact ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => by
        exact hlip s (uIoc_subset_uIcc hs)
    _ = L * h ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hL,
        intervalIntegral.abs_intervalIntegral_eq,
        abs_of_nonneg (by positivity : 0 ≤ ∫ s in Ι t (t + h), |s - t|), hset]
      ring

#print axioms explicit_euler_residual_eq_integral
#print axioms norm_explicit_euler_local_error_le

end GeoLean.Numerics.VectorExplicitEulerResidual
