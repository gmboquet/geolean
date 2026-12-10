import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Residuals and local error for vector-valued backward Euler

For an exact solution `y : ℝ → E` of `y' = f(t, y)` in a real normed vector
space, this module studies one backward (implicit) Euler step.  The supplied
endpoint `z` need not solve the implicit equation exactly: its defect is
measured by `implicitEulerResidual`.  This makes the estimates applicable to
an iterate produced by any nonlinear solver without assuming solver
convergence.

The exact local defect is an oriented integral of the change in the vector
field along the exact trajectory.  A trajectory-wise Lipschitz-in-time bound
gives the local estimate `L * h^2 / 2`.  A state-Lipschitz bound and the
small-step condition `0 < 1 - h * K` then control both the error of a supplied
implicit iterate and its distance from any exact implicit fixed point.

These are conditional one-step results only.  They do not prove existence of a
fixed point, convergence of Newton iteration, adaptive substep selection, or
any source-specific algorithm such as FUSE.
-/

namespace GeoLean.Numerics.VectorImplicitEulerResidual

open MeasureTheory Set
open scoped Interval

/-- The defect of a supplied endpoint `z` in the backward Euler equation
`z = x + h • f (t + h) z`.  No exact solvability is built into the definition. -/
def implicitEulerResidual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (t h : ℝ) (x z : E) : E :=
  z - (x + h • f (t + h) z)

/-- Exact algebraic decomposition of the error of an arbitrary supplied
backward Euler iterate.  The four terms are the exact local defect, the
starting-state error, the endpoint vector-field mismatch, and the negative of
the supplied iterate's implicit residual. -/
theorem implicit_euler_error_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (f : ℝ → E → E) (t h : ℝ) (x z : E) :
    y (t + h) - z =
      (y (t + h) - (y t + h • f (t + h) (y (t + h)))) + (y t - x) +
        h • (f (t + h) (y (t + h)) - f (t + h) z) -
          implicitEulerResidual f t h x z := by
  simp only [implicitEulerResidual, smul_sub]
  abel

/-- The exact backward Euler local defect is the oriented integral of the
change in the vector field from its value at the right endpoint.  The ODE and
interval-integrability hypotheses are explicit; no sign condition on `h` is
required. -/
theorem implicit_euler_local_defect_eq_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (t h : ℝ)
    (hode : ∀ s ∈ uIcc t (t + h), HasDerivAt y (f s (y s)) s)
    (hint : IntervalIntegrable (fun s => f s (y s)) volume t (t + h)) :
    y (t + h) - (y t + h • f (t + h) (y (t + h))) =
      ∫ s in t..t + h, (f s (y s) - f (t + h) (y (t + h))) := by
  have hftc : ∫ s in t..t + h, f s (y s) = y (t + h) - y t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hode hint
  symm
  calc
    (∫ s in t..t + h, (f s (y s) - f (t + h) (y (t + h)))) =
        (∫ s in t..t + h, f s (y s)) -
          ∫ _s in t..t + h, f (t + h) (y (t + h)) :=
      intervalIntegral.integral_sub hint intervalIntegrable_const
    _ = y (t + h) - (y t + h • f (t + h) (y (t + h))) := by
      rw [hftc, intervalIntegral.integral_const]
      simp [sub_sub]

/-- If the vector field composed with the exact trajectory changes in norm by
at most `L * |s - (t + h)|`, then the exact backward Euler local defect has
norm at most `L * h^2 / 2`. -/
theorem norm_implicit_euler_local_defect_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (t h L : ℝ) (hL : 0 ≤ L)
    (hode : ∀ s ∈ uIcc t (t + h), HasDerivAt y (f s (y s)) s)
    (hint : IntervalIntegrable (fun s => f s (y s)) volume t (t + h))
    (hlip : ∀ s ∈ uIcc t (t + h),
      ‖f s (y s) - f (t + h) (y (t + h))‖ ≤ L * |s - (t + h)|) :
    ‖y (t + h) - (y t + h • f (t + h) (y (t + h)))‖ ≤ L * h ^ 2 / 2 := by
  rw [implicit_euler_local_defect_eq_integral y f t h hode hint]
  have hweight : IntervalIntegrable (fun s : ℝ => L * |s - (t + h)|) volume t (t + h) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).abs)).intervalIntegrable _ _
  have hset : ∫ s in Ι t (t + h), |s - (t + h)| = h ^ 2 / 2 := by
    have hpow := integral_pow_abs_sub_uIoc
      (a := t + h) (b := t) (n := 1)
    norm_num at hpow
    simpa [uIoc_comm, sq_abs, abs_sub_comm] using hpow
  calc
    ‖∫ s in t..t + h, (f s (y s) - f (t + h) (y (t + h)))‖ ≤
        abs (∫ s in t..t + h, L * |s - (t + h)|) := by
      apply intervalIntegral.norm_integral_le_abs_of_norm_le _ hweight
      exact ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => by
        exact hlip s (uIoc_subset_uIcc hs)
    _ = L * h ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hL,
        intervalIntegral.abs_intervalIntegral_eq,
        abs_of_nonneg (by positivity : 0 ≤ ∫ s in Ι t (t + h), |s - (t + h)|), hset]
      ring

/-- The backward Euler fixed-point map has the explicit Lipschitz propagation
bound `h * K`.  Requiring `h * K < 1` makes this a contraction bound. -/
theorem norm_implicit_euler_map_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (t h K : ℝ) (x a b : E) (hh : 0 ≤ h)
    (hstate : ∀ a b, ‖f (t + h) a - f (t + h) b‖ ≤ K * ‖a - b‖) :
    ‖(x + h • f (t + h) a) - (x + h • f (t + h) b)‖ ≤
      (h * K) * ‖a - b‖ := by
  calc
    ‖(x + h • f (t + h) a) - (x + h • f (t + h) b)‖ =
        ‖h • (f (t + h) a - f (t + h) b)‖ := by
      congr 1
      rw [smul_sub]
      abel
    _ = h * ‖f (t + h) a - f (t + h) b‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    _ ≤ h * (K * ‖a - b‖) := mul_le_mul_of_nonneg_left (hstate a b) hh
    _ = (h * K) * ‖a - b‖ := by ring

/-- Under `0 < 1 - h * K`, the backward Euler fixed-point map is strictly
contractive with the certified real contraction factor `h * K`. -/
theorem implicit_euler_map_contracts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (t h K : ℝ) (x : E)
    (hh : 0 ≤ h) (hq : 0 < 1 - h * K)
    (hstate : ∀ a b, ‖f (t + h) a - f (t + h) b‖ ≤ K * ‖a - b‖) :
    h * K < 1 ∧ ∀ a b : E,
      dist (x + h • f (t + h) a) (x + h • f (t + h) b) ≤
        (h * K) * dist a b := by
  constructor
  · linarith
  · intro a b
    simpa only [dist_eq_norm] using
      norm_implicit_euler_map_sub_le f t h K x a b hh hstate

/-- A posteriori residual bound for the distance from a supplied iterate `z`
to any exact backward Euler fixed point `p`.  Existence of `p` is an explicit
hypothesis, not a consequence claimed here. -/
theorem norm_sub_implicit_euler_fixedPoint_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (t h K : ℝ) (x z p : E)
    (hh : 0 ≤ h) (hq : 0 < 1 - h * K)
    (hstate : ∀ a b, ‖f (t + h) a - f (t + h) b‖ ≤ K * ‖a - b‖)
    (hp : p = x + h • f (t + h) p) :
    ‖z - p‖ ≤ ‖implicitEulerResidual f t h x z‖ / (1 - h * K) := by
  have hid : z - p = implicitEulerResidual f t h x z +
      h • (f (t + h) z - f (t + h) p) := by
    conv_lhs => rw [hp]
    simp only [implicitEulerResidual, smul_sub]
    abel
  have htri : ‖z - p‖ ≤ ‖implicitEulerResidual f t h x z‖ +
      (h * K) * ‖z - p‖ := by
    calc
      ‖z - p‖ = ‖implicitEulerResidual f t h x z +
          h • (f (t + h) z - f (t + h) p)‖ := congrArg norm hid
      _ ≤ ‖implicitEulerResidual f t h x z‖ +
          ‖h • (f (t + h) z - f (t + h) p)‖ := norm_add_le _ _
      _ = ‖implicitEulerResidual f t h x z‖ +
          h * ‖f (t + h) z - f (t + h) p‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      _ ≤ ‖implicitEulerResidual f t h x z‖ + h * (K * ‖z - p‖) :=
        add_le_add_left (mul_le_mul_of_nonneg_left (hstate z p) hh) _
      _ = ‖implicitEulerResidual f t h x z‖ + (h * K) * ‖z - p‖ := by ring
  have hmul : (1 - h * K) * ‖z - p‖ ≤ ‖implicitEulerResidual f t h x z‖ := by
    nlinarith
  exact (le_div_iff₀ hq).2 (by simpa [mul_comm] using hmul)

/-- One-step error propagation with an arbitrary starting state `x` and a
supplied implicit iterate `z`.  The local truncation defect, starting error,
and implicit residual all appear explicitly on the right-hand side. -/
theorem mul_norm_implicit_euler_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (t h L K : ℝ) (x z : E)
    (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hstate : ∀ a b, ‖f (t + h) a - f (t + h) b‖ ≤ K * ‖a - b‖)
    (hode : ∀ s ∈ uIcc t (t + h), HasDerivAt y (f s (y s)) s)
    (hint : IntervalIntegrable (fun s => f s (y s)) volume t (t + h))
    (hlip : ∀ s ∈ uIcc t (t + h),
      ‖f s (y s) - f (t + h) (y (t + h))‖ ≤ L * |s - (t + h)|) :
    (1 - h * K) * ‖y (t + h) - z‖ ≤
      ‖y t - x‖ + (L * h ^ 2 / 2 + ‖implicitEulerResidual f t h x z‖) := by
  have hlocal := norm_implicit_euler_local_defect_le y f t h L hL hode hint hlip
  have hstate' : ‖f (t + h) (y (t + h)) - f (t + h) z‖ ≤
      K * ‖y (t + h) - z‖ := hstate _ _
  have htri : ‖y (t + h) - z‖ ≤
      ‖y (t + h) - (y t + h • f (t + h) (y (t + h)))‖ + ‖y t - x‖ +
        (h * K) * ‖y (t + h) - z‖ + ‖implicitEulerResidual f t h x z‖ := by
    calc
      ‖y (t + h) - z‖ =
          ‖(y (t + h) - (y t + h • f (t + h) (y (t + h)))) + (y t - x) +
            h • (f (t + h) (y (t + h)) - f (t + h) z) -
              implicitEulerResidual f t h x z‖ :=
        congrArg norm (implicit_euler_error_eq y f t h x z)
      _ ≤ ‖(y (t + h) - (y t + h • f (t + h) (y (t + h)))) + (y t - x) +
            h • (f (t + h) (y (t + h)) - f (t + h) z)‖ +
          ‖implicitEulerResidual f t h x z‖ := norm_sub_le _ _
      _ ≤ (‖(y (t + h) - (y t + h • f (t + h) (y (t + h)))) + (y t - x)‖ +
            ‖h • (f (t + h) (y (t + h)) - f (t + h) z)‖) +
          ‖implicitEulerResidual f t h x z‖ :=
        add_le_add_right (norm_add_le _ _) _
      _ ≤ ((‖y (t + h) - (y t + h • f (t + h) (y (t + h)))‖ + ‖y t - x‖) +
            ‖h • (f (t + h) (y (t + h)) - f (t + h) z)‖) +
          ‖implicitEulerResidual f t h x z‖ :=
        add_le_add_right (add_le_add_right (norm_add_le _ _) _) _
      _ = ‖y (t + h) - (y t + h • f (t + h) (y (t + h)))‖ + ‖y t - x‖ +
            h * ‖f (t + h) (y (t + h)) - f (t + h) z‖ +
              ‖implicitEulerResidual f t h x z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      _ ≤ ‖y (t + h) - (y t + h • f (t + h) (y (t + h)))‖ + ‖y t - x‖ +
            (h * K) * ‖y (t + h) - z‖ + ‖implicitEulerResidual f t h x z‖ := by
        have hmul := mul_le_mul_of_nonneg_left hstate' hh
        nlinarith
  nlinarith

/-- A posteriori error bound for a supplied backward Euler iterate starting at
the exact state.  The small-step denominator is strictly positive, and the
implicit residual is retained rather than assumed to vanish. -/
theorem norm_implicit_euler_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (t h L K : ℝ) (z : E)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hq : 0 < 1 - h * K)
    (hstate : ∀ a b, ‖f (t + h) a - f (t + h) b‖ ≤ K * ‖a - b‖)
    (hode : ∀ s ∈ uIcc t (t + h), HasDerivAt y (f s (y s)) s)
    (hint : IntervalIntegrable (fun s => f s (y s)) volume t (t + h))
    (hlip : ∀ s ∈ uIcc t (t + h),
      ‖f s (y s) - f (t + h) (y (t + h))‖ ≤ L * |s - (t + h)|) :
    ‖y (t + h) - z‖ ≤
      (L * h ^ 2 / 2 + ‖implicitEulerResidual f t h (y t) z‖) / (1 - h * K) := by
  have hbound := mul_norm_implicit_euler_error_le
    y f t h L K (y t) z hh hL hstate hode hint hlip
  simp only [sub_self, norm_zero, zero_add] at hbound
  exact (le_div_iff₀ hq).2 (by simpa [mul_comm] using hbound)

#print axioms implicit_euler_error_eq
#print axioms implicit_euler_local_defect_eq_integral
#print axioms norm_implicit_euler_local_defect_le
#print axioms norm_implicit_euler_map_sub_le
#print axioms implicit_euler_map_contracts
#print axioms norm_sub_implicit_euler_fixedPoint_le
#print axioms mul_norm_implicit_euler_error_le
#print axioms norm_implicit_euler_error_le

end GeoLean.Numerics.VectorImplicitEulerResidual
