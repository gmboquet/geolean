import GeoLean.Numerics.VectorExplicitEulerResidual
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Nonuniform-mesh accumulation for vector-valued explicit Euler

For an exact solution in a complete real normed vector space, let `t` be the
mesh-time sequence and let `h` be the nonnegative step-size sequence satisfying
`t (n+1) = t n + h n`. The local residual estimate from
`GeoLean.Numerics.VectorExplicitEulerResidual` contributes the defect
`L * h i ^ 2 / 2` on step `i`. A mesh-wise state-Lipschitz bound propagates that
defect through every later step, with factor `1 + h j * K` on step `j`.

The resulting weighted-sum estimate is conditional and requires no equal-step
or step-size-restriction hypothesis. A second theorem bounds every propagation
factor by `exp (K*T)` on a fixed horizon and obtains an estimate linear in a
maximum step `H`. No mesh-convergence limit, unconditional stability result,
existence theorem, or source-specific validation is asserted.
-/

namespace GeoLean.Numerics.VectorNonuniformExplicitEulerAccumulation

open MeasureTheory Set
open scoped Interval BigOperators

/-- On the nonuniform mesh determined by `t (n+1) = t n + h n`, the global
explicit Euler error is bounded by the sum of the local defects
`L * h i ^ 2 / 2`, each multiplied by the state-Lipschitz propagation factors
from all later steps:

`‖y(t n)-u n‖ ≤ ∑ i < n, (L*h i^2/2) *
  ∏ j ∈ Ico (i+1) n, (1+h j*K)`.

All exact-ODE, interval-integrability, trajectory-wise time-Lipschitz, and
mesh-wise state-Lipschitz hypotheses are explicit on every step. -/
theorem norm_nonuniform_explicit_euler_global_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → E) (t h : ℕ → ℝ)
    (L K : ℝ) (hh : ∀ n, 0 ≤ h n) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (ht : ∀ n, t (n + 1) = t n + h n)
    (hinit : u 0 = y (t 0))
    (hstep : ∀ n, u (n + 1) = u n + h n • f (t n) (u n))
    (hstate : ∀ n a b, ‖f (t n) a - f (t n) b‖ ≤ K * ‖a - b‖)
    (hode : ∀ n, ∀ s ∈ uIcc (t n) (t n + h n), HasDerivAt y (f s (y s)) s)
    (hint : ∀ n, IntervalIntegrable (fun s => f s (y s)) volume (t n) (t n + h n))
    (hlip : ∀ n, ∀ s ∈ uIcc (t n) (t n + h n),
      ‖f s (y s) - f (t n) (y (t n))‖ ≤ L * |s - t n|)
    (n : ℕ) :
    ‖y (t n) - u n‖ ≤
      ∑ i ∈ Finset.range n, (L * h i ^ 2 / 2) *
        ∏ j ∈ Finset.Ico (i + 1) n, (1 + h j * K) := by
  induction n with
  | zero => simp [hinit]
  | succ n ih =>
      rw [ht n, hstep n]
      have hlocal :
          ‖y (t n + h n) - (y (t n) + h n • f (t n) (y (t n)))‖ ≤
            L * h n ^ 2 / 2 :=
        VectorExplicitEulerResidual.norm_explicit_euler_local_error_le
          y f (t n) (h n) L hL (hode n) (hint n) (hlip n)
      have hprop :
          ‖(y (t n) + h n • f (t n) (y (t n))) -
              (u n + h n • f (t n) (u n))‖ ≤
            (1 + h n * K) * ‖y (t n) - u n‖ := by
        calc
          ‖(y (t n) + h n • f (t n) (y (t n))) -
              (u n + h n • f (t n) (u n))‖ =
              ‖(y (t n) - u n) + h n • (f (t n) (y (t n)) - f (t n) (u n))‖ := by
                congr 1
                rw [smul_sub]
                abel
          _ ≤ ‖y (t n) - u n‖ + ‖h n • (f (t n) (y (t n)) - f (t n) (u n))‖ :=
            norm_add_le _ _
          _ = ‖y (t n) - u n‖ + h n * ‖f (t n) (y (t n)) - f (t n) (u n)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hh n)]
          _ ≤ ‖y (t n) - u n‖ + h n * (K * ‖y (t n) - u n‖) :=
            add_le_add_left
              (mul_le_mul_of_nonneg_left (hstate n (y (t n)) (u n)) (hh n)) _
          _ = (1 + h n * K) * ‖y (t n) - u n‖ := by ring
      calc
        ‖y (t n + h n) - (u n + h n • f (t n) (u n))‖ =
            ‖(y (t n + h n) - (y (t n) + h n • f (t n) (y (t n)))) +
              ((y (t n) + h n • f (t n) (y (t n))) -
                (u n + h n • f (t n) (u n)))‖ := by
                  congr 1
                  abel
        _ ≤ ‖y (t n + h n) - (y (t n) + h n • f (t n) (y (t n)))‖ +
            ‖(y (t n) + h n • f (t n) (y (t n))) -
              (u n + h n • f (t n) (u n))‖ := norm_add_le _ _
        _ ≤ L * h n ^ 2 / 2 + (1 + h n * K) * ‖y (t n) - u n‖ :=
          add_le_add hlocal hprop
        _ ≤ L * h n ^ 2 / 2 + (1 + h n * K) *
            (∑ i ∈ Finset.range n, (L * h i ^ 2 / 2) *
              ∏ j ∈ Finset.Ico (i + 1) n, (1 + h j * K)) :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih
            (add_nonneg zero_le_one (mul_nonneg (hh n) hK))) _
        _ = ∑ i ∈ Finset.range (n + 1), (L * h i ^ 2 / 2) *
            ∏ j ∈ Finset.Ico (i + 1) (n + 1), (1 + h j * K) := by
          rw [Finset.sum_range_succ]
          simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
          have hprod : ∀ i ∈ Finset.range n,
              (∏ j ∈ Finset.Ico (i + 1) (n + 1), (1 + h j * K)) =
                (∏ j ∈ Finset.Ico (i + 1) n, (1 + h j * K)) * (1 + h n * K) := by
            intro i hi
            exact Finset.prod_Ico_succ_top
              (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) _
          have hsumprod :
              (∑ i ∈ Finset.range n, (L * h i ^ 2 / 2) *
                ∏ j ∈ Finset.Ico (i + 1) (n + 1), (1 + h j * K)) =
              ∑ i ∈ Finset.range n, (1 + h n * K) *
                ((L * h i ^ 2 / 2) *
                  ∏ j ∈ Finset.Ico (i + 1) n, (1 + h j * K)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hprod i hi]
            ring
          rw [hsumprod, ← Finset.mul_sum]
          ring

private lemma sum_steps_eq_time_sub (t h : ℕ → ℝ) (ht : ∀ n, t (n + 1) = t n + h n)
    (n : ℕ) : (∑ i ∈ Finset.range n, h i) = t n - t 0 := by
  rw [← Finset.sum_range_sub (fun i => t i) n]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [ht i]
  ring

/-- If `h i ≤ H` through step `N` and `T = t N - t 0`, the nonuniform
accumulation estimate implies the fixed-horizon maximum-step bound

`‖y(t N)-u N‖ ≤ (L/2) * H * T * exp (K*T)`.

In particular, the right-hand side is first order in the maximum step `H` when
`L`, `K`, and `T` are fixed. This theorem does not itself assert convergence
along any mesh sequence. -/
theorem norm_nonuniform_explicit_euler_error_le_max_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (y : ℝ → E) (f : ℝ → E → E) (u : ℕ → E) (t h : ℕ → ℝ)
    (L K H T : ℝ) (hh : ∀ n, 0 ≤ h n) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (ht : ∀ n, t (n + 1) = t n + h n)
    (hinit : u 0 = y (t 0))
    (hstep : ∀ n, u (n + 1) = u n + h n • f (t n) (u n))
    (hstate : ∀ n a b, ‖f (t n) a - f (t n) b‖ ≤ K * ‖a - b‖)
    (hode : ∀ n, ∀ s ∈ uIcc (t n) (t n + h n), HasDerivAt y (f s (y s)) s)
    (hint : ∀ n, IntervalIntegrable (fun s => f s (y s)) volume (t n) (t n + h n))
    (hlip : ∀ n, ∀ s ∈ uIcc (t n) (t n + h n),
      ‖f s (y s) - f (t n) (y (t n))‖ ≤ L * |s - t n|)
    (N : ℕ) (hmax : ∀ i < N, h i ≤ H) (hT : t N - t 0 = T) :
    ‖y (t N) - u N‖ ≤ (L / 2) * H * T * Real.exp (K * T) := by
  have hsum : (∑ i ∈ Finset.range N, h i) = T := by
    rw [sum_steps_eq_time_sub t h ht N, hT]
  have hprop (i : ℕ) (hi : i ∈ Finset.range N) :
      (∏ j ∈ Finset.Ico (i + 1) N, (1 + h j * K)) ≤ Real.exp (K * T) := by
    have hsubset : Finset.Ico (i + 1) N ⊆ Finset.range N := by
      intro j hj
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    have hsum_subset : (∑ j ∈ Finset.Ico (i + 1) N, h j) ≤ T := by
      calc
        (∑ j ∈ Finset.Ico (i + 1) N, h j) ≤ ∑ j ∈ Finset.range N, h j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun j _hj _ => hh j)
        _ = T := hsum
    calc
      (∏ j ∈ Finset.Ico (i + 1) N, (1 + h j * K)) ≤
          ∏ j ∈ Finset.Ico (i + 1) N, Real.exp (h j * K) := by
        apply Finset.prod_le_prod
        · intro j _hj
          exact add_nonneg zero_le_one (mul_nonneg (hh j) hK)
        · intro j _hj
          simpa [add_comm] using Real.add_one_le_exp (h j * K)
      _ = Real.exp (∑ j ∈ Finset.Ico (i + 1) N, h j * K) := by
        rw [Real.exp_sum]
      _ ≤ Real.exp (T * K) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hsum_subset hK
      _ = Real.exp (K * T) := by ring_nf
  have hlocal_sum : (∑ i ∈ Finset.range N, L * h i ^ 2 / 2) ≤
      (L / 2) * H * T := by
    calc
      (∑ i ∈ Finset.range N, L * h i ^ 2 / 2) ≤
          ∑ i ∈ Finset.range N, (L / 2) * H * h i := by
        apply Finset.sum_le_sum
        intro i hi
        have hsq : h i ^ 2 ≤ H * h i := by
          have hnonneg : 0 ≤ h i * (H - h i) :=
            mul_nonneg (hh i) (sub_nonneg.mpr (hmax i (Finset.mem_range.mp hi)))
          nlinarith
        calc
          L * h i ^ 2 / 2 ≤ L * (H * h i) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hL) (by norm_num)
          _ = (L / 2) * H * h i := by ring
      _ = ((L / 2) * H) * ∑ i ∈ Finset.range N, h i := by
        rw [Finset.mul_sum]
      _ = (L / 2) * H * T := by rw [hsum]
  calc
    ‖y (t N) - u N‖ ≤
        ∑ i ∈ Finset.range N, (L * h i ^ 2 / 2) *
          ∏ j ∈ Finset.Ico (i + 1) N, (1 + h j * K) :=
      norm_nonuniform_explicit_euler_global_error_le
        y f u t h L K hh hL hK ht hinit hstep hstate hode hint hlip N
    _ ≤ ∑ i ∈ Finset.range N, (L * h i ^ 2 / 2) * Real.exp (K * T) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hprop i hi) (by positivity)
    _ = (∑ i ∈ Finset.range N, L * h i ^ 2 / 2) * Real.exp (K * T) := by
      rw [Finset.sum_mul]
    _ ≤ ((L / 2) * H * T) * Real.exp (K * T) :=
      mul_le_mul_of_nonneg_right hlocal_sum (Real.exp_pos _).le

#print axioms norm_nonuniform_explicit_euler_global_error_le
#print axioms norm_nonuniform_explicit_euler_error_le_max_step

end GeoLean.Numerics.VectorNonuniformExplicitEulerAccumulation
