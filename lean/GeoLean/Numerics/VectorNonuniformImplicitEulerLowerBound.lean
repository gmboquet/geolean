import GeoLean.Numerics.VectorNonuniformImplicitEulerAccumulation

/-!
# Lower-denominator bounds for nonuniform implicit Euler

The common-denominator corollary in
`VectorNonuniformImplicitEulerAccumulation` requires every `1-h_n*K` to equal
one value.  This module weakens that premise to one positive lower bound `q`.
The resulting estimate applies to genuinely nonuniform small-step denominators,
while retaining all actual-residual, exact-ODE, integrability, Lipschitz and
maximum-step hypotheses.  It proves no fixed-point existence, solver
convergence, adaptive-step rule, mesh limit or paper-specific validation.
-/

namespace GeoLean.Numerics.VectorNonuniformImplicitEulerLowerBound

open MeasureTheory Set
open scoped Interval BigOperators

open GeoLean.Numerics.VectorImplicitEulerResidual
open GeoLean.Numerics.VectorNonuniformImplicitEulerAccumulation

/-- If `0 < q ≤ 1-h_n*K` on every step, all actual implicit residuals have
norm at most `R`, and `h_i ≤ H` for `i < N`, then the nonuniform accumulation
estimate has the same geometric-sum bound as the common-denominator corollary.

The denominators need not be equal.  Every source-regularity and supplied-iterate
hypothesis remains explicit. -/
theorem norm_nonuniform_implicit_euler_error_le_lower_q_max_step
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
    (hqbound : ∀ n, q ≤ 1 - h n * K)
    (N : ℕ) (hmax : ∀ i < N, h i ≤ H) :
    ‖y (t N) - u N‖ ≤
      ((L * H ^ 2 / 2 + R) / q) * ∑ i ∈ Finset.range N, (1 / q) ^ i := by
  have hq' : ∀ n, 0 < 1 - h n * K := fun n => hq.trans_le (hqbound n)
  have hR : 0 ≤ R := (norm_nonneg _).trans (hres 0)
  have hHnumerator : 0 ≤ L * H ^ 2 / 2 + R := by positivity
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
      have hlocalNumerator : L * h i ^ 2 / 2 + R ≤ L * H ^ 2 / 2 + R := by
        exact add_le_add_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hL) (by norm_num)) R
      have hlocalNumeratorNonneg : 0 ≤ L * h i ^ 2 / 2 + R := by positivity
      have hlocal : (L * h i ^ 2 / 2 + R) / (1 - h i * K) ≤
          (L * H ^ 2 / 2 + R) / q := by
        apply (div_le_div_iff₀ (hq' i) hq).2
        calc
          (L * h i ^ 2 / 2 + R) * q ≤ (L * H ^ 2 / 2 + R) * q :=
            mul_le_mul_of_nonneg_right hlocalNumerator hq.le
          _ ≤ (L * H ^ 2 / 2 + R) * (1 - h i * K) :=
            mul_le_mul_of_nonneg_left (hqbound i) hHnumerator
      have hprod :
          (∏ j ∈ Finset.Ico (i + 1) N, (1 / (1 - h j * K))) ≤
            (1 / q) ^ (N - 1 - i) := by
        calc
          (∏ j ∈ Finset.Ico (i + 1) N, (1 / (1 - h j * K))) ≤
              ∏ _j ∈ Finset.Ico (i + 1) N, (1 / q) := by
            exact Finset.prod_le_prod
              (fun j _ => one_div_nonneg.mpr (hq' j).le)
              (fun j _ => one_div_le_one_div_of_le hq (hqbound j))
          _ = (1 / q) ^ (N - 1 - i) := by
            simp only [Finset.prod_const, Nat.card_Ico]
            congr 1
            omega
      exact mul_le_mul hlocal hprod
        (Finset.prod_nonneg fun j _ => one_div_nonneg.mpr (hq' j).le)
        (div_nonneg hHnumerator hq.le)
    _ = ((L * H ^ 2 / 2 + R) / q) * ∑ i ∈ Finset.range N, (1 / q) ^ i := by
      rw [← Finset.mul_sum, Finset.sum_range_reflect]

#print axioms norm_nonuniform_implicit_euler_error_le_lower_q_max_step

end GeoLean.Numerics.VectorNonuniformImplicitEulerLowerBound
